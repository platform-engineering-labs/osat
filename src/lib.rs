//! A SAT solver for package dependency resolution.
//!
//! It returns one solution, chosen by a caller-supplied preference order. The
//! result is defined by the rules below and not by how the search happens to
//! run, so another implementation that follows the same rules returns the same
//! result. `testdata/vectors/solve.json` holds the cases every implementation
//! has to agree on.
//!
//! # The rules
//!
//! A [`Problem`] is a number of variables, a list of clauses and a list of
//! preferred literals.
//!
//! **Validation.** Clauses are checked first, in the order they were added and
//! literal by literal, then the preferences in order. The first problem found
//! is the error: a literal whose variable is not in the problem
//! (`unknown-variable`), or a second preference for a variable that already has
//! one (`duplicate-preference`).
//!
//! **Clauses.** A clause is satisfied when at least one of its literals is
//! true. An empty clause is never satisfied. A literal may repeat within a
//! clause, and a clause may hold a variable in both polarities; such a clause
//! is always satisfied.
//!
//! **Preference order.** The order lists every variable once: the preferred
//! literals as given, then every variable without a preference in index order,
//! preferring false.
//!
//! **The model.** Among the assignments that satisfy every clause, the result
//! is the one that is best in this order: it makes the first literal of the
//! order true if any satisfying assignment does, then the second if any
//! satisfying assignment that agrees on the first does, and so on. There is
//! exactly one such assignment.
//!
//! **The search.** The search assigns the first unassigned variable of the
//! order to its preferred value (a *decision*), then assigns every literal
//! forced by a clause whose other literals are all false, until nothing more is
//! forced. A clause with every literal false is a *conflict*: the search undoes
//! the most recent decision that has not been reversed and assigns that
//! variable the other value, which is not a decision. The propagation that
//! runs before the first decision counts too, so an unsatisfiable problem has
//! at least one conflict. The first full assignment reached is the model above.
//! The counts of decisions and conflicts do not depend on the order in which
//! forced literals are found, so they are part of the result too.
//!
//! **The limit.** With [`Limits::max_decisions`] set to `n`, the search stops
//! with [`Outcome::Limit`] at the point where it would make decision `n + 1`.
//!
//! **The core.** When no assignment satisfies the clauses, the result is a set
//! of clauses that cannot be satisfied together, with none that could be left
//! out. It is found by dividing the clauses, so that the work is spent where
//! the clauses that cannot hold together are.
//!
//! *Find*, for clauses that are *given* and clauses to look *among*, which
//! together have no model, gives the clauses among the second that are needed
//! for that:
//!
//! 1. If the given clauses are checked and a search of them alone, with the
//!    same order and limit, finds no model, none is needed.
//! 2. Otherwise, if there is one clause to look among, it is needed.
//! 3. Otherwise the clauses to look among are split in two where they were
//!    added: the first half, which has one clause fewer when their number is
//!    odd, and the rest. *Find* is done for the rest, given the given clauses
//!    and the first half, and checked. Then it is done for the first half,
//!    given the given clauses and what the rest was found to need, and checked
//!    if that is any clause at all. What the two find is needed.
//!
//! The core is what *find* gives for every clause, with none given and no
//! check, in the order the clauses were added.
//!
//! A search that hits the limit has not shown that there is no model, and
//! counts as one that found a model. The core is then reported as not minimal:
//! it cannot be satisfied, and may hold a clause that could be left out.
//!
//! # Example
//!
//! ```
//! use osat::{Outcome, Problem};
//!
//! let mut problem = Problem::new();
//! let app = problem.new_var();
//! let lib_1 = problem.new_var();
//! let lib_2 = problem.new_var();
//!
//! problem.add_clause([app.positive()]); // install app
//! problem.add_clause([app.negative(), lib_1.positive(), lib_2.positive()]); // app needs lib
//! problem.add_clause([lib_1.negative(), lib_2.negative()]); // one version of lib
//!
//! // Avoid the oldest version first, so the newest is the one that is left.
//! problem.prefer(lib_1.negative());
//! problem.prefer(lib_2.negative());
//!
//! let report = problem.solve().unwrap();
//! let Outcome::Sat(model) = report.outcome else { panic!() };
//! assert!(model.value(app) && model.value(lib_2) && !model.value(lib_1));
//! ```

mod search;

use std::fmt;
use std::ops::Not;

/// A variable of a [`Problem`], numbered from zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Var(u32);

impl Var {
    /// The variable with this index. It belongs to a problem only if the
    /// problem has more variables than `index`.
    pub fn new(index: u32) -> Var {
        Var(index)
    }

    pub fn index(self) -> u32 {
        self.0
    }

    /// The literal that is true when this variable is true.
    pub fn positive(self) -> Lit {
        Lit {
            var: self,
            negated: false,
        }
    }

    /// The literal that is true when this variable is false.
    pub fn negative(self) -> Lit {
        Lit {
            var: self,
            negated: true,
        }
    }

    /// The literal that is true when this variable has `value`.
    pub fn lit(self, value: bool) -> Lit {
        Lit {
            var: self,
            negated: !value,
        }
    }
}

/// A variable or its negation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Lit {
    var: Var,
    negated: bool,
}

impl Lit {
    pub fn var(self) -> Var {
        self.var
    }

    pub fn is_negated(self) -> bool {
        self.negated
    }

    /// The literal for a nonzero integer as DIMACS and the test vectors write
    /// it: `n` is variable `n - 1`, and `-n` its negation. `None` for zero or
    /// a variable index that does not fit.
    pub fn from_dimacs(n: i64) -> Option<Lit> {
        let index = u32::try_from(n.unsigned_abs().checked_sub(1)?).ok()?;
        Some(Var(index).lit(n > 0))
    }

    /// The inverse of [`Lit::from_dimacs`].
    pub fn to_dimacs(self) -> i64 {
        let n = i64::from(self.var.0) + 1;
        if self.negated { -n } else { n }
    }

    pub(crate) fn code(self) -> usize {
        self.var.0 as usize * 2 + usize::from(self.negated)
    }
}

impl Not for Lit {
    type Output = Lit;

    fn not(self) -> Lit {
        Lit {
            var: self.var,
            negated: !self.negated,
        }
    }
}

/// Clauses over a set of variables, and the order of preference between the
/// assignments that satisfy them.
#[derive(Clone, Debug, Default)]
pub struct Problem {
    num_vars: u32,
    clauses: Vec<Vec<Lit>>,
    preferences: Vec<Lit>,
}

impl Problem {
    pub fn new() -> Problem {
        Problem::default()
    }

    /// A problem that starts with variables `0..num_vars`.
    pub fn with_vars(num_vars: u32) -> Problem {
        Problem {
            num_vars,
            ..Problem::default()
        }
    }

    /// Adds a variable.
    ///
    /// # Panics
    ///
    /// If the problem already has `u32::MAX` variables.
    pub fn new_var(&mut self) -> Var {
        let var = Var(self.num_vars);
        self.num_vars = self.num_vars.checked_add(1).expect("too many variables");
        var
    }

    pub fn num_vars(&self) -> u32 {
        self.num_vars
    }

    /// Adds a clause and returns its index, which is how a [`Core`] refers to
    /// it. Indexes count up from zero in the order clauses are added.
    pub fn add_clause(&mut self, literals: impl IntoIterator<Item = Lit>) -> usize {
        self.clauses.push(literals.into_iter().collect());
        self.clauses.len() - 1
    }

    /// Adds `literal` to the end of the preference order: every preference
    /// added before it matters more.
    pub fn prefer(&mut self, literal: Lit) {
        self.preferences.push(literal);
    }

    pub fn clauses(&self) -> &[Vec<Lit>] {
        &self.clauses
    }

    pub fn preferences(&self) -> &[Lit] {
        &self.preferences
    }

    /// Solves without a limit.
    pub fn solve(&self) -> Result<Report, Error> {
        self.solve_with(Limits::default())
    }

    pub fn solve_with(&self, limits: Limits) -> Result<Report, Error> {
        let order = self.order()?;
        let num_vars = self.num_vars as usize;
        let max = limits.max_decisions;

        let (found, stats) = search::search(num_vars, self.clauses.iter(), &order, max);
        let outcome = match found {
            search::Found::Sat(values) => Outcome::Sat(Model { values }),
            search::Found::Limit => Outcome::Limit,
            search::Found::Unsat => Outcome::Unsat(self.core(&order, max)),
        };
        Ok(Report { outcome, stats })
    }

    /// Validates the problem and returns the full preference order.
    fn order(&self) -> Result<Vec<Lit>, Error> {
        let known = |lit: &Lit| lit.var.0 < self.num_vars;
        if let Some(lit) = self.clauses.iter().flatten().find(|lit| !known(lit)) {
            return Err(Error::UnknownVariable(lit.var));
        }

        let mut listed = vec![false; self.num_vars as usize];
        let mut order = Vec::with_capacity(listed.len());
        for &lit in &self.preferences {
            if !known(&lit) {
                return Err(Error::UnknownVariable(lit.var));
            }
            if std::mem::replace(&mut listed[lit.var.0 as usize], true) {
                return Err(Error::DuplicatePreference(lit.var));
            }
            order.push(lit);
        }
        order.extend(
            (0..self.num_vars)
                .filter(|&index| !listed[index as usize])
                .map(|index| Var(index).negative()),
        );
        Ok(order)
    }

    /// Only called once the whole problem is known to have no model.
    fn core(&self, order: &[Lit], max: Option<u64>) -> Core {
        let mut finder = Finder {
            problem: self,
            order,
            max,
            minimal: true,
        };
        let all: Vec<usize> = (0..self.clauses.len()).collect();
        let mut clauses = finder.find(&[], false, &all);
        clauses.sort_unstable();
        Core {
            clauses,
            minimal: finder.minimal,
        }
    }
}

/// Finds a core by dividing the clauses: see "The core" in the rules.
struct Finder<'a> {
    problem: &'a Problem,
    order: &'a [Lit],
    max: Option<u64>,
    minimal: bool,
}

impl Finder<'_> {
    /// Whether the clauses at `indexes` have no model. A search that is
    /// stopped at the limit has not shown that.
    fn unsat(&mut self, indexes: &[usize]) -> bool {
        let clauses = indexes.iter().map(|&index| &self.problem.clauses[index]);
        match search::search(
            self.problem.num_vars as usize,
            clauses,
            self.order,
            self.max,
        )
        .0
        {
            search::Found::Unsat => true,
            search::Found::Sat(_) => false,
            search::Found::Limit => {
                self.minimal = false;
                false
            }
        }
    }

    /// The clauses of `among` that are needed for `given` and `among` to have
    /// no model, which they do not. With `check`, `given` is searched first.
    fn find(&mut self, given: &[usize], check: bool, among: &[usize]) -> Vec<usize> {
        if check && self.unsat(given) {
            return Vec::new();
        }
        if among.len() == 1 {
            return among.to_vec();
        }
        let (first, second) = among.split_at(among.len() / 2);
        let mut with_first = given.to_vec();
        with_first.extend_from_slice(first);
        let from_second = self.find(&with_first, !first.is_empty(), second);
        let mut with_those = given.to_vec();
        with_those.extend_from_slice(&from_second);
        let mut found = self.find(&with_those, !from_second.is_empty(), first);
        found.extend(from_second);
        found
    }
}

/// Bounds on the work a solve may do.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Limits {
    /// The most decisions one search may make. `None` is no limit.
    pub max_decisions: Option<u64>,
}

/// What a solve found, and how much work the search for it did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub outcome: Outcome,
    /// The work of the search over the whole problem. Searches made to reduce
    /// a core are not counted.
    pub stats: Stats,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// The best satisfying assignment in the preference order.
    Sat(Model),
    /// No assignment satisfies every clause.
    Unsat(Core),
    /// The search reached [`Limits::max_decisions`] before finding out.
    Limit,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    pub decisions: u64,
    pub conflicts: u64,
}

/// A value for every variable of the problem.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Model {
    values: Vec<bool>,
}

impl Model {
    /// # Panics
    ///
    /// If `var` is not a variable of the problem that was solved.
    pub fn value(&self, var: Var) -> bool {
        self.values[var.0 as usize]
    }

    /// Whether `literal` is true in this model.
    pub fn satisfies(&self, literal: Lit) -> bool {
        self.value(literal.var) != literal.negated
    }

    /// The value of each variable, by index.
    pub fn values(&self) -> &[bool] {
        &self.values
    }
}

/// Clauses that cannot all be satisfied together.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Core {
    /// Clause indexes as [`Problem::add_clause`] returned them, ascending.
    pub clauses: Vec<usize>,
    /// Whether leaving any one clause out makes the rest satisfiable. This is
    /// only false when a search made to reduce the core hit the limit.
    pub minimal: bool,
}

/// A problem that cannot be solved as given.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A clause or preference names a variable the problem does not have.
    UnknownVariable(Var),
    /// A variable has more than one preference.
    DuplicatePreference(Var),
}

impl Error {
    /// A stable name for the error, shared with other implementations.
    pub fn code(&self) -> &'static str {
        match self {
            Error::UnknownVariable(_) => "unknown-variable",
            Error::DuplicatePreference(_) => "duplicate-preference",
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::UnknownVariable(var) => {
                write!(f, "variable {} is not in the problem", var.0)
            }
            Error::DuplicatePreference(var) => {
                write!(f, "variable {} has more than one preference", var.0)
            }
        }
    }
}

impl std::error::Error for Error {}
