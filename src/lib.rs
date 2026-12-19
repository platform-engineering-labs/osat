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
//! of clauses that cannot be satisfied together, found like this: start with
//! every clause; for each clause in the order they were added, search the set
//! without it, with the same order and limit, and leave the clause out for good
//! if that search finds no model. A clause stays if the search finds a model.
//! It also stays if the search hits the limit, and then the core is reported as
//! not minimal.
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
        let num_vars = self.num_vars as usize;
        let mut keep = vec![true; self.clauses.len()];
        let mut minimal = true;
        for index in 0..self.clauses.len() {
            keep[index] = false;
            let rest = self
                .clauses
                .iter()
                .zip(&keep)
                .filter_map(|(clause, &kept)| kept.then_some(clause));
            match search::search(num_vars, rest, order, max).0 {
                search::Found::Unsat => {}
                search::Found::Sat(_) => keep[index] = true,
                search::Found::Limit => {
                    keep[index] = true;
                    minimal = false;
                }
            }
        }
        Core {
            clauses: (0..keep.len()).filter(|&index| keep[index]).collect(),
            minimal,
        }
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
