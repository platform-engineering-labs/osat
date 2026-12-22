//! The solver against the rules in the crate documentation.
//!
//! The same cases are the cross-implementation test vectors. `cases()` builds
//! them, with the expected result of each worked out by the reference code in
//! this file and not by the solver: `brute` tries every assignment, and
//! `Reference` is the search written the slow, obvious way. `vectors_on_disk`
//! checks the committed copy in `testdata/vectors/solve.json`, which is what
//! another implementation reads. After changing the cases, regenerate it:
//!
//!     cargo test --test solve -- --ignored regenerate_vectors

use std::collections::BTreeSet;

use osat::{Limits, Lit, Outcome, Problem};
use pelz::vectors::{self, Layout};
use serde::{Deserialize, Serialize};

const VECTORS: &str = "testdata/vectors/solve.json";

/// The most variables a problem can have and still be checked by trying every
/// assignment.
const SMALL: u32 = 16;

/// One vector. Literals are nonzero integers: `n` is variable `n - 1` and `-n`
/// its negation.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
struct Case {
    name: String,
    vars: u32,
    clauses: Vec<Vec<i64>>,
    prefer: Vec<i64>,
    max_decisions: Option<u64>,
    expect: Expect,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
struct Expect {
    /// `sat`, `unsat`, `limit` or `invalid`.
    result: String,
    /// For `sat`: one literal per variable, in index order.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    model: Option<Vec<i64>>,
    /// For `unsat`: clause indexes, ascending.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    core: Option<Vec<usize>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    minimal: Option<bool>,
    /// For `invalid`: the error code.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    error: Option<String>,
    /// For everything but `invalid`: the work of the search over the whole
    /// problem.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    decisions: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    conflicts: Option<u64>,
}

fn lits(ns: &[i64]) -> Vec<Lit> {
    ns.iter().map(|&n| Lit::from_dimacs(n).unwrap()).collect()
}

impl Case {
    fn problem(&self) -> Problem {
        let mut problem = Problem::with_vars(self.vars);
        for clause in &self.clauses {
            problem.add_clause(lits(clause));
        }
        for lit in lits(&self.prefer) {
            problem.prefer(lit);
        }
        problem
    }

    /// What the solver makes of the case.
    fn run(&self) -> Expect {
        let limits = Limits {
            max_decisions: self.max_decisions,
        };
        let report = match self.problem().solve_with(limits) {
            Ok(report) => report,
            Err(err) => {
                return Expect {
                    result: "invalid".into(),
                    error: Some(err.code().into()),
                    ..Expect::default()
                };
            }
        };
        let mut expect = Expect {
            decisions: Some(report.stats.decisions),
            conflicts: Some(report.stats.conflicts),
            ..Expect::default()
        };
        match report.outcome {
            Outcome::Sat(model) => {
                expect.result = "sat".into();
                expect.model = Some(model_lits(model.values()));
            }
            Outcome::Unsat(core) => {
                expect.result = "unsat".into();
                expect.core = Some(core.clauses);
                expect.minimal = Some(core.minimal);
            }
            Outcome::Limit => expect.result = "limit".into(),
        }
        expect
    }
}

fn model_lits(values: &[bool]) -> Vec<i64> {
    let lit = |(index, &value): (usize, &bool)| {
        let n = index as i64 + 1;
        if value { n } else { -n }
    };
    values.iter().enumerate().map(lit).collect()
}

// ---------------------------------------------------------------------------
// Reference code. None of it calls the solver.

fn var_of(n: i64) -> usize {
    n.unsigned_abs() as usize - 1
}

fn holds(n: i64, values: &[bool]) -> bool {
    values[var_of(n)] == (n > 0)
}

/// The full preference order of the rules.
fn full_order(vars: u32, prefer: &[i64]) -> Vec<i64> {
    let listed: BTreeSet<usize> = prefer.iter().map(|&n| var_of(n)).collect();
    let rest = (0..vars as usize).filter(|v| !listed.contains(v));
    prefer
        .iter()
        .copied()
        .chain(rest.map(|v| -(v as i64 + 1)))
        .collect()
}

/// The best model in `order` by trying every assignment, or `None`.
fn brute<'a>(
    vars: u32,
    clauses: impl Iterator<Item = &'a Vec<i64>> + Clone,
    order: &[i64],
) -> Option<Vec<bool>> {
    assert!(vars <= SMALL, "too many variables to try every assignment");
    // The key of an assignment lists, in order, whether each preferred literal
    // is missed. The best assignment has the smallest key.
    let key = |values: &[bool]| -> Vec<bool> { order.iter().map(|&n| !holds(n, values)).collect() };
    (0..1u32 << vars)
        .map(|bits| (0..vars).map(|v| bits >> v & 1 == 1).collect::<Vec<bool>>())
        .filter(|values| {
            clauses
                .clone()
                .all(|clause| clause.iter().any(|&n| holds(n, values)))
        })
        .min_by_key(|values| key(values))
}

#[derive(Debug, PartialEq)]
enum Found {
    Sat(Vec<bool>),
    Unsat,
    Limit,
}

/// The search of the rules, written without watched literals or a trail: each
/// branch copies the assignment and propagation rescans every clause.
struct Reference<'a> {
    clauses: Vec<&'a Vec<i64>>,
    order: &'a [i64],
    max_decisions: Option<u64>,
    decisions: u64,
    conflicts: u64,
}

impl Reference<'_> {
    fn run(&mut self, vars: u32) -> Found {
        let mut values = vec![None; vars as usize];
        if self.propagate(&mut values) {
            self.conflicts += 1;
            return Found::Unsat;
        }
        self.branch(values)
    }

    /// Returns true on a conflict.
    fn propagate(&self, values: &mut [Option<bool>]) -> bool {
        loop {
            let mut changed = false;
            for clause in &self.clauses {
                let value = |n: i64| values[var_of(n)].map(|value| value == (n > 0));
                if clause.iter().any(|&n| value(n) == Some(true)) {
                    continue;
                }
                let open: BTreeSet<i64> = clause
                    .iter()
                    .copied()
                    .filter(|&n| value(n).is_none())
                    .collect();
                // A variable open in both polarities satisfies the clause
                // whichever way it goes.
                if open.iter().any(|n| open.contains(&-n)) {
                    continue;
                }
                match open.len() {
                    0 => return true,
                    1 => {
                        let n = *open.first().unwrap();
                        values[var_of(n)] = Some(n > 0);
                        changed = true;
                    }
                    _ => {}
                }
            }
            if !changed {
                return false;
            }
        }
    }

    fn branch(&mut self, values: Vec<Option<bool>>) -> Found {
        let Some(&n) = self.order.iter().find(|&&n| values[var_of(n)].is_none()) else {
            return Found::Sat(values.into_iter().map(Option::unwrap).collect());
        };
        if self.max_decisions == Some(self.decisions) {
            return Found::Limit;
        }
        self.decisions += 1;
        for choice in [n, -n] {
            let mut next = values.clone();
            next[var_of(choice)] = Some(choice > 0);
            if self.propagate(&mut next) {
                self.conflicts += 1;
                continue;
            }
            match self.branch(next) {
                Found::Unsat => {}
                found => return found,
            }
        }
        Found::Unsat
    }
}

/// The clauses among `among` that are needed for `given` and `among` to have
/// no model, by the rule for the core: divide, and look where they are.
fn find(
    unsat: &mut dyn FnMut(&[usize]) -> bool,
    given: &[usize],
    check: bool,
    among: &[usize],
) -> Vec<usize> {
    if check && unsat(given) {
        return Vec::new();
    }
    if among.len() == 1 {
        return among.to_vec();
    }
    let (first, rest) = among.split_at(among.len() / 2);
    let of_rest = find(unsat, &[given, first].concat(), true, rest);
    let mut needed = find(
        unsat,
        &[given, &of_rest[..]].concat(),
        !of_rest.is_empty(),
        first,
    );
    needed.extend(of_rest);
    needed
}

/// The expected result of a valid case, from the reference code alone.
fn expected(vars: u32, clauses: &[Vec<i64>], prefer: &[i64], max_decisions: Option<u64>) -> Expect {
    let order = full_order(vars, prefer);
    let reference = |clauses: Vec<&Vec<i64>>| {
        let mut reference = Reference {
            clauses,
            order: &order,
            max_decisions,
            decisions: 0,
            conflicts: 0,
        };
        let found = reference.run(vars);
        (found, reference.decisions, reference.conflicts)
    };

    let (found, decisions, conflicts) = reference(clauses.iter().collect());
    let mut expect = Expect {
        decisions: Some(decisions),
        conflicts: Some(conflicts),
        ..Expect::default()
    };
    // Trying every assignment is only possible for small problems. Larger
    // ones rest on the reference search, which the small ones check.
    let small = vars <= SMALL;
    let best = small.then(|| brute(vars, clauses.iter(), &order));
    match found {
        Found::Limit => expect.result = "limit".into(),
        Found::Sat(values) => {
            // the search finds the model the rules define
            if let Some(best) = best {
                assert_eq!(Some(values.clone()), best);
            }
            expect.result = "sat".into();
            expect.model = Some(model_lits(&values));
        }
        Found::Unsat => {
            assert!(best.is_none_or(|best| best.is_none()));
            let mut minimal = true;
            // whether the clauses at these indexes have no model
            let mut unsat = |indexes: &[usize]| {
                let chosen = || indexes.iter().map(|&index| &clauses[index]);
                let found = reference(chosen().collect()).0;
                // short of the limit, the search agrees with trying everything
                if small && found != Found::Limit {
                    assert_eq!(
                        found == Found::Unsat,
                        brute(vars, chosen(), &order).is_none()
                    );
                }
                // a search that is stopped has not shown that there is none
                minimal &= found != Found::Limit;
                found == Found::Unsat
            };
            let every: Vec<usize> = (0..clauses.len()).collect();
            let mut core = find(&mut unsat, &[], false, &every);
            core.sort_unstable();
            expect.result = "unsat".into();
            expect.core = Some(core);
            expect.minimal = Some(minimal);
        }
    }
    expect
}

// ---------------------------------------------------------------------------
// The cases.

fn case(
    name: &str,
    vars: u32,
    clauses: &[&[i64]],
    prefer: &[i64],
    max_decisions: Option<u64>,
) -> Case {
    let clauses: Vec<Vec<i64>> = clauses.iter().map(|clause| clause.to_vec()).collect();
    let expect = expected(vars, &clauses, prefer, max_decisions);
    Case {
        name: name.into(),
        vars,
        clauses,
        prefer: prefer.to_vec(),
        max_decisions,
        expect,
    }
}

fn invalid(name: &str, vars: u32, clauses: &[&[i64]], prefer: &[i64], error: &str) -> Case {
    Case {
        name: name.into(),
        vars,
        clauses: clauses.iter().map(|clause| clause.to_vec()).collect(),
        prefer: prefer.to_vec(),
        max_decisions: None,
        expect: Expect {
            result: "invalid".into(),
            error: Some(error.into()),
            ..Expect::default()
        },
    }
}

/// Pigeonhole: `pigeons` pigeons, each in one of `holes` holes, no two in the
/// same hole. Unsatisfiable when there are more pigeons than holes, and slow
/// to prove so.
fn pigeonhole(pigeons: i64, holes: i64) -> Vec<Vec<i64>> {
    let var = |pigeon: i64, hole: i64| pigeon * holes + hole + 1;
    let mut clauses: Vec<Vec<i64>> = (0..pigeons)
        .map(|pigeon| (0..holes).map(|hole| var(pigeon, hole)).collect())
        .collect();
    for hole in 0..holes {
        for first in 0..pigeons {
            for second in first + 1..pigeons {
                clauses.push(vec![-var(first, hole), -var(second, hole)]);
            }
        }
    }
    clauses
}

/// xorshift64*, so the random cases are the same everywhere and every time.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    /// A number in `low..=high`.
    fn range(&mut self, low: u64, high: u64) -> u64 {
        low + self.next() % (high - low + 1)
    }

    fn lit(&mut self, vars: u32) -> i64 {
        let n = self.range(1, vars.into()) as i64;
        if self.next().is_multiple_of(2) { n } else { -n }
    }
}

/// A problem too large to try every assignment: three literals a clause,
/// around the ratio of clauses to variables where about half are satisfiable,
/// which is also where the search has the most to do.
fn large_random_case(rng: &mut Rng, index: usize) -> Case {
    let vars = rng.range(20, 36) as u32;
    let clauses: Vec<Vec<i64>> = (0..rng.range(4 * u64::from(vars), 5 * u64::from(vars)))
        .map(|_| (0..3).map(|_| rng.lit(vars)).collect())
        .collect();
    let prefer: Vec<i64> = (1..=i64::from(vars))
        .rev()
        .filter_map(|n| match rng.next() % 6 {
            0 | 1 => None,
            2 | 3 => Some(n),
            _ => Some(-n),
        })
        .collect();
    let expect = expected(vars, &clauses, &prefer, None);
    Case {
        name: format!("large-random-{index:02}"),
        vars,
        clauses,
        prefer,
        max_decisions: None,
        expect,
    }
}

fn random_case(rng: &mut Rng, index: usize) -> Case {
    let vars = rng.range(1, 8) as u32;
    let clauses: Vec<Vec<i64>> = (0..rng.range(0, 3 * u64::from(vars)))
        .map(|_| (0..rng.range(1, 3)).map(|_| rng.lit(vars)).collect())
        .collect();

    // A shuffled subset of the variables, each with a random polarity.
    let mut prefer: Vec<i64> = (1..=i64::from(vars)).collect();
    for i in (1..prefer.len()).rev() {
        prefer.swap(i, rng.range(0, i as u64) as usize);
    }
    prefer.truncate(rng.range(0, vars.into()) as usize);
    for n in &mut prefer {
        if rng.next().is_multiple_of(2) {
            *n = -*n;
        }
    }

    let max_decisions = rng.next().is_multiple_of(3).then(|| rng.range(0, 2));
    let expect = expected(vars, &clauses, &prefer, max_decisions);
    Case {
        name: format!("random-{index:03}"),
        vars,
        clauses,
        prefer,
        max_decisions,
        expect,
    }
}

fn cases() -> Vec<Case> {
    // Package problems below use these variables.
    // 1 = app, 2 = lib@1, 3 = lib@2, 4 = lib@3, 5 = extra (needed by lib@1 only)
    let install_app: &[i64] = &[1];
    let app_needs_lib: &[i64] = &[-1, 2, 3, 4];
    let one_lib: [&[i64]; 3] = [&[-2, -3], &[-2, -4], &[-3, -4]];
    let lib_1_needs_extra: &[i64] = &[-2, 5];
    let newest_first: &[i64] = &[-2, -3, -4];
    let base = [
        install_app,
        app_needs_lib,
        one_lib[0],
        one_lib[1],
        one_lib[2],
        lib_1_needs_extra,
    ];
    let with =
        |more: &[&'static [i64]]| -> Vec<&[i64]> { base.iter().chain(more).copied().collect() };

    let pigeons = pigeonhole(4, 3);
    let pigeons: Vec<&[i64]> = pigeons.iter().map(Vec::as_slice).collect();

    let mut cases = vec![
        // The edges of the input.
        case("no-variables", 0, &[], &[], None),
        case("no-clauses-defaults-to-false", 3, &[], &[], None),
        case("no-clauses-follows-preferences", 3, &[], &[3, -1], None),
        case("empty-clause", 2, &[&[1], &[], &[2]], &[], None),
        case("two-empty-clauses", 1, &[&[], &[]], &[], None),
        case(
            "repeated-literal",
            2,
            &[&[1, 1], &[-1, 2, 2, -1]],
            &[],
            None,
        ),
        case(
            "clause-with-both-polarities",
            2,
            &[&[1, -1], &[2, -2, 1]],
            &[],
            None,
        ),
        case(
            "only-clauses-with-both-polarities-and-empty",
            1,
            &[&[1, -1], &[]],
            &[],
            None,
        ),
        case("unit-clauses", 3, &[&[2], &[-3], &[2]], &[3, -2, 1], None),
        case(
            "contradicting-units",
            2,
            &[&[2], &[1], &[-1], &[-2]],
            &[],
            None,
        ),
        case(
            "contradiction-by-propagation",
            3,
            &[&[1], &[-1, 2], &[-2, 3], &[-3, -1]],
            &[],
            None,
        ),
        // The preference order.
        case("earlier-preference-wins", 2, &[&[-1, -2]], &[1, 2], None),
        case(
            "earlier-preference-wins-reversed",
            2,
            &[&[-1, -2]],
            &[2, 1],
            None,
        ),
        case(
            "unlisted-variables-come-last",
            3,
            &[&[1, 2], &[-2, 3]],
            &[2],
            None,
        ),
        case(
            "unlisted-variables-prefer-false-in-index-order",
            3,
            &[&[1, 2, 3]],
            &[],
            None,
        ),
        case("preference-cannot-be-met", 2, &[&[-1]], &[1, 2], None),
        case(
            "backtracks-past-a-reversed-decision",
            4,
            &[&[-1, -2, 3], &[-1, -2, -3], &[-1, 2, 4], &[-1, 2, -4]],
            &[1, 2, 3, 4],
            None,
        ),
        // Package problems.
        case("installs-newest", 5, &base, newest_first, None),
        case(
            "installs-oldest-when-preferred",
            5,
            &base,
            &[-4, -3, -2],
            None,
        ),
        case(
            "does-not-install-what-nothing-needs",
            5,
            &base[1..],
            newest_first,
            None,
        ),
        case(
            "falls-back-when-newest-conflicts",
            5,
            &with(&[&[-1, -4]]),
            newest_first,
            None,
        ),
        case(
            "falls-back-twice-and-pulls-in-dependency",
            5,
            &with(&[&[-1, -4], &[-3]]),
            newest_first,
            None,
        ),
        case(
            "frozen-version-holds",
            5,
            &with(&[&[2]]),
            newest_first,
            None,
        ),
        case(
            "frozen-version-blocks-install",
            5,
            &with(&[&[2], &[-1, -2]]),
            newest_first,
            None,
        ),
        case(
            "no-candidate-is-installable",
            5,
            &with(&[&[-2], &[-3], &[-4]]),
            newest_first,
            None,
        ),
        case(
            "keeps-installed-over-newest-when-preferred",
            5,
            &base,
            &[3, -2, -4],
            None,
        ),
        case(
            "higher-ranked-package-holds-back-lower",
            4,
            &[&[1, 2], &[-1, -2], &[3, 4], &[-3, -4], &[-2, -4]],
            &[-1, -3],
            None,
        ),
        case(
            "lower-ranked-package-holds-back-higher-when-reordered",
            4,
            &[&[1, 2], &[-1, -2], &[3, 4], &[-3, -4], &[-2, -4]],
            &[-3, -1],
            None,
        ),
        // The limit.
        case(
            "limit-zero-with-nothing-to-decide",
            2,
            &[&[1], &[-1, 2]],
            &[],
            Some(0),
        ),
        case(
            "limit-zero-with-a-decision-to-make",
            2,
            &[&[1, 2]],
            &[],
            Some(0),
        ),
        case("limit-exactly-enough", 3, &[], &[], Some(3)),
        case("limit-one-short", 3, &[], &[], Some(2)),
        case("pigeonhole-4-into-3", 12, &pigeons, &[], None),
        case("pigeonhole-4-into-3-limit", 12, &pigeons, &[], Some(3)),
        case(
            "pigeonhole-4-into-3-core-not-minimal",
            12,
            &pigeons,
            &[],
            Some(8),
        ),
        // Invalid problems.
        invalid(
            "unknown-variable-in-clause",
            2,
            &[&[1, -3]],
            &[],
            "unknown-variable",
        ),
        invalid(
            "unknown-variable-in-preference",
            2,
            &[&[1]],
            &[3],
            "unknown-variable",
        ),
        invalid(
            "unknown-variable-with-no-variables",
            0,
            &[&[1]],
            &[],
            "unknown-variable",
        ),
        invalid(
            "duplicate-preference",
            2,
            &[],
            &[1, 2, 1],
            "duplicate-preference",
        ),
        invalid(
            "duplicate-preference-other-polarity",
            2,
            &[],
            &[1, -1],
            "duplicate-preference",
        ),
        invalid(
            "clause-error-reported-before-preference-error",
            1,
            &[&[2]],
            &[1, 1],
            "unknown-variable",
        ),
        invalid(
            "first-preference-error-is-reported",
            1,
            &[],
            &[1, 1, 2],
            "duplicate-preference",
        ),
    ];

    let mut rng = Rng(0x05A7_05A7_05A7_05A7);
    cases.extend((0..120).map(|index| random_case(&mut rng, index)));
    let mut rng = Rng(0x1A26_E1A2_6E1A_26E1);
    cases.extend((0..24).map(|index| large_random_case(&mut rng, index)));
    cases
}

fn expect_of<'a>(cases: &'a [Case], name: &str) -> &'a Expect {
    &cases.iter().find(|case| case.name == name).unwrap().expect
}

// ---------------------------------------------------------------------------
// The tests.

#[test]
fn cases_pass() {
    let cases = cases();
    for case in &cases {
        assert_eq!(case.run(), case.expect, "{}", case.name);
    }
    let names: BTreeSet<_> = cases.iter().map(|c| &c.name).collect();
    assert_eq!(names.len(), cases.len(), "case names must be unique");

    // every kind of result is exercised, by the random cases too
    for result in ["sat", "unsat", "limit", "invalid"] {
        assert!(cases.iter().any(|c| c.expect.result == result), "{result}");
    }
    for result in ["sat", "unsat", "limit"] {
        let random = |c: &&Case| c.name.starts_with("random-") && c.expect.result == result;
        assert!(
            cases.iter().filter(random).count() >= 5,
            "few random {result}"
        );
    }
    assert!(cases.iter().any(|c| c.expect.minimal == Some(false)));
    assert!(
        cases
            .iter()
            .any(|c| c.expect.conflicts > Some(1) && c.expect.result == "sat")
    );
}

/// The reference code decides what the cases expect, so pin the ones whose
/// answer is plain from reading them.
#[test]
fn package_cases_expect_what_they_say() {
    let cases = cases();
    let model = |name: &str| expect_of(&cases, name).model.clone().unwrap();
    let core = |name: &str| expect_of(&cases, name).core.clone().unwrap();

    assert_eq!(model("installs-newest"), [1, -2, -3, 4, -5]);
    assert_eq!(model("installs-oldest-when-preferred"), [1, 2, -3, -4, 5]);
    assert_eq!(
        model("does-not-install-what-nothing-needs"),
        [-1, -2, -3, -4, -5]
    );
    assert_eq!(
        model("falls-back-when-newest-conflicts"),
        [1, -2, 3, -4, -5]
    );
    assert_eq!(
        model("falls-back-twice-and-pulls-in-dependency"),
        [1, 2, -3, -4, 5]
    );
    assert_eq!(model("frozen-version-holds"), [1, 2, -3, -4, 5]);
    assert_eq!(
        model("keeps-installed-over-newest-when-preferred"),
        [1, -2, 3, -4, -5]
    );
    assert_eq!(
        model("higher-ranked-package-holds-back-lower"),
        [-1, 2, 3, -4]
    );
    assert_eq!(
        model("lower-ranked-package-holds-back-higher-when-reordered"),
        [1, -2, -3, 4]
    );
    assert_eq!(model("earlier-preference-wins"), [1, -2]);
    assert_eq!(model("earlier-preference-wins-reversed"), [-1, 2]);

    // install app, app conflicts with lib@1, lib@1 is frozen
    assert_eq!(core("frozen-version-blocks-install"), [0, 6, 7]);
    // install app, app needs lib, and the three clauses ruling each lib out
    assert_eq!(core("no-candidate-is-installable"), [0, 1, 6, 7, 8]);
    assert_eq!(core("empty-clause"), [1]);
    // the first is enough, so the second is not looked among
    assert_eq!(core("two-empty-clauses"), [0]);
    // Either pair would do. The second half is looked among first, given
    // the first, and one clause of it is enough against the pair it meets.
    assert_eq!(core("contradicting-units"), [1, 2]);

    let limited = expect_of(&cases, "pigeonhole-4-into-3-core-not-minimal");
    let unlimited = expect_of(&cases, "pigeonhole-4-into-3");
    assert_eq!(
        (limited.result.as_str(), limited.minimal),
        ("unsat", Some(false))
    );
    assert_eq!(unlimited.minimal, Some(true));
    // every pigeonhole clause is needed, so the limit only costs the proof of it
    assert_eq!(limited.core, unlimited.core);
    assert_eq!(unlimited.core, Some((0..22).collect()));
}

/// Problems too large to try every assignment, checked against the reference
/// search alone.
#[test]
fn larger_random_problems_match_the_reference_search() {
    let mut rng = Rng(0xD1CE_D1CE_D1CE_D1CE);
    for round in 0..40 {
        let vars = rng.range(10, 30) as u32;
        // Around the ratio of clauses to variables where about half are
        // satisfiable.
        let clauses: Vec<Vec<i64>> = (0..rng.range(3 * u64::from(vars), 5 * u64::from(vars)))
            .map(|_| (0..3).map(|_| rng.lit(vars)).collect())
            .collect();
        let prefer: Vec<i64> = (1..=i64::from(vars))
            .rev()
            .filter_map(|n| match rng.next() % 6 {
                0 | 1 => None,
                2 | 3 => Some(n),
                _ => Some(-n),
            })
            .collect();
        let order = full_order(vars, &prefer);

        let mut reference = Reference {
            clauses: clauses.iter().collect(),
            order: &order,
            max_decisions: None,
            decisions: 0,
            conflicts: 0,
        };
        let found = reference.run(vars);

        let case = Case {
            name: format!("round {round}"),
            vars,
            clauses: clauses.clone(),
            prefer,
            max_decisions: None,
            expect: Expect::default(),
        };
        let got = case.run();
        assert_eq!(got.decisions, Some(reference.decisions), "{}", case.name);
        assert_eq!(got.conflicts, Some(reference.conflicts), "{}", case.name);
        match found {
            Found::Sat(values) => assert_eq!(got.model, Some(model_lits(&values)), "{}", case.name),
            Found::Unsat => {
                assert_eq!(got.result, "unsat", "{}", case.name);
                // the core has no model, and loses that with any clause gone
                let core = got.core.unwrap();
                let run = |skip: Option<usize>| {
                    let kept = core.iter().filter(|&&index| Some(index) != skip);
                    let mut reference = Reference {
                        clauses: kept.map(|&index| &clauses[index]).collect(),
                        order: &order,
                        max_decisions: None,
                        decisions: 0,
                        conflicts: 0,
                    };
                    reference.run(vars)
                };
                assert_eq!(run(None), Found::Unsat, "{}", case.name);
                for &index in &core {
                    assert_ne!(
                        run(Some(index)),
                        Found::Unsat,
                        "{} without {index}",
                        case.name
                    );
                }
            }
            Found::Limit => unreachable!(),
        }
    }
}

#[test]
fn dimacs_round_trip() {
    for n in [
        1,
        -1,
        2,
        -7,
        i64::from(u32::MAX) + 1,
        -(i64::from(u32::MAX) + 1),
    ] {
        assert_eq!(Lit::from_dimacs(n).unwrap().to_dimacs(), n);
    }
    assert_eq!(Lit::from_dimacs(0), None);
    assert_eq!(Lit::from_dimacs(i64::from(u32::MAX) + 2), None);
    assert_eq!(Lit::from_dimacs(i64::MIN), None);

    let lit = Lit::from_dimacs(-3).unwrap();
    assert_eq!((lit.var().index(), lit.is_negated()), (2, true));
    assert_eq!(!lit, lit.var().positive());
}

#[test]
fn vectors_on_disk() {
    let on_disk: Vec<Case> = vectors::load(VECTORS);
    for case in &on_disk {
        assert_eq!(case.run(), case.expect, "{}", case.name);
    }
    // the committed file holds exactly the cases the code builds
    vectors::assert_current(VECTORS, &on_disk, &cases());
}

#[test]
#[ignore = "rewrites testdata/vectors/solve.json"]
fn regenerate_vectors() {
    let cases = cases();
    for case in &cases {
        assert_eq!(case.run(), case.expect, "{}", case.name);
    }
    // One case per line, so a changed case is a changed line.
    vectors::write(VECTORS, &cases, Layout::Lines);
}
