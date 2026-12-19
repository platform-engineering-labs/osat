//! The search: decisions in preference order, unit propagation with two
//! watched literals, and chronological backtracking.
//!
//! Literals are plain codes here: `2 * variable` for the positive literal and
//! one more for the negative, so `code ^ 1` is the negation.

use crate::{Lit, Stats};

pub(crate) enum Found {
    Sat(Vec<bool>),
    Unsat,
    Limit,
}

const TRUE: i8 = 1;
const FALSE: i8 = -1;
const UNSET: i8 = 0;

fn value_of(values: &[i8], code: usize) -> i8 {
    let value = values[code >> 1];
    if code & 1 == 1 { -value } else { value }
}

struct Decision {
    /// Length of the trail before the decision was made.
    mark: usize,
    code: usize,
    /// Where in the order the decision's variable is.
    position: usize,
    reversed: bool,
}

struct Search {
    /// Clauses of two or more distinct literals. The first two are watched.
    clauses: Vec<Vec<usize>>,
    /// For each literal code, the clauses watching it.
    watches: Vec<Vec<usize>>,
    /// For each variable.
    values: Vec<i8>,
    /// Assigned literals, oldest first.
    trail: Vec<usize>,
    /// Trail entries before this have been propagated.
    head: usize,
}

impl Search {
    /// Makes `code` true. It must be unassigned.
    fn assign(&mut self, code: usize) {
        self.values[code >> 1] = if code & 1 == 1 { FALSE } else { TRUE };
        self.trail.push(code);
    }

    fn undo_to(&mut self, mark: usize) {
        for code in self.trail.drain(mark..) {
            self.values[code >> 1] = UNSET;
        }
        self.head = mark;
    }

    /// Assigns everything the trail forces. Returns true on a conflict.
    fn propagate(&mut self) -> bool {
        while self.head < self.trail.len() {
            let falsified = self.trail[self.head] ^ 1;
            self.head += 1;

            // Clauses that stop watching `falsified` are dropped from its list
            // by compacting it in place; `kept` is the length of the result.
            let mut watching = std::mem::take(&mut self.watches[falsified]);
            let mut kept = 0;
            let mut conflict = false;
            let mut next = 0;
            while next < watching.len() {
                let index = watching[next];
                next += 1;
                let clause = &mut self.clauses[index];
                if clause[0] == falsified {
                    clause.swap(0, 1);
                }
                if value_of(&self.values, clause[0]) == TRUE {
                    watching[kept] = index;
                    kept += 1;
                    continue;
                }
                let other = (2..clause.len()).find(|&k| value_of(&self.values, clause[k]) != FALSE);
                if let Some(k) = other {
                    clause.swap(1, k);
                    self.watches[clause[1]].push(index);
                    continue;
                }
                watching[kept] = index;
                kept += 1;
                let forced = clause[0];
                if value_of(&self.values, forced) == FALSE {
                    conflict = true;
                    watching.copy_within(next.., kept);
                    kept += watching.len() - next;
                    break;
                }
                self.assign(forced);
            }
            watching.truncate(kept);
            self.watches[falsified] = watching;
            if conflict {
                return true;
            }
        }
        false
    }
}

/// Searches for the best model of `clauses` in `order`, which must list every
/// variable exactly once.
pub(crate) fn search<'a>(
    num_vars: usize,
    clauses: impl Iterator<Item = &'a Vec<Lit>>,
    order: &[Lit],
    max_decisions: Option<u64>,
) -> (Found, Stats) {
    let mut search = Search {
        clauses: Vec::new(),
        watches: vec![Vec::new(); num_vars * 2],
        values: vec![UNSET; num_vars],
        trail: Vec::new(),
        head: 0,
    };
    let mut stats = Stats::default();

    let mut conflict = false;
    for clause in clauses {
        let mut codes: Vec<usize> = clause.iter().map(|lit| lit.code()).collect();
        codes.sort_unstable();
        codes.dedup();
        // Sorted, a literal and its negation are neighbours.
        if codes.windows(2).any(|pair| pair[0] ^ 1 == pair[1]) {
            continue;
        }
        match codes[..] {
            [] => conflict = true,
            [unit] => match value_of(&search.values, unit) {
                UNSET => search.assign(unit),
                FALSE => conflict = true,
                _ => {}
            },
            [first, second, ..] => {
                let index = search.clauses.len();
                search.watches[first].push(index);
                search.watches[second].push(index);
                search.clauses.push(codes);
            }
        }
    }
    conflict = conflict || search.propagate();

    let mut decisions: Vec<Decision> = Vec::new();
    let mut position = 0;
    loop {
        if conflict {
            stats.conflicts += 1;
            // Back to the most recent decision that has not been reversed.
            let decision = loop {
                match decisions.pop() {
                    None => return (Found::Unsat, stats),
                    Some(decision) if decision.reversed => {}
                    Some(decision) => break decision,
                }
            };
            search.undo_to(decision.mark);
            search.assign(decision.code ^ 1);
            position = decision.position + 1;
            decisions.push(Decision {
                code: decision.code ^ 1,
                reversed: true,
                ..decision
            });
            conflict = search.propagate();
            continue;
        }

        // Everything before `position` in the order is assigned.
        while position < order.len()
            && search.values[order[position].var().index() as usize] != UNSET
        {
            position += 1;
        }
        if position == order.len() {
            let values = search.values.iter().map(|&value| value == TRUE).collect();
            return (Found::Sat(values), stats);
        }
        if max_decisions == Some(stats.decisions) {
            return (Found::Limit, stats);
        }
        stats.decisions += 1;
        let code = order[position].code();
        decisions.push(Decision {
            mark: search.trail.len(),
            code,
            position,
            reversed: false,
        });
        search.assign(code);
        position += 1;
        conflict = search.propagate();
    }
}
