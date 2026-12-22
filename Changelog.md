# Changelog

Notable changes to osat, newest first. Versions follow [semantic versioning](https://semver.org); while
the version is 0.x, a minor release may change the API.

## v0.2.0 - 2026-12-22

**A core is found another way, and may be another core.** The clauses that cannot hold together
are found by dividing the clauses in two, again and again, and looking where they are. It was
done by leaving out one clause at a time, which took one search for each clause of the problem:
a problem of 20,000 packages with no solution was not explained in ten minutes, and is now in
about a second.

- A problem with more than one core may now give a different one. Either way no clause of it
  could be left out. The new way keeps the clauses that were added first where it has a choice,
  and the old one kept those added last. 43 of the 64 vectors without a model have a new core.
- A model, the counts of decisions and conflicts, and whether a problem has a model at all are
  as they were.
- With a limit, a search that is stopped counts as one that found a model, as before, and the
  core is reported as not minimal. More searches of a part of the clauses are made than before,
  so a limit is more often hit by one of them.
- The rule is in the crate documentation, under "The core".

## v0.1.1 - 2026-12-21

No change to the library, which still has no dependencies.

- The vector tests use the harness from [pelz](https://github.com/platform-engineering-labs/pelz),
  as a test-only dependency. The vectors are unchanged.

## v0.1.0 - 2026-12-19

The first release: a SAT solver for package dependency resolution, as a Rust library with no
dependencies.

- A problem is variables, clauses and an ordered list of preferred literals. The result is the one
  satisfying assignment that is best in that order: earlier preferences always win over later ones,
  and a variable with no preference is false unless something needs it to be true.
- When nothing satisfies the clauses, the result is a core: the clauses that cannot hold together,
  with none that could be left out.
- An optional limit on the number of decisions a search may make.
- The result, including the counts of decisions and conflicts, is defined by rules in the crate
  documentation and not by how the search runs, so another implementation can return the same one.
  [osat-go](https://github.com/platform-engineering-labs/osat-go) does.
- Test vectors in `testdata/vectors/solve.json` that any implementation has to agree on. Their
  expected results come from reference code in the tests, not from the solver.
