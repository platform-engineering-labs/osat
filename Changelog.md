# Changelog

Notable changes to osat, newest first. Versions follow [semantic versioning](https://semver.org); while
the version is 0.x, a minor release may change the API.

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
