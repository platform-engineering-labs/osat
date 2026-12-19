# osat

A SAT solver for package dependency resolution, written in Rust.

It returns one solution, chosen by a caller-supplied preference order, and is specified tightly enough
that the Go implementation, [osat-go](https://github.com/platform-engineering-labs/osat-go), returns
the same one for the same input.

- The rules that define the result are in the crate documentation at the top of
  [src/lib.rs](src/lib.rs) (`cargo doc --open`).
- [testdata/vectors](testdata/vectors) holds the cases any other implementation has to agree on.

## Use

```rust
use osat::{Outcome, Problem};

let mut problem = Problem::new();
let app = problem.new_var();
let lib_1 = problem.new_var();
let lib_2 = problem.new_var();

problem.add_clause([app.positive()]); // install app
problem.add_clause([app.negative(), lib_1.positive(), lib_2.positive()]); // app needs lib
problem.add_clause([lib_1.negative(), lib_2.negative()]); // one version of lib

// Avoid the oldest version first, so the newest is the one that is left.
problem.prefer(lib_1.negative());
problem.prefer(lib_2.negative());

match problem.solve()?.outcome {
    Outcome::Sat(model) => assert!(model.value(lib_2)),
    Outcome::Unsat(core) => println!("these clauses cannot hold together: {:?}", core.clauses),
    Outcome::Limit => unreachable!("no limit was set"),
}
```

The solver knows nothing about packages. The caller turns packages, requirements and policy into
variables, clauses and a preference order, and reads the answer back:

- A preference is a literal the caller would like to be true. Earlier preferences always win over
  later ones, and a variable with no preference is false unless something needs it to be true.
- When there is no solution, the result is a set of clauses that cannot hold together, as the indexes
  `add_clause` returned, with no clause in it that could be left out.
- `solve_with` takes a limit on the number of decisions, for callers that would sooner give up than
  wait on a hard problem.

## Test vectors

The vectors are generated from the same cases the tests run. The expected result of each comes from
reference code in the tests, not from the solver. After changing the cases:

```
cargo test --test solve -- --ignored regenerate_vectors
```

## License

Apache-2.0. See [LICENSE](LICENSE).
