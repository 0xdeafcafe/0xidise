# Oxidise

Oxidise proposes small Rust functions from observed behavior and checks translations against a reference implementation. The Rust crate has no external dependencies. It runs offline on the CPU.

## Generate a candidate

An adapter runs a deterministic function on ten inputs and supplies the outputs in the same order. Use an interpreter for lifted code, or a reference implementation for a standalone experiment. The current generator accepts one unsigned 32-bit argument and one unsigned 32-bit result. It consumes observations, so it needs no C parser. It cannot infer an ABI or translate arbitrary lifted C.

Print the probe inputs, then try a batch of two functions.

```sh
cargo run --release --offline -- probes
```

```sh
printf '%s\n' '0 1 11 2 11 11 11 11 11 11' '0 1 31 2 15 31 31 31 31 31' | cargo run --release --offline -- neural
```

Each line contains ten decimal output words. The result is one independent Rust function per line, or `unsupported`. Replace `neural` with `search` for direct enumeration. Do not silently substitute a returned zero for an unknown call, fault or unavailable observation. Skip that function until the adapter can model it.

| Method | How it proposes Rust |
| --- | --- |
| `search` | Try each of eight operators and stop at the first probe match. |
| `neural` | Train a tiny 80 → 16 → 8 classifier once per batch. Predict one operator from relationships among inputs and outputs. Reject a failed guess. |

Both methods solve for a single literal using the outputs at 0, 1 or u32::MAX. They check all ten probes and print Rust from the resulting expression. The operators are min, max, wrapping addition, wrapping multiplication, AND, OR, XOR and wrapping subtraction from a constant. Training uses 24,000 synthetic examples with odd constants. No LLM or game data is used for training or inference.

## Measure

```sh
cargo run --release --offline -- bench
```

The benchmark uses 2,048 synthetic functions with held-out even constants across the same eight operators. An exact match recovers both the operator and literal. Timing includes prediction or search, probe checks and formatting successful candidates. It reports the median of seven batches, excluding training, collecting probes, I/O, compiling output and independent verification. This measures generalization to new constants within a fixed grammar. It cannot predict coverage of a new codebase.

## Verify

Matching ten examples can miss a branch. The unit test `finite_probes_are_not_a_proof` shows an incorrect candidate that passes every probe. Validate generated Rust separately before using it.

Implement [Machine](src/verify.rs) to define visible state, ordered events and fault injection for an adapter. Pass the initial fixture and two closures to `verify::check`. The checker runs the reference and candidate on independent clones, repeats with a forced fault at every observed event and stops at the first difference. Record the input seed alongside any failure. Traces can include calls to external APIs when an adapter supplies deterministic replies and effects. If an API cannot be modeled, leave the case unresolved.

The checker covers only the supplied fixtures and chosen observables. Keep project-specific adapters, inputs and outputs under the Git-ignored `.local/` directory.
