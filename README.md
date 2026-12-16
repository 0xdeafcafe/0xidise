# Oxidise

Oxidise generates small Rust expressions locally and checks candidate translations against a reference implementation. The crate has no external dependencies. It runs offline on the CPU. Unsolved cases return `unsupported`. There is no remote model or paid fallback.

## Local synthesis

The generator consumes observations of one deterministic `u32 -> u32` function. An adapter supplies the calling convention and runs a lifted-code interpreter or another reference implementation. Oxidise does not parse arbitrary C, recover types or infer a whole function's effects.

```rust
use oxidise::hybrid::{Engine, Observations};

let engine = Engine::default();
let observations = Observations::observe(|x| (x >> 8) & 255);
let result = engine.solve(&observations, true, |p| p.eval(0x1234) == 0x12);
println!("{}", result.program.unwrap().rust());
```

Reuse one engine per batch. The last argument can reject a candidate and resume search. The callback should check cases beyond the observations used to synthesize it.

1. Try a single operation directly. A successful match skips both model training and table construction.
2. On a miss, the local network ranks eight possible first operations using ten probe outputs. It trains once per engine on 24,000 synthetic compositions. No project data enters training.
3. Search those families in ranked order, solving the second literal algebraically. A wrong ranking changes when a family is tried. Every family remains available. Different orders can choose different expressions that agree on sampled inputs.
4. Require the candidate to satisfy all 281 observations and the caller's acceptance check. If search runs out of candidates, report the function as unresolved.

| Position | Operators and literals |
| --- | --- |
| First, optional | Left shift, logical right shift or rotate right by 1–31. Wrapping addition, wrapping multiplication, AND, OR or XOR with 1–255. |
| Last | Min, max, wrapping addition, wrapping multiplication, AND, OR, XOR or wrapping subtraction from a constant. Infer one representative `u32` literal per operator from the observations. |

The network has 80 inputs, 16 ReLU units and eight outputs. Search tries up to 1,368 prefixes. The extra observations cover small values, word boundaries and every carry position near unsigned wraparound for an 8-bit addend. Some constants are indistinguishable on these inputs. The solver does not enumerate every possible constant.

## CLI

Build and exercise the two-operation search on a byte extractor.

```sh
cargo build --release --offline
target/release/oxidise inputs | awk '{for(i=1;i<=NF;i++) $i=int($i/256)%256; print}' | target/release/oxidise hybrid
```

Provide one line of decimal output words per function, in input order. Each output line is an independent Rust candidate or `unsupported`. An unknown API, fault or unavailable observation needs an explicit model or an unresolved case. Substituting zero can hide a real difference.

| Inputs | Mode | Search |
| --- | --- | --- |
| `inputs` (281) | `hybrid` | Direct first, then neural ordering |
| `inputs` (281) | `enumerate` | Same grammar and checks in fixed order |
| `probes` (10) | `search` | Single operation only |
| `probes` (10) | `neural` | Separate single-operation network, one guess |

## Measure

```sh
cargo run --release --offline -- bench
```

The single-operation benchmark scores exact operator and literal recovery. The composition benchmark uses 2,048 synthetic functions, 32 per operator pair, with even literals held out of training. Some simplify to one operation. It validates behavior on small values and a separate spread of 32-bit inputs, excluding synthesis inputs. It reports incorrect matches and declined cases separately.

Timings are medians of seven warmed batches and include candidate selection, observation checks and formatting successful output. They exclude training, reference execution, I/O, compiling output and independent validation. The synthetic benchmark measures this grammar only. Compare both search orders on each target corpus before assuming a speedup.

## Check observable behavior

Matching examples can miss a branch. Validate generated Rust separately before using it. Implement [Machine](src/verify.rs) to define visible state, ordered events and fault injection for an adapter. Pass the initial fixture and two closures to `verify::check`. The checker runs reference and candidate on independent clones, repeats with a forced fault at every observed event and stops at the first difference. Record the input seed alongside any failure.

Traces can include calls to external APIs when an adapter supplies deterministic replies and effects. The checker covers only the supplied fixtures and chosen observables. Keep project-specific adapters, inputs and outputs under the Git-ignored `.local/` directory.
