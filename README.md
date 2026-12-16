# Oxidise

Oxidise generates Rust from typed operations or execution traces. It runs offline on the CPU with no external dependencies or remote model calls.

## From lifted IR to Rust

Map the lifter's operations to [`oxidise::ir::Function`](src/ir.rs) and call `compile()`. This path needs no samples or training. The adapter defines the calling convention, address calculations, memory semantics and which result to return. Oxidise has no built-in parser for a specific executable format or C dialect.

Run the [standalone example](examples/ir.rs) to emit a Rust function that reads and byte-swaps a 16-bit value only when enabled.

```sh
cargo run --offline --example ir
```

Inputs occupy the first slots. Each operation except a store appends one result. A block ends in a return, branch, call or tail transfer. Child blocks inherit the parent slots and have separate local slots. Use branches for conditional effects. A select chooses between values that have already been computed.

The compiler checks types, literal widths, slot availability and return types on all paths. It supports booleans and 8-, 16-, 32- and 64-bit integers. Arithmetic wraps at the operand width. The generated function drops unused inputs and pure computations. Its `used_inputs` metadata lists the retained parameter indices in order. Loops and atomic operations are outside this IR.

### Reading and writing memory

Run the [increment example](examples/store.rs) to emit a standalone trait and a function that reads, increments and writes a word.

```sh
cargo run --offline --example store
```

`Op::Store { address, value }` takes a `u32` address. The value type selects the access width, with `u8`, `u16` and `u32` writing 1, 2 and 4 bytes respectively. A store allocates no slot. Use the compiled function's metadata to supply its final argument.

| calls_host | writes_memory | reads_memory | Extra argument |
|---|---|---|---|
| false | false | false | None |
| false | false | true | A fallible `read(address, width_in_bytes)` callback |
| false | true | either | A mutable [`Memory`](src/ir/memory.rs) shared by all reads and writes |
| true | either | either | A mutable [`Host`](src/ir/host.rs) shared by calls, reads and writes |

Import `oxidise::ir::Memory` in the generated module or prepend `oxidise::ir::MEMORY_SOURCE` once for a standalone module. The adapter defines byte order, address mapping and failure behavior. Values crossing this interface are zero-extended to `u32`.

Accesses on the chosen path execute in order, including repeated stores and unused reads. The first error propagates immediately. Earlier writes remain committed. Oxidise performs no rollback and makes no atomicity guarantee for an individual access or a sequence of accesses.

### Calls and tail transfers

The [calls example](examples/calls.rs) emits a standalone program. It calls a known service, passes the result to a runtime-selected destination and checks that an unknown destination returns an error.

```sh
cargo run --offline --example calls
```

Use a literal for a direct target or a slot for an indirect target. Targets, arguments and dispatch results are `u32` words. The adapter defines their meaning and order.

- `Exit::Call` runs `Host::dispatch(Transfer::Call, target, arguments)` once, even if the result is unused. On success the next block inherits the current slots and one new result slot. An error skips the continuation.
- `Exit::TailCall` returns the result of `Host::dispatch(Transfer::Tail, target, arguments)` directly. Set `pointer` to `None` with `compile()` or supply the restored stack pointer with `compile_with_stack()`.

Import `Host`, `Transfer` and `Memory` from `oxidise::ir`, or prepend `MEMORY_SOURCE` followed by `HOST_SOURCE` once. The host can invoke another translated function, implement a service or return an explicit error. Treat targets as guest identifiers. Resolve them through bindings and check the argument list before use. The memory flags include explicit accesses in linked functions. Host dispatch can also change the shared memory.

The adapter must model stack cleanup and any changes to registers or flags visible to the continuation. Oxidise checks slot types and ordering. The host is responsible for matching the actual calling convention and service behavior.

### Linking translated functions

The [link example](examples/link.rs) passes three machine words at a call site. Only the second word affects the result. Both Rust functions take a single parameter.

```sh
cargo run --offline --example link
```

```rust
pub fn sub_00000010(value: u32) -> u32 {
    self::sub_00000020(value)
}
```

Give [`Linker::define_all`](src/ir/link.rs) a `BTreeMap` from guest addresses to `(Function, Option<StackLayout>)`. It discovers constant targets after simplification and processes callees before callers. Emit the returned sources together in one Rust module. The batch leaves the linker unchanged on error. To add one definition at a time, use `define` in callee-first order. Use `Linker::compile` for a root that calls existing definitions.

Each linked function has a primary `u32` result and declares one original input per argument word. Inputs may be `u32` or `bool` (nonzero means true). Supply all argument words in the original order. Oxidise checks the full list and uses the callee's live input indices to emit a smaller direct call. It propagates those dependencies through callers. Loads, stores and earlier calls still execute even if their results drop out of the argument list.

`linked_targets` lists direct links in source order. The caller inherits the callee's memory and host requirements. Scalar transfers to unresolved targets, dynamic destinations and recursive back edges retain the fallible host interface. Host dispatch is unnecessary for a fully linked graph of pure functions.

### Discovering a call graph

Start with one or more entry addresses and supply a resolver. The [graph example](examples/graph.rs) links a returning call, a tail call and a memory read. Its generated program checks the result and propagates a read error through both calls.

```sh
cargo run --offline --example graph
```

```rust
let graph = linker.link_from([entry], |id| {
    Ok(lift(id).map(|function| (function, None)))
})?;
```

Return `Some((function, layout))` for a known address, `None` for an unavailable address or an error to abort. Oxidise simplifies the IR before following literal targets. It requests each reachable address at most once per operation, reuses registered dependencies and emits shared callees once. A missing or already registered root, a resolver error or a validation error leaves the linker unchanged. The error includes the failing address.

`graph.functions` contains the new definitions. Emit them alongside any earlier definitions. Each function's `link_depth` counts the longest static chain of direct Rust calls and tail calls below it. A leaf has depth zero. `graph.boundaries` identifies each remaining host transfer in the new bodies by caller, transfer kind and reason (`Missing`, `Indirect` or `Recursive`). Check the root's `calls_host` to include host requirements inherited from earlier definitions. The host can only return a single word.

### Recovering struct fields

Use [`Linker::link_with_views`](src/ir/link.rs) with the same roots and resolver as `link_from` to infer layouts across newly linked functions. The [views example](examples/views.rs) increments a 16-bit field and then calls a function that reads a 32-bit field from the same base. Each function alone supplies only one offset.

```sh
cargo run --offline --example views
```

```rust
let record_view = View00000010Base0(record);
let halfword = record_view.field_04(memory)?;
record_view.set_field_04(memory, halfword.wrapping_add(1u16))?;
```

Emit each `graph.structs` entry's `source` once alongside the functions. The existing memory and host interfaces still apply. Each view holds a guest address. A getter or setter performs one access with the original width, wrapping address arithmetic and error propagation. Different views can alias. Reads on untaken branches stay unevaluated.

The [analysis](src/ir/views.rs) follows constant additions and subtractions from a non-stack `u32` input or a particular loaded word. It combines evidence when a direct call passes the same base unchanged, including through forwarding functions. At least two distinct nonnegative offsets must agree on widths and have disjoint byte ranges. Overlaps, conflicting widths or negative offsets disqualify that group. Dynamic indexing, stack slots and absolute addresses keep their original memory operations.

Names use hexadecimal offsets. `functions` lists the definitions accessing a layout. Each field records its offset, type and static read and write counts. These groups describe observed uses of an address. They cannot establish original type names, object boundaries, alignment, ownership or whether adjacent fields were array elements. Regular `link_from` keeps raw accesses and returns an empty `structs` list.

### Suggesting names locally

Use [`Linker::link_named`](src/ir/link.rs) with the same roots and resolver as `link_with_views`. The [example](examples/names.rs) prints a standalone program. Run it with `-- --plain` to see the same translation with neutral names.

```sh
cargo run --offline --release --example names
```

```rust
let record_view = View00000010Base0(record);
let counter = record_view.counter_0c(memory)?;
record_view.set_counter_0c(memory, counter.wrapping_add(1u32))?;
```

The [naming pass](src/ir/naming.rs) collects 18 observations about uses of loaded values after simplification and field recovery. It combines evidence across loads from a shared field. For example, a value that gets incremented and written to the same location suggests a counter. A scaled value used to address memory suggests an index. A number added to an unrelated destination provides much weaker evidence.

A separate CPU model uses the [same training code](src/mlp.rs) as the arithmetic ranker. It trains once on first use in a process with a fixed seed and 32,000 synthetic examples drawn from hand-labelled feature patterns. The model has 16 ReLU units and nine outputs. It can suggest `pointer`, `index`, `flags`, `tag`, `counter`, `shift`, `limit`, `callback` or no role. An unknown prediction or a softmax score below 0.85 keeps the neutral name. This threshold is heuristic. The scores are uncalibrated.

The emitter uses fixed templates for function names based on direct field effects and suggested roles. Function symbols retain guest addresses and field stems retain hexadecimal offsets. Read `RustFunction::symbol` for the emitted entry name and `RecoveredField::name` for the accessor stem. Existing input names and stack labels take precedence. Calls linked later through the same linker use the registered symbols.

These are suggestions about use. A counter could represent a length, an index or a reference count. No original source labels are available to distinguish them. Training needs no external data, model service or downloads. Naming cannot change the IR, calling convention or memory operations. Use `link_with_views` for the same layouts without naming, or `link_from` for raw memory operations.

### Returning registers and flags

The [multiple results example](examples/results.rs) emits an addition helper returning `(u32, bool)`. Its caller uses the carry flag to saturate the sum. The standalone program checks both functions against Rust's integer operations.

```sh
cargo run --offline --example results
```

Use `Exit::ReturnMany` to return at least two values. All return paths must agree on field count and types. In stack mode supply the restored pointer separately. The emitted function's `output` is the first field and `additional_outputs` lists the remaining field types in order.

Use `Exit::CallMany` with the full list of result types. The continuation inherits the enclosing slots followed by one slot per tuple field. Oxidise checks the list against the linked definition, invokes it once and binds only the fields the continuation uses. A failed call skips the continuation. A tuple call that remains unresolved after simplification is a compile error because the host interface only returns one word. Ordinary `Call` and `TailCall` select the primary word of a linked tuple result.

The adapter decides which machine values to preserve. When a callee can change a register that a caller reads later, return the final value on every path, using the incoming value on paths that preserve it. Keep the same field order across callers. The type checker cannot distinguish two registers of the same type. Check their values against the reference interpreter as well as the final result.

### Recovering stack slots

The [stack example](examples/stack.rs) loads a stack argument, saves it in a local slot, writes through another pointer and reads the slot back. That pointer can alias the slot.

```sh
cargo run --offline --example stack
```

For a downward-growing stack, pass a [`StackLayout`](src/ir/stack.rs) to `compile_with_stack`. Set `pointer` to the index of the entry stack pointer in the original inputs. Set `first_argument` and `argument_stride` in bytes according to the calling convention. Use `Exit::ReturnWithStack` for ordinary returns with the stack pointer immediately before the return instruction performs its own cleanup. The adapter supplies the actual pointer expression and models the return convention.

Oxidise tracks constant offsets through wrapping 32-bit addition and subtraction. A select preserves a known offset only when both values have the same offset. Every return must restore the entry pointer, including branches later removed by simplification. Unknown offsets at return produce an error with the branch path. Ordinary `compile()` takes `Exit::Return` and makes no stack assumptions.

With the first argument at +4 and a four-byte stride, `(sp - 8) + 12` becomes `sp.wrapping_add(4u32)` and the address is named `arg_1_addr`. The name `local_4_addr` denotes four bytes below the entry pointer. These names describe locations. They do not establish original source types, ownership or disjointness. Reads and writes still go through the memory adapter, including accesses used to save and restore registers.

### Simplifying lifted operations

After validation the [simplifier](src/ir/simplify.rs) reuses pure expressions within their scope, removes redundant casts and masks, and recovers comparisons from arithmetic. For example, a zero test on `x.wrapping_sub(y)` becomes `x == y`. For signed less-than, the subtraction's sign bit alone is insufficient when the subtraction overflows. Oxidise checks for the corresponding overflow calculation on those same operands before emitting a signed comparison.

The compiler checks the simplified IR again and derives the signature from the remaining operations. Use `used_inputs` from the current compilation when wiring up the caller. A provably unreachable arm can disappear. Two reads from the same address still run separately on any path that reaches both, even if the return value no longer depends on them.

## From observations to Rust

When only observations are available, record inputs, ordered reads and outputs. The trace engine searches for small programs that match the samples and can use integer constants from the lift. The separate arithmetic synthesizer has an optional neural ranker. Unsolved searches report `unsupported`.

For either route, compile the emitted source and compare it with independent reference executions. Check access order, write values and committed bytes when each access fails in turn. Type checking and finite replay cannot prove that the adapter or the generated program preserves every observable effect for all inputs.

## Two inputs and conditional reads

The [trace engine](src/trace.rs) takes successful examples of a single function. Each line contains two unsigned inputs, the return value, and up to two read triples in execution order. Each triple contains a byte address, width in bytes (1, 2 or 4) and the zero-extended word returned by the read. All numbers are decimal u32 values. Supply a separate input stream for each function.

This example reads a pointer at `x + 4`. A null pointer returns `y`. Otherwise the candidate reads a word at the pointer plus eight and adds it to `y`.

```sh
cargo run --offline --release -- trace <<'DATA'
100 7 7 104 4 0
200 9 9 204 4 0
300 7 12 304 4 1000 1008 2 5
400 6 10 404 4 2000 2008 2 4
600 205 214 604 4 200 208 2 9
500 11 20 504 4 3000 3008 2 9
DATA
```

By default the emitted function takes two words and a fallible read callback. It propagates the first read error. A path may skip one or both reads. Addresses and results can use a base plus a scaled index and a wrapping offset. The index can be a full word or a sign-extended 16-bit value. When several strides fit equally well, the layout search prefers a smaller bit width. This is a heuristic. The basic search allows one conditional or a small constant dispatch, signed and unsigned comparisons, sign extension, zero tests, arithmetic, shifts, bitwise operations, packed fields and low-byte or low-word replacement. Stores, loops, external calls and inferred type names remain outside this grammar.

`trace` tries a fixed order. `trace-guided` trains a second local network on synthetic pairs to rank eight binary operations for groups of at least ten examples. Both check every successful trace, including read address, width and order. The network cannot prune alternatives. Fixed order avoids the cost of inference when there are few candidates. In Rust, reuse `trace::Engine` across functions and call `solve(&traces, guided)`.

Both modes accept optional numeric constants, for example `trace --hint 37 --hint 0x80`. In Rust use `solve_with_hints(&traces, guided, &[37, 0x80])`. The engine tries the ordinary search first. On a miss it can use these numbers in equality, signed or unsigned bounds and bit-mask tests. A lift or another tool can supply the constants. Every proposed program must still match all the observations.

Examples can underdetermine branches and constants. Keep additional inputs for validation, cover both branch outcomes, and force a fault at each observed read. Never represent a failed or unavailable read as a successful zero.

### Compact Rust

Use `trace --compact` or `trace-guided --compact` to omit unused arguments. A pure function returns `u32`. A function that reads memory keeps its fallible callback even when the value read is discarded. The emitter names operands by their observed role, such as `base`, `index`, or `pointer`. These names do not establish original types, ownership or application meaning.

`Program::rust()` keeps the uniform replay signature. `Program::compact_rust()` returns the source, two booleans identifying which input slots the caller must supply in order and a flag indicating whether to append a read callback. Neither form changes the evaluation order of memory accesses.

## Refine a failed candidate

Keep three sets of traces for each function. Fit the initial program on examples, use challenges to correct mistakes and reserve fresh executions for validation. Both trace modes accept a challenge file in the same format as standard input.

```sh
cargo run --release --offline -- trace --refine challenges.txt --limit 16 < examples.txt
```

The [refinement loop](src/trace/refine.rs) adds the first failing challenge to the examples and retries. Every retry retains all counterexamples and checks the challenge set from the beginning. A mismatch can involve a return value, an extra or skipped read, its address, its width or the order of reads. The retry search also considers inclusive ranges, signed and unsigned boundaries, powers of two and small constant dispatch tables with up to four explicitly hinted keys and a majority default.

When the basic search has no initial candidate, refinement tries [structured reads](src/trace/structure.rs). It separates executions that end here from those that perform another read. A guard may depend only on available inputs and completed reads. Each additional read has its own guard and address, so two reads of one address can return different values. The maximum is two reads per path. Each group that ends together can have a final conditional on the result.

The expanded search recognizes bit counts, byte swaps, masked and aligned values, and scaled differences. It considers at most 32 supplied constants when pairing interval endpoints. Unsupported cases include a read with inconsistent widths at one stage, an unexplained address or a guard outside the search grammar. The search is heuristic and can miss a valid expression.

The default limit is 16 retries. Zero checks the initial fit only. Missing candidates, contradictory evidence and exhausted retries produce `unsupported`. Invalid or empty input produces an error. Diagnostics go to stderr. In Rust, `engine.refine(&examples, &challenges, guided, &hints, limit)` returns an outcome and the zero-based challenge indices added during the search.

Challenges influence synthesis. Evaluate the compiled result on separate fixtures and inject faults there. A successful fit says nothing about unobserved inputs or effects.

## Single-input synthesis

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

## Single-input CLI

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
