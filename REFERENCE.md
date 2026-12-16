# 0xidise reference

## From a lift

The crate is called `oxidise`. Map the calling convention, registers and memory model in your adapter.

```rust
use oxidise::ir::{Block, Exit, Function, Op, Type::U32, Value::Slot};

let f = Function {
    inputs: vec![("address".into(), U32)],
    body: Block {
        ops: vec![Op::Load { address: Slot(0), ty: U32 }],
        exit: Exit::Return(Slot(1)),
    },
};
let rust = f.compile()?;
```

Inputs get the first slots. Each operation adds one, except stores. Branches inherit the parent slots. `used_inputs` gives the original indices in emitted argument order.

| You have | Use | Example |
|---|---|---|
| One function | `compile` or `compile_with_stack` | [Stack slots](examples/stack.rs) |
| Entry addresses | `Linker::link_from` | [Call graph](examples/graph.rs) |
| All definitions | `define_all` | [Direct links](examples/link.rs) |
| Shared pointers | `link_with_views` | [Typed accessors](examples/views.rs) |
| A graph to name | `link_named` | [Counter and pointer](examples/names.rs) |
| Live registers or flags | `CallMany` and `ReturnMany` | [Carry flag](examples/results.rs) |

Return `Ok(None)` for a missing dependency. Scalar calls can use `Host::dispatch`. Missing roots and unresolved tuple calls fail the link. Inspect `graph.boundaries` and `calls_host`. Emit the views and functions together.

```rust
println!("{}", graph.source());
```

Readers take a callback. Writers share [Memory](src/ir/memory.rs). [Host](src/ir/host.rs) adds external calls. A failed operation stops execution. Earlier writes stick.

## Splitting the output

[`graph.islands()`](src/ir/islands.rs) groups functions by direct calls and shared views. Each group is a candidate for a separate crate.

```rust
for island in graph.islands() {
    let ids = island.functions.keys().collect::<Vec<_>>();
    println!("{ids:x?} imports={:x?} host={:?}", island.imports, island.boundaries);
}
```

Keep the group's views and functions in one module. Import earlier definitions from `imports` and supply the same memory and host traits across crates. Two groups can still touch the same guest memory. [Tests](tests/graph.rs).

## Control flow

```text
same condition on this path → reuse the known outcome
one arm finishes            → early return
3+ tests on the same slot   → match, if nothing observable intervenes
direct self tail call       → loop, if the adapter opts in
```

Use `Linker::default().with_tail_loops()` only when re-entry needs no host effects. It handles word inputs without a stack layout. Arguments update together. [Executable cases](tests/flow.rs).

## Names and modules

Feed the adapter's string references and call edges into one index for the whole image. Include rejected functions. They can still carry useful names.

```rust
use oxidise::ir::{Linker, StringIndex, Symbols};

let mut index = StringIndex::default();
let mut symbols = Symbols::default();
index.function_order(entries.iter().copied());
for (caller, callee) in calls { index.call(caller, callee); }
for (entry, address, text) in references {
    index.reference(entry, text);
    symbols.strings.insert(address, text.to_owned());
}
for (id, hint) in index.suggest_modules() {
    symbols.modules.insert(id, hint.module);
}
let calibration = index.calibrate();
for (id, ranked) in index.neighbour_scores() {
    if let Some(hint) = calibration.preferred(&ranked) {
        symbols.modules.insert(id, hint.module.clone());
    }
}
let graph = Linker::default().with_symbols(symbols).link_named(roots, resolve)?;
println!("{}", graph.source());
```

[Module scores](src/ir/topics.rs) rank terms shared by distinct strings. Functions without strings get a second pass over callers, callees, two-hop links and optionally the four functions on either side. Each source votes once. Predictions never feed back into the graph. `supported` needs two independent anchors and a lead of 0.20.

`calibrate()` hides each function's strings in one of five folds, then groups the top predictions by score decile. `rate(&ranked)` gives the number of trials and exact token matches. `preferred` needs at least ten trials and a smoothed hit rate of 75%. That's an estimate of recovering a word in a hidden string. The original source name is still unknown.

[Known names](src/ir/symbols.rs) take priority. Supply `symbols.functions` by address, `globals` by address and width, or a `Record` at a function and input index. A layout must agree with the accessed offsets and widths. [Executable examples](tests/symbols.rs).

## Operations

`Function::suggest_concept()` ranks range checks, min/max, clamps and counters. The [interval pass](src/ir/interval.rs) checks integer results independently. [Counter updates](src/ir/counter.rs) require matching loads and stores in the right order.

`Unary::F32Sqrt` and `Binary::F32Add`, `F32Sub`, `F32Mul`, `F32Div` use `u32` bits at the boundary. The adapter must allow Rust's scalar rounding and NaN behaviour. Floating-point status flags, extended precision and approximate reciprocal roots are outside that contract. [Tests](tests/math.rs).

## Rebuilding the models

The trainers use synthetic examples. [Role benchmark](tests/role_benchmark.rs) · [Concept tests](tests/concepts.rs) · [Topic trainer](examples/train_topics.rs)

```sh
for pair in names:roles-v2 concepts:concepts topics:topics; do
    cargo run --release --offline --example "train_${pair%:*}" > "${TMPDIR:?}/weights.bin"
    cmp "models/${pair#*:}.bin" "$TMPDIR/weights.bin" || exit 1
done
```

## From traces

With no lift, the [trace engine](src/trace.rs) searches for a small expression that fits your observations. Each row gives `x y result`, then up to two reads as `address width value`.

```sh
cargo run --release --offline -- trace <<'DATA'
100 7 7 104 4 0
200 9 9 204 4 0
300 7 12 304 4 1000 1008 2 5
400 6 10 404 4 2000 2008 2 4
600 205 214 604 4 200 208 2 9
500 11 20 504 4 3000 3008 2 9
DATA
```

`trace-guided` ranks candidates locally. `--compact` drops unused arguments. `--refine challenges.txt` retries counterexamples. Keep fresh inputs for [verification](src/verify.rs). The [single-input search](src/hybrid.rs) has its own `hybrid` and `enumerate` modes.
