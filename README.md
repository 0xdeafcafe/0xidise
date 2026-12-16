# 0xidise

Leave your IR exposed to 0xidise and it starts to Rust.

0xidise takes the intermediate representation (IR) from a lifter and turns it into readable Rust. I built it for the Halo 2 recompiler, but the only bit specific to your lifter is the adapter.

## From this

Here's part of `0x0032f6e0` in Halo 2, with the lifted operations written as pseudocode.

```text
v0 = load32(ecx + 0x28)
v1 = add32(v0, 1)
store32(stack - 0x10, ecx)
store32(ecx + 0x28, v1)
```

## To this

```rust
let counter = ecx_view.counter_28(memory)?;
let value = counter.wrapping_add(1u32);
memory.write(local_16_addr, 4, ecx)?;
ecx_view.set_counter_28(memory, value)?;
```

The stack write is still there for a reason. If it fails, the counter shouldn't change.

## How it works

```mermaid
flowchart LR
    A[Your lifter] --> B[Typed IR]
    B --> C[Link calls]
    C --> D[Recover fields and control flow]
    D --> E[Emit Rust]
    N[Bundled model] -. suggests names .-> E
```

Your adapter maps the lifter's output to [typed operations](src/ir.rs). Give 0xidise an entry point and a way to look up functions by address.

```rust
let graph = Linker::default().link_named([entry], |address| {
    Ok(lift(address).map(|function| (function, None)))
})?;
```

The [linker](src/ir/link.rs) follows direct calls and drops unused arguments. It can follow the same pointer across functions, even when it changes registers. That's how `ecx + 0x28` becomes a [field](src/ir/views.rs).

The [compiler](src/ir/emit.rs) turns chains of comparisons into `match` arms where it can.

The [neural net](src/ir/naming.rs) ships with 0xidise. It suggests names based on how a value is used, even across function calls. In this case, we read a field, increment it and write it back to the same address. That's where `counter` comes from.

## Checking the output

I ran the compiled Rust and the lifted interpreter against the same inputs across 142 Halo 2 entry points. They agreed on 599,808 results and 9,523,047 injected memory faults. That check only covers the paths we ran.

## Try it

The [example](examples/names.rs) prints a standalone Rust program. Run it twice to see what the model contributes.

```sh
cargo run --example names -- --plain
cargo run --example names
```

[Adapter and CLI reference](REFERENCE.md) · [Control flow examples](tests/flow.rs)
