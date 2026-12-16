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
    A[Typed IR] --> B[Validate and simplify]
    B --> C[Link functions]
    C --> D[Recover fields]
    D --> E[Emit Rust]
    N[Bundled model] -. suggests names .-> E
```

Your adapter maps the lifter's output to [typed operations](src/ir.rs). Give 0xidise an entry point and a way to look up functions by address.

```rust
let graph = Linker::default().link_named([entry], |address| {
    Ok(lift(address).map(|function| (function, None)))
})?;
```

| Stage | What happens |
|---|---|
| 1. [Validate](src/ir/validate.rs) | Check operand widths and which values each branch can see. Both inputs to `add32` must be `u32`. |
| 2. [Simplify](src/ir/simplify.rs) | Turn known flag patterns back into comparisons. With a [stack layout](src/ir/stack.rs), `stack - 0x10` becomes `local_16_addr`. |
| 3. [Link](src/ir/link.rs) | Follow direct calls and drop arguments the callee never uses. Your [Host](src/ir/host.rs) handles unresolved scalar calls. |
| 4. [Recover fields](src/ir/views.rs) | Follow a pointer across calls. The read and write at `+0x28` become a getter and setter on the same view. |
| 5. [Name values](src/ir/naming.rs) | We read a field, increment it and write it back. That's enough for the bundled neural net to suggest `counter`. |
| 6. [Emit Rust](src/ir/emit.rs) | Use early returns to flatten branches and `match` for chains of comparisons. [Self tail calls](src/ir/flow.rs) can become loops if you opt in. |
| 7. [Find islands](src/ir/islands.rs) | Call `graph.islands()` to group functions by direct calls and shared views. Each group is a candidate for a separate crate. |
| 8. [Replay](src/verify.rs) | Run both versions with the same inputs. Compare results, accesses and final state, then fail each access in turn. |

## Checking the output

The 142 Halo 2 functions in my sample split into 24 islands. Each one compiled as a separate crate.

I also ran the generated Rust and the lifted interpreter against the same inputs. They agreed on 599,808 results and 9,523,047 injected memory faults. That check only covers the paths we ran.

## Try it

The [example](examples/names.rs) prints a standalone Rust program. Run it twice to see what the model contributes.

```sh
cargo run --example names -- --plain
cargo run --example names
```

[Adapter and CLI reference](REFERENCE.md) · [Control flow examples](tests/flow.rs)
