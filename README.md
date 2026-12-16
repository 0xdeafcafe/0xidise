# 0xidise

Leave your IR exposed to 0xidise and it starts to Rust.

0xidise takes the intermediate representation (IR) from a lifter and turns it into Rust. I built it for the Halo 2 recompiler. The lifter and anything it knows about the game live in the adapter.

## From this

Two functions in Halo 2. Here's the lift in pseudocode.

```text
sub_0009ebe0: eax = 0x451e7c; ret
sub_0009edc0: eax = 0x451e44; ret
```

## To this

```rust
pub mod unit {
    pub fn enter_vehicle_label_addr() -> u32 {
        0x451e7c_u32
    }
    pub fn exit_vehicle_label_addr() -> u32 {
        0x451e44_u32
    }
    // ...
}
```

No symbol map for this one. The addresses point at `unit-enter-vehicle` and `unit-exit-vehicle`. A neural net picks up `unit` across the strings. The return value tells us these functions give you the address of a label. Neither of them puts anyone in a vehicle.

What about a function with no strings? A second net looks at calls and the functions either side of it. I hide strings from functions that do have them to [measure how often it gets the word back](REFERENCE.md#names-and-modules). If there's enough evidence for the module alone, you get a name like `unit::sub_0009f9f0`.

## What if you already know something?

Without any hints, `0x00016ac0` comes out as `in_range_00016ac0`. Tell the adapter that `0x00485898` is `render::view_kind` and you get this.

```rust
pub mod render {
    pub fn is_view_kind_in_range<E>(
        mut read: impl FnMut(u32, u8) -> Result<u32, E>,
    ) -> Result<u32, E> {
        let view_kind = read(0x485898_u32, 4)?;
        Ok(u32::from((5..=7).contains(&(view_kind as i32))))
    }
}
```

0xidise works out the range and names the function. The `u32` is what the caller gets back in EAX.

Sometimes the order matters. At `0x0032f6e0` there's a stack write halfway through incrementing a counter.

```rust
let next_count = ecx_view.next_count(memory)?;
memory.write(local_16_addr, 4, ecx)?;
ecx_view.set_counter(memory, next_count)?;
```

If that write fails, the counter stays put. Where nothing gets in the way, the same operation comes out as `edx_view.increment_counter(memory)?;`.

## How it works

```mermaid
flowchart LR
    A[Lifted IR] --> B[Validate and simplify]
    B --> C[Link calls and fields]
    C --> D[Recover operations]
    D --> E[Rust modules]
    F[String references] --> N[Bundled models]
    C --> N
    N -. suggest names .-> E
    S[Known symbols] --> E
```

| Stage | What happens |
|---|---|
| 1. [Validate](src/ir/validate.rs) | Check operand widths and which values each branch can see. |
| 2. [Simplify](src/ir/simplify.rs) | Turn flag calculations back into comparisons and [stack offsets](src/ir/stack.rs) into locals. |
| 3. [Link](src/ir/link.rs) | Follow direct calls, drop unused arguments and leave unresolved scalar calls with the [host](src/ir/host.rs). |
| 4. [Recover fields](src/ir/views.rs) | Follow a pointer across calls. Reads and writes at the same offset share an accessor pair. |
| 5. [Recover operations](src/ir/interval.rs) | Check what the branches return across the integer domain. Equivalent tests can become `contains`, `min`, `max` or `clamp`. |
| 6. [Name things](src/ir/symbols.rs) | Use known symbols and layouts. Neural nets suggest [roles](src/ir/naming.rs), [operations](src/ir/concepts.rs) and [module names](src/ir/topics.rs) from usage, strings and calls. |
| 7. [Emit Rust](src/ir/emit.rs) | Flatten branches into early returns or `match`. Split the graph into [islands](src/ir/islands.rs) for separate crates. |
| 8. [Replay](src/verify.rs) | Run both versions with the same inputs. Compare results and memory accesses, then fail each access in turn. |

## How much of Halo 2?

I ran the whole static inventory through the adapter. Small functions are much easier to translate, so the instruction count matters here.

| | Functions | Lifted instructions |
|---|---:|---:|
| Screened | 18,647 | 1,222,253 |
| Compiled and replayed | 2,447 (13.12%) | 33,670 (2.75%) |

The Rust and the interpreter agreed on 156,608 inputs and 1,024,487 injected faults. That covered 5,123 of 6,868 branch edges in those functions. The largest blocker was an unresolved dependency in 5,564 functions.

With the symbol map off, 81 emitted functions landed in named modules. 50 returned label addresses. The other 31 got a module from their neighbours. Replay can't check those names.

## Try it

The [example](examples/names.rs) prints a standalone Rust program.

```sh
cargo run --example names -- --plain
cargo run --example names
```

[Adapter and CLI reference](REFERENCE.md) · [Naming and modules](tests/symbols.rs) · [Control flow](tests/flow.rs) · [Scalar maths](tests/math.rs)
