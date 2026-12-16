# 0xidise

Leave your IR exposed to 0xidise and it starts to Rust.

Give it a 32-bit x86 binary or [bring your own IR](REFERENCE.md#from-a-lift). Both go through the same Rust generator. I built it for the Halo 2 recompiler.

```sh
cargo run --release -- binary app.exe --report entries.tsv > app.rs
```

It reads PE32, ELF32 and XBE. The report lists each candidate, what it became or why it got skipped.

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

## What if there's no string in the function?

At `0x000dc450`, the code looks up a pointer, writes six words and returns the pointer. Elsewhere in the binary there's a table with a row for `biped`. One of its callbacks points back to our function.

Here's the end of `biped::set_fields_to_max`.

```rust
let biped_addr_view = BipedView(biped_addr);
biped_addr_view.set_field_354(memory, u32::MAX)?;
biped_addr_view.set_field_358(memory, u32::MAX)?;
biped_addr_view.set_field_35c(memory, u32::MAX)?;
biped_addr_view.set_field_360(memory, u32::MAX)?;
biped_addr_view.set_field_364(memory, u32::MAX)?;
biped_addr_view.set_field_350(memory, u32::MAX)?;
Ok(biped_addr)
```

`BipedView` is a guess. We know the offsets and the order of the writes. We don't know what those six fields mean. Where a table also gives us member names and matching offsets, we can use those too.

## How it works

```mermaid
flowchart TD
    A[Binary] --> B[Discover and lift x86]
    B --> C[Typed IR]
    L[Your lifter] --> C
    C --> D[Validate, simplify and link]
    D --> E[Recover fields and operations]
    A --> F[Strings, tables and references]
    L -. optional .-> F
    F --> N[Bundled neural nets]
    E --> N
    E --> R[Rust modules]
    N -. suggest names .-> R
```

| Stage | What happens |
|---|---|
| 1. [Validate](src/ir/validate.rs) | Check operand widths and which values each branch can see. |
| 2. [Simplify](src/ir/simplify.rs) | Turn flag calculations back into comparisons and [stack offsets](src/ir/stack.rs) into locals. |
| 3. [Link](src/ir/link.rs) | Turn [direct calls](src/binary/calls.rs) into Rust calls. Drop unused arguments and return extra registers only when a caller uses them. |
| 4. [Recover fields](src/ir/views.rs) | Follow a pointer across calls. Reads and writes at the same offset share an accessor pair. |
| 5. [Recover operations](src/ir/interval.rs) | Check what the branches return across the integer domain. Equivalent tests can become `contains`, `min`, `max` or `clamp`. |
| 6. [Name things](src/ir/symbols.rs) | Match [tables](src/ir/layouts.rs) to the fields each callback touches. Neural nets suggest [roles](src/ir/naming.rs), [operations](src/ir/concepts.rs) and [module names](src/ir/topics.rs) from usage, strings and calls. |
| 7. [Emit Rust](src/ir/emit.rs) | Flatten branches into early returns or `match`. Split the graph into [islands](src/ir/islands.rs) for separate crates. |
| Optional [replay](src/verify.rs) | Run both versions with the same inputs. Compare results and memory accesses, then fail each access in turn. |

## How much of Halo 2?

I ran `binary` on the whole XBE. It found 15,354 candidates and emitted **1,935**. Of those, 1,727 are leaves and 208 call other generated functions, up to three levels deep.

| | Emitted | Replayed |
|---|---:|---:|
| Leaves | 1,727 | 1,611 |
| Callers | 208 | 164 |

The compiled Rust and a separate interpreter agreed on 113,600 inputs and 723,141 injected memory faults. Inputs reached a direct call in 150 of the 164 callers. All 10,792 calls matched the expected target and position in the memory trace. Replay can't check the names.

The biggest gap is still dependencies. 5,850 candidates call something the [x86 lifter](REFERENCE.md#from-a-binary) can't translate yet.

[Binary and IR reference](REFERENCE.md) · [Synthetic binary tests](tests/binary.rs) · [Try it without a binary](examples/names.rs)
