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

At `0x002da010` in Halo 2, the function clears eight fields. A table at `0x411f28` gives us names for all eight offsets.

```rust
let arg_1_view = View002da010Base8(arg_1);
arg_1_view.set_name(memory, 0u32)?;
arg_1_view.set_cinfo_functions(memory, 0u32)?;
arg_1_view.set_parent(memory, 0u32)?;
arg_1_view.set_size_cinfo(memory, 0u32)?;
arg_1_view.set_declared_enums(memory, 0u32)?;
arg_1_view.set_num_declared_enums(memory, 0u32)?;
arg_1_view.set_declared_members(memory, 0u32)?;
arg_1_view.set_num_declared_members(memory, 0u32)?;
Ok(arg_1)
```

The field names are inferred. We still don't have a good name for the type, hence `View002da010Base8`.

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
| 7. [Emit Rust](src/ir/emit.rs) | Turn back edges into `while` or `loop` and branches into early returns or `match`. Split the graph into [islands](src/ir/islands.rs) for separate crates. |
| Optional [replay](src/verify.rs) | Run both versions with the same inputs. Compare results and memory accesses, then fail each access in turn. |

[Target profiles](REFERENCE.md#target-profiles) set the ABI, floating-point assumptions and analysis limits. Start with [x86.toml](examples/x86.toml) and pass it with `--profile`.

## How much gets through?

Same build, two Xbox executables. Both are shooters from the same series. That's a pretty narrow sample.

| Original XBE | Candidates | Rust emitted | Acyclic replay | Loop replay | Multiple iterations |
|---|---:|---:|---:|---:|---:|
| Halo 1 | 7,920 | 1,024 | 617 | 210 / 256 | 93 |
| Halo 2 | 15,354 | 3,176 | 1,823 | 511 / 627 | 192 |

Replay compares the compiled Rust with a separate lift and interpreter. The acyclic fixtures cover 64 inputs per function. Loops get a bounded run. A match needs at least one usable input. The last column counts functions where we actually saw more than one iteration.

The [x86 contract](REFERENCE.md#from-a-binary) covers EAX, data accesses and injected faults. [x87](src/binary/lift/x87.rs) skips arithmetic that needs an extended-precision intermediate. A separate x87 check matched 26 of 29 selected functions, including six in the loop column.

I also check handwritten rewrites separately. Four Halo 2 node mask routines agreed on EAX and the final eight words across 4,096 calls. Of the three Halo 1 physics routines I picked, two still need extended precision and one calls an unsupported function. None of this tells us whether the names are any good.

I also built zlib's checksum routines as a 32-bit Linux ELF. 0xidise emitted 3 of 12 functions. `crc32` and `crc32_z` matched an independent CRC implementation across 2,048 calls. The other nine still hit unsupported multiplication or loops.

[Binary and IR reference](REFERENCE.md) · [Synthetic binary tests](tests/binary.rs) · [Try it without a binary](examples/names.rs)
