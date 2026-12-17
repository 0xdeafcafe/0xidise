# 0xidise

Leave your IR exposed to 0xidise and it starts to Rust.

Give it a binary or [bring your own IR](REFERENCE.md#from-a-lift). 0xidise turns the bits it can make sense of into Rust and tells you where it got stuck.

Wish I'd thought of this before rewriting Halo 2 the hard way.

## Give it a go

You'll need Rust and [Git LFS](https://git-lfs.com/). The four model files get compiled into the binary. [How to train them](TRAINING.md).

```sh
git lfs pull
cargo run --release -- binary app.exe
cargo check --manifest-path app-rust/Cargo.toml --workspace --offline
```

Open `app-rust/README.md`. Pick a crate, then follow a function straight to its Rust or any of the functions it calls.

```text
app-rust/
├── Cargo.toml
├── src/lib.rs         re-exports the recovered functions
├── crates/
│   ├── runtime/       guest memory and optional hooks
│   ├── shared/        helpers used across crates
│   └── …              recovered modules and groups
├── index.tsv          address → crate, file, line and calls
├── entries.tsv        what got through and what didn't
└── blockers.tsv       which callees held up the most callers
```

Use `--out DIR` to pick a new directory. [Bring your own host](REFERENCE.md#external-calls) to run code that needs memory or external APIs.

| Input | Support |
|---|---|
| Windows, x86 (PE32) | Reads `.exe` and `.dll` files, including exported functions |
| Windows, x86-64 (PE32+) | No Win64 lifter yet |
| Linux, x86 (ELF32) | Reads executables and shared objects |
| Original Xbox (XBE) | Reads the extracted executable |

## From this

Two Halo 2 functions, in pseudocode.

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
    H[Optional external signatures] --> B
    B --> C[Typed IR]
    L[Your lifter] --> C
    C --> D[Validate, simplify and link]
    D --> E[Recover fields and operations]
    A --> F[Strings, tables and references]
    L -. optional .-> F
    F --> N[Bundled neural nets]
    E --> N
    E --> R[Rust modules]
    R --> P[Cargo workspace]
    P --> I[Linked crates and source index]
    R -. external calls .-> T[Your host or generated hooks]
    N -. suggest names .-> R
```

| Stage | What happens |
|---|---|
| 1. [Validate](src/ir/validate.rs) | Check operand widths and which values each branch can see. |
| 2. [Simplify](src/ir/simplify.rs) | Turn flag calculations back into comparisons and [stack offsets](src/ir/stack.rs) into locals. |
| 3. [Link](src/ir/link.rs) | Turn [direct calls](src/binary/calls.rs) into Rust calls. Drop unused arguments and return extra registers only when a caller uses them. |
| 4. [Recover fields](src/ir/views.rs) | Follow pointers across calls. If a field consistently points at another record, give it a typed accessor. |
| 5. [Recover operations](src/ir/interval.rs) | Check what the branches return across the integer domain. Equivalent tests can become `contains`, `min`, `max` or `clamp`. |
| 6. [Name things](src/ir/symbols.rs) | Match [tables](src/ir/layouts.rs) to the fields each callback touches. Neural nets suggest [roles](src/ir/naming.rs), [operations](src/ir/concepts.rs) and [module names](src/ir/topics.rs) from usage, strings, calls and neighbouring callbacks. |
| 7. [Emit Rust](src/ir/emit.rs) | Recover loops, early returns, short-circuit conditions and `match`. |
| 8. [Write the workspace](src/ir/project.rs) | Keep shared layouts together, pull out common helpers and link crates with Cargo path dependencies. |
| Optional [replay](src/verify.rs) | Run both versions with the same inputs. Compare results and memory accesses, then fail each access in turn. |

[Target profiles](REFERENCE.md#target-profiles) set the ABI, floating-point assumptions and analysis limits. Start with [x86.toml](examples/x86.toml) and pass it with `--profile`.

## What if I don't have the DLL?

Give 0xidise [the signature](examples/hooks/externals.toml) with `--externals api.toml`. Add `--hooks` if you want to swap handlers while the program's running.

```rust
// Missing calls return an error by default.
let mut hooks = Hooks::new(memory);

// Log the arguments and return -1 until we have an implementation.
hooks.on_query.fallback = Some(-1);

// Later, in the same process
hooks.on_query.bind(|_, (token, delta)| Ok((token as i32).wrapping_add(delta)));
```

The [demo](examples/hooks/run.sh) lets you try both without a rebuild. A fallback only supplies a return value. If the caller expects a buffer to be filled in, you need a handler.

## How much gets through?

I run the same build against the original Xbox executables.

| Original XBE | Candidates | Standalone | Needs guest host | Acyclic replay | Loop replay | Multiple iterations |
|---|---:|---:|---:|---:|---:|---:|
| Halo 1 | 7,920 | 1,244 | 1,430 | 752 | 381 / 408 | 132 |
| Halo 2 | 15,354 | 3,830 | 2,750 | 2,854 | 808 / 892 | 305 |
| Burnout 3 | 21,268 | 15,364 | 1,202 | 14,917 | 378 / 415 | 151 |

Standalone is the default. You still supply memory. Set `bridge_calls = true` under `[analysis]` to also export callers with missing guest functions. You implement those calls through [WordHost](REFERENCE.md#guest-calls). Replay covers the standalone column.

Burnout 3 has 8,352 functions that copy a single word between fixed addresses and return the incoming EAX. Each address counts once, even when the code is nearly identical.

Replay compares EAX and memory accesses against a separate lift and interpreter, then fails each access in turn. A function counts once if at least one input completes and every compared input matches. The last column counts functions we saw go round more than once. [What we check](REFERENCE.md#from-a-binary).

| Other checks | Result |
|---|---|
| [x87](src/binary/lift/x87.rs) | 26 of 29 selected functions matched, six also in the loop column |
| Halo 2 transform at `0x00142a60` | [Packed SSE](src/binary/lift/packed.rs) gets this one and 41 callers through. All 13 output words matched a handwritten transform composition across 4,096 finite inputs with separate buffers. |
| Halo 2 CRC table | All 256 entries and five output registers matched, plus 780 injected memory faults across three buffer layouts |
| Handwritten Halo 2 code | Four node mask routines matched on EAX and the final eight words across 4,096 calls |
| Handwritten Halo 1 code | Still blocked on extended precision and an unsupported callee |
| zlib, Linux ELF32 | 3 of 12 functions emitted. Both CRC routines matched across 2,048 calls |
| zlib, Win32 DLL | 26 of 148 candidates emitted. Both CRC routines matched across 2,048 calls |
| Small Win32 DLL | Both exports translated. The generated Rust matched across 2,048 calls |

All three workspaces build in both modes. In Halo 2, 466 callers hit the same first blocker. Fixing it could just reveal the next one. `bridge_targets.tsv` finds 1,348 Halo 2 callers with a single missing host target.

A function can match every input we try and still have a terrible name.

[Binary and IR reference](REFERENCE.md) · [Synthetic binary tests](tests/binary.rs) · [Try it without a binary](examples/names.rs)
