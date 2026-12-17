# 0xidise

<p>
  <img align="right" width="24%" src="assets/lifted-ir.png" alt="Oxidising agent, C air and lifted IR">
  <img width="58%" src="assets/warning.svg" alt="Warning. Binaries may oxidise into suspiciously well-structured Rust.">
</p>

Give it a binary or [your own IR](REFERENCE.md#from-a-lift). You get a Rust workspace and a report on what got skipped.

Wish I'd thought of this before rewriting Halo 2 the hard way.

## Give it a go

You'll need Rust and [Git LFS](https://git-lfs.com/). The four model files get compiled into the binary. [How to train them](TRAINING.md).

```sh
git lfs pull
cargo run --release -- binary app.exe
cargo check --manifest-path app-rust/Cargo.toml --workspace --offline
```

Use `--out DIR` to pick a new directory. [Bring your own host](REFERENCE.md#external-calls) to run code that needs memory or external APIs.

| Input | Support |
|---|---|
| Windows, x86 (PE32) | Reads `.exe` and `.dll` files, including exported functions |
| Windows, x86-64 (PE32+) | No Win64 lifter yet |
| Linux, x86 (ELF32) | Reads executables and shared objects |
| Original Xbox (XBE) | Reads the extracted executable |

## What comes out?

Take Halo 2. At `0x00142a60` there's a pile of packed SSE multiplies, adds and shuffles. Here's a bit of what the previous version emitted.

```rust
let value_12 = Float32::add(Float32::mul(word_19, word_9), Float32::mul(word_18, word_12));
let value_13 = Float32::add(Float32::mul(word_19, word_10), Float32::mul(word_18, word_13));
let value_14 = Float32::add(Float32::mul(word_19, word_11), Float32::mul(word_18, word_14));
```

It's composing two 3D transforms. Follow the inputs all the way to each of the 13 output words and you can pick out the axes, scale and translation. Here's the same bit of maths in the generated `compose_transform_00142a60`.

```rust
let apply_basis = |[v_x, v_y, v_z]: [u32; 3]| -> [u32; 3] {
    std::array::from_fn(|i| {
        let x = Float32::mul(v_x, basis_x[i]);
        let y = Float32::mul(v_y, basis_y[i]);
        let z = Float32::mul(v_z, basis_z[i]);
        Float32::add(x, Float32::add(y, z))
    })
};
let axis_z = apply_basis([right_z_x, right_z_y, right_z_z]);
write_vec3(memory, output.wrapping_add(28), axis_z)?;
```

Why the `u32`s? They're the bits of each float. [Float32](src/ir/float32.rs) keeps the NaN payloads. Even the order of the adds matters.

The [recogniser](src/ir/transforms.rs) found one such routine across the three games below. Nine functions call it directly at 41 sites. Another 46 reach it through those callers.

## Where does it go?

The Halo 2 export has 4,611 functions in 36 implementation crates, with 902 calls across crate boundaries. Here's a slice of it.

```text
halo2-rust/
├── Cargo.toml
├── src/lib.rs                         re-exports the recovered functions
├── crates/
│   ├── runtime/                       memory and host interfaces
│   ├── shared/src/
│   │   └── part_0010f630.rs           compose_transform_00142a60
│   ├── group_000ba160/                one of three crates that call it
│   └── group_00016a90/src/modules/
│       ├── player/
│       ├── unit.rs
│       └── weapon.rs
├── index.tsv                          address → crate, file, line and calls
├── entries.tsv                        what got through and what didn't
├── candidates.tsv                     why each address looks like a function
└── blockers.tsv                       which callees held up the most callers
```

`group_000ba160` depends on the shared crate through Cargo.

```toml
ox_shared = { path = "../shared" }
```

Here's the import in its `src/lib.rs` and a call in `src/part_000ba160.rs`.

```rust
use ::ox_shared::compose_transform_00142a60;

// ...
let result_8 = self::compose_transform_00142a60(value_8, result_5, local_20_addr, memory)?;
```

Open the generated README to jump to the most used shared functions. Each crate links to its definitions and calls. The shared crate links back to the callers.

## Why bother joining branches?

Copy the rest of a function into both sides of an `if`. Do that a few times and you get thousands of lines of perfectly valid Rust.

[0xidise follows nested branches](src/binary/lift/join.rs) to find where they meet. Each arm does its own reads and hands back the values the rest of the function needs. If two ways out of a loop have the same cleanup, Rust can `break` and do it once.

In Halo 2, `0x00121280` takes 2,048 lines with [nested joins and shared loop exits](REFERENCE.md#control-flow) disabled. With both on it takes 128. Across the 21,787 standalone functions both settings recovered, that's 13% fewer lines.

## Where do the names come from?

These two functions in `unit.rs` just load an address into EAX and return.

```rust
pub fn enter_vehicle_label_addr() -> u32 {
    0x451e7c_u32
}

pub fn exit_vehicle_label_addr() -> u32 {
    0x451e44_u32
}
```

The addresses point at `unit-enter-vehicle` and `unit-exit-vehicle`. A neural net picks up `unit` across the strings. The return value tells us these functions give you the address of a label. Neither of them puts anyone in a vehicle.

Plenty of functions still get names like `sub_000ba160`. There's enough evidence to link the call, but very little to tell us what to call it.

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
| 2. [Simplify](src/ir/simplify.rs) | Turn flag calculations back into comparisons, combine constant offsets and recover [stack locals](src/ir/stack.rs). |
| 3. [Link](src/ir/link.rs) | Turn [direct calls](src/binary/calls.rs) into Rust calls. Drop unused arguments and return extra registers only when a caller uses them. |
| 4. [Recover fields](src/ir/views.rs) | Follow pointers across calls. If a field consistently points at another record, give it a typed accessor. |
| 5. [Recover operations](src/ir/interval.rs) | Check what the branches return across the integer domain. Recover `contains`, `min`, `max` and `clamp`. Trace floating-point products back to [matrices and transforms](src/ir/transforms.rs). |
| 6. [Name things](src/ir/symbols.rs) | Match [tables](src/ir/layouts.rs) to the fields each callback touches. Neural nets suggest [roles](src/ir/naming.rs), [operations](src/ir/concepts.rs) and [module names](src/ir/topics.rs) from usage, strings, calls and neighbouring callbacks. |
| 7. [Emit Rust](src/ir/emit.rs) | Emit [shared branch tails](REFERENCE.md#control-flow) once. Recover [loops](src/binary/lift/loops.rs), early returns, short-circuit conditions and `match` arms from [jump tables](REFERENCE.md#jump-tables). |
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

I run the same build against all three original Xbox executables. Each address counts once. Burnout 3 alone has 8,352 functions that copy one word between fixed addresses and return the incoming EAX.

| Original XBE | Candidates | Standalone | Needs guest host | Skipped | Replayed | Complete calls | Injected faults |
|---|---:|---:|---:|---:|---:|---:|---:|
| Halo 1 | 7,920 | 1,497 | 2,193 | 4,230 | 1,492 | 61,359 | 952,209 |
| Halo 2 | 15,354 | 4,611 | 4,942 | 5,801 | 4,588 | 190,131 | 3,101,742 |
| Burnout 3 | 21,268 | 15,853 | 2,498 | 2,917 | 15,836 | 739,148 | 3,184,458 |
| **Total** | **44,542** | **21,961** | **9,633** | **12,948** | **21,916** | **990,638** | **7,238,409** |

Standalone is the default. You supply memory. Set `bridge_calls = true` under `[analysis]` to get the extra functions in **Needs guest host**. You implement the missing calls through [WordHost](REFERENCE.md#guest-calls). **Skipped** is what's left with that enabled.

192 standalone functions [check the stack at runtime](REFERENCE.md#image-and-calling-constraints). If a call leaves the stack in the wrong place, you get a `FrameError`. Set `runtime_stack_checks = false` under `[analysis]` to require static proof.

I start with 48 inputs per standalone function and check the Rust against a separate x86 lifter and interpreter. For each completed call I check EAX, the memory trace and the bytes written. Then I fail each access in turn and check where the Rust stops.

21,916 entries matched on every call I could compare. The other 45 had no complete return within the [standard replay limits](REFERENCE.md#replay-limits). Twelve finished on longer runs and four more with specific inputs. That leaves 29 unchecked.

Did we pick the right start address? Of the standalone entries [found only through data pointers](REFERENCE.md#candidates), 118 start inside another decoded instruction. **116 still passed replay.** Matching the bytes from an address doesn't prove a function starts there.

| Other checks | Result |
|---|---|
| [Long loops](tests/binary/loop_flow.rs) | Twelve more returns matched with higher limits, including a trace of 101,709 memory accesses. Faults sampled at 200 points. |
| [Jump tables](tests/binary/jump_table.rs) | 4,404 calls matched across 661 distinct jumps from table to case, plus 85,814 injected faults |
| [Integer division](tests/binary/divide.rs) | 645 divide faults across 76 entries matched through the last memory access, plus 12,365 injected faults |
| [x87](src/binary/lift/x87.rs) | 26 of 29 selected functions matched |
| Halo 2 transform at `0x00142a60` | All 13 words matched a handwritten reference on 4,096 finite inputs. The rewrite matched the previous export on 2,560 calls and 81,920 injected faults across 64 buffer layouts. |
| Halo 2 CRC table | All 256 entries and five output registers matched, plus 780 injected memory faults across three buffer layouts |
| Handwritten Halo 2 code | Four node mask routines matched on EAX and the final eight words across 4,096 calls |
| Handwritten Halo 1 code | Still blocked on extended precision and an unsupported callee |
| zlib, Linux ELF32 | 3 of 12 functions emitted. Both CRC routines matched across 2,048 calls |
| zlib, Win32 DLL | 26 of 148 candidates emitted. Both CRC routines matched across 2,048 calls |
| Small Win32 DLL | Both exports translated. The generated Rust matched across 2,048 calls |

All three workspaces build in both modes. In Halo 2, 578 callers hit the same first blocker. The callee moves the stack pointer by a runtime amount. `bridge_targets.tsv` finds 1,016 callers with a single missing host target.

[Compare two exports](REFERENCE.md#compare-exports) of the same binary by address.

```sh
cargo run --example compare -- before/ after/ > changes.tsv
```

A function can match every input we try and still have a terrible name.

[Binary and IR reference](REFERENCE.md) · [Synthetic binary tests](tests/binary.rs) · [Try it without a binary](examples/names.rs)
