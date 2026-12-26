# 0xidise

<p>
  <img align="right" width="24%" src="assets/lifted-ir.png" alt="Oxidising agent, C air and lifted IR">
  <img width="58%" src="assets/warning.svg" alt="Warning. Binaries may oxidise into suspiciously well-structured Rust.">
</p>

Give it a binary or [your own IR](REFERENCE.md#from-a-lift). You get a Rust workspace and a report on what got skipped.

Wish I'd thought of this before rewriting Halo 2 the hard way.

## Give it a go

You'll need Rust and [Git LFS](https://git-lfs.com/). The twelve model files get compiled into the binary. [How to train them](TRAINING.md).

```sh
git lfs pull
cargo run --release -- binary app.exe
cargo run --release -- check app-rust
cargo check --manifest-path app-rust/Cargo.toml --workspace --offline
```

Use `--out DIR` to pick a new directory. [Bring your own host](REFERENCE.md#external-calls) to run code that needs memory or external APIs.

| Input | Support |
|---|---|
| Windows, x86 (PE32) | Reads `.exe` and `.dll` files, including exported functions |
| Windows, x86-64 (PE32+) | No Win64 lifter yet |
| Linux, x86 (ELF32) | Reads executables and shared objects. [Run a static executable](REFERENCE.md#running-a-static-linux-executable) with `--linux-runner` |
| Original Xbox (XBE) | Reads the extracted executable |

Got two stripped i386 ELF builds? [Match functions across builds](REFERENCE.md#matching-two-builds) while you export. Each suggestion links to the Rust when available.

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

The [recogniser](src/ir/transforms.rs) found one such routine across the four games below. Thirteen functions call it directly at 52 sites. Another 56 reach it through those callers.

## Where does it go?

Here's part of the Halo 2 workspace with `--stubs --learned-reconstruction`.

```text
halo2-rust/
├── Cargo.toml
├── src/lib.rs                         re-exports the recovered functions
├── crates/
│   ├── runtime/src/
│   │   ├── lib.rs                     memory and host interfaces
│   │   └── shared_views.rs            records used across crates
│   ├── shared/src/sections/vectors.rs
│   ├── state_00510a0c/                two writers, no reliable domain name
│   ├── topic_engine_globals/
│   ├── topic_projectile/
│   ├── topic_turret/
│   └── topic_weapon/
│       ├── memory.md                  offsets, types and access modes
│       ├── state.md                   fixed addresses and their users
│       └── src/
│           ├── modules/weapon/
│           ├── sections/weapon.rs      inferred from nearby functions
│           └── views/weapon.rs
├── index.tsv                          address → crate, file, line and calls
├── islands.tsv                        evidence for grouping functions
├── dependencies.tsv                   which crates had to stay together
├── clusters.tsv                       who calls into each group
├── ownership.tsv                      who reads and writes each global
└── entries.tsv                        what got through and what didn't
```

Weapon calls into engine globals, so Cargo gets a path dependency.

```toml
ox_topic_engine_globals = { path = "../topic_engine_globals" }
```

Projectile, turret and weapon use the same four-field record. It lives in `runtime`, so each gets its own crate. When two crates call back into each other, [the exporter](src/ir/project/domains.rs) keeps them together.

In Halo 2, `000167a0` and `0001bd50` never call each other, but they touch ten of the same globals. The [two grouping models](TRAINING.md#training-the-island-model) put them and two neighbours in `group_000167a0`. `islands.tsv` shows why.

Follow a crate’s `state.md` to the functions that write a global. `memory.md` shows the fields they access. If more than one crate writes the same address, [the report](REFERENCE.md#state-clusters) flags the conflict.

## Rewriting a function by hand?

```sh
oxidise replay default.xbe 000645d0 set_local_name.rs --signatures symbols.tsv
```

Your file needs one free `pub fn`. The original machine code and your Rust start from the same registers and memory, then the return value, every byte written outside the stack and any call without a lifted body have to match. You get `equal on 64 of 64 cases` or the first difference. Exit codes are 0 for equal, 1 for different and 2 if no case got far enough to tell.
Parameters follow the signature. Without one, or if the code contradicts it, name a parameter after its register (`eax`, `this` for ECX) and the rest come off the stack in order. Take guest memory as `memory: &mut impl Memory`, or `&mut Guest` to `call` original functions. Handles are tuple structs over a `u32`. For methods, closures and richer types, [add an adapter](REFERENCE.md#replaying-one-function) with `--bind`.
The inputs are made up, so check how many paths ran. `--record FILE` saves each case with the original's results. `--inputs FILE` runs saved ones, including any you captured from the game. [The format and limits](REFERENCE.md#replaying-one-function).

## Why bother joining branches?

Copy the rest of a function into both sides of an `if`. Do that a few times and you get thousands of lines of perfectly valid Rust.

[0xidise follows nested branches](src/binary/lift/join.rs) to find where they meet. Each arm does its own reads and hands back the values the rest of the function needs. If two ways out of a loop have the same cleanup, Rust can `break` and do it once.

In Halo 2, `0x00121280` takes 1,950 lines with [nested joins and shared loop exits](REFERENCE.md#control-flow) disabled. With both on it takes 117. Across the 22,433 standalone functions both settings recovered, that's 13% fewer lines.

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

In Halo 1, `cross_product_00011270` gets its name from the maths. The [recogniser](src/ir/naming.rs) checks which components get multiplied and which way round the subtraction goes for all three outputs. Those reads become `lhs_x`, `rhs_y` and so on.

In Burnout 3, `store_f32_scaled_difference_00283d40` reads two floats, subtracts them and scales the result. What those numbers mean is still a guess.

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
    N -. suggest names, shared views and vector maths .-> R
    N -. group related functions .-> P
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
| 8. [Write the workspace](src/ir/project.rs) | Keep shared layouts together. One [network](TRAINING.md#training-the-island-model) scores pairs using calls, callbacks, strings and globals. A [second](TRAINING.md#training-file-placement) checks how much evidence connects the groups. Merge dependency cycles and link the remaining crates through Cargo. |
| Optional [replay](src/verify.rs) | Run both versions with the same inputs. Compare results and memory accesses, then fail each access in turn. |

Experimental `--learned-reconstruction` lets a network suggest how many values a function takes and returns on the x87 stack. The lifter [checks the suggestion](REFERENCE.md#learned-reconstruction) before using it. See `proposals.tsv` for the ones it rejected.

Workspace exports run [structural recovery](REFERENCE.md#structural-recovery) and [vector cleanup](REFERENCE.md#learned-cleanup) by default. An explicit profile controls both. The second pass spots vector maths. It learnt from [Rust projects and games](TRAINING.md#training-vector-cleanup). This is the same calculation, in the same order.

```rust
// Before
let sum = Float32::add(Float32::mul(x, x), Float32::mul(y, y));

// After
let length_squared = Float32::length_squared([x, y]);
```

Three Halo 2 callbacks copy the same four fields. They share one implementation. Here's the body of `weapon::write_record`.

```rust
let destination = memory.read_arg(stack, 3)?;
for _ in 0..2 {
    memory.clear_words(destination, 4)?;
}
let handle = memory.read_arg(stack, 1)?;
RecordFields3::copy_from(memory, RECORDS, handle, destination)?;
Ok(destination)
```

Yes, it clears the same four words twice. Either pass can fault. The [network](TRAINING.md#training-shared-views) spots the family. The [exporter](src/ir/tables.rs) checks which reads and writes can move into the helper. `relations.tsv` shows the evidence.

[Target profiles](REFERENCE.md#target-profiles) set the ABI, floating-point assumptions and analysis limits. Start with [x86.toml](examples/x86.toml) and pass it with `--profile`.

## What if I don't have the DLL?

Run `oxidise binary app.exe --stubs`. You get editable Rust for unresolved calls the exporter can route. Hand [the guide](src/binary/externals/STUBS.md) and `stubs.tsv` to a coding agent. Each row points to a function to implement and the callers to check. Untouched stubs return an error. Conversion runs offline.

Know [the signature](examples/hooks/externals.toml)? Pass `--externals api.toml` for a typed endpoint. Add `--hooks` if you want to swap handlers while the program's running.

```rust
// Missing calls return an error by default.
let mut hooks = Hooks::new(memory);

// Log the arguments and return -1 until we have an implementation.
hooks.on_query.fallback = Some(-1);

// Later, in the same process
hooks.on_query.bind(|_, (token, delta)| Ok((token as i32).wrapping_add(delta)));
```

Have static C++ symbols for the program? Pass [`--signatures symbols.tsv`](REFERENCE.md#c-signatures) to use their names, types and modules. It's optional, and the code wins any argument.

In the [demo](examples/hooks/run.sh), edit [fallbacks.txt](examples/hooks/fallbacks.txt) and enter `reload examples/hooks/fallbacks.txt`. The next call picks it up without a rebuild. Bound handlers and explicit fallbacks take priority. `strict` clears all three. A fallback only supplies a return value. If the caller expects a buffer to be filled in, you need a handler.

## What about Xbox Live?

If all you've got is a guest address, export with `--bridge-calls --hooks`. Pick a target from `bridges.tsv` or the missing-call log. Bind it at runtime.

```rust
let mut host = Hooks::new(memory);

// One stack argument, callee pops four bytes. Report offline for now.
host.fallback_guest(target, 4, offline_code);

// Swap in a handler when you know what the call does.
host.bind_guest(target, 4, move |mem, call| {
    let output = call.argument(mem, 0)?;
    mem.write(output, 4, status)?;
    Ok(call.returning(0))
});
```

Run `sh examples/hooks/guest.sh` to try the [whole thing](examples/hooks/guest.rs) on a tiny Win32 client. It needs Rust, clang and lld-link.

Unbound calls log the target and registers, then stop. The [generated host](REFERENCE.md#guest-calls) checks stack cleanup and the return address. You supply the service, its error codes and any output writes.

## How much gets through?

I run the same build against four original Xbox executables. Each candidate address counts once per game. Burnout 3 alone has 8,352 functions that copy one word between fixed addresses and return the incoming EAX.

| Original XBE | Candidates | Standalone | Needs guest host | Skipped |
|---|---:|---:|---:|---:|
| Halo 1 | 7,920 | 1,741 | 2,429 | 3,750 |
| Halo 2 | 15,354 | 5,096 | 5,627 | 4,631 |
| Burnout 3 | 21,268 | 16,117 | 3,009 | 2,142 |
| Black | 6,754 | 2,509 | 2,804 | 1,441 |
| **Total** | **51,296** | **25,463** | **13,869** | **11,964** |

Standalone is the default. You supply memory. An entry that needs a declared external is marked `external` in `entries.tsv` and excluded from the standalone count. Pass `--bridge-calls` to get the extra functions in **Needs guest host**. Use `--hooks` or implement [WordHost](REFERENCE.md#guest-calls). **Skipped** is what's left with that enabled.

The table leaves [speculative discovery](REFERENCE.md#candidates) off. In a separate run on Halo 1, Halo 2 and Burnout 3, enabling both `callback_immediates` and `isolated_pointers` added 1,974 candidates. The 652 extra standalone entries matched on 28,219 completed calls and 342,818 injected faults.

How many are actually functions? With the host enabled, 37 of the 231 starts supplied by the image or reached by direct calls from those seeds still skip. Include calls in disconnected code and it's 3,434 of 18,558. [`coverage.tsv`](REFERENCE.md#candidates) breaks that down by evidence. `coverage_blockers.tsv` shows why.

393 of those skips can resume inside a live stack frame. Add [`--frame-blocks`](REFERENCE.md#candidates) to export them separately. They don't count as standalone functions.

Some compilers call a helper to build a stack frame, move the return address and jump back. 0xidise [lifts the helper into the caller](REFERENCE.md#image-and-calling-constraints) and checks where it returns. A wrong address gives you a `TargetError`.

472 standalone entries also check the stack pointer at runtime. If it comes back in the wrong place, you get a `FrameError`. Set `runtime_stack_checks = false` under `[analysis]` to require static proof of stack balance.

I start with 48 inputs per standalone function and check the Rust against a separate x86 lifter and interpreter. I compare EAX, the memory trace and the bytes written. Then I fail each access in turn and check where the Rust stops. For long traces I sample the fault positions.

The seven new standalone entries from aligned stack recovery matched on 185 completed calls and 1,339 injected faults. Three callers didn't take their linked paths in those tests.

The 102 extra standalone entries between `7d36b8d` and `ad76865` matched on 3,091 completed calls and 19,695 sampled faults. Five had just one completed input. Three needed follow-up runs with targeted inputs or a reference that follows a moved return address.

In the Black replay at `7d36b8d`, 2,472 of 2,487 standalone entries matched on at least one input. That's 97,157 completed calls and 1,414,493 injected faults. The reference couldn't complete a case for the other 15.

The replay baseline at `7bd0ba0` covered 22,744 of 22,795 standalone entries across 1,017,811 completed calls and 8,348,803 injected faults. Of the 51 that didn't return within the [main replay limits](REFERENCE.md#replay-limits), 15 finished on longer runs, six with specific inputs and one with its jump table loaded from the image. That left 29 unchecked in the baseline.

With both discovery options on, I also checked every returned register for 4,438 new or changed functions and 1,023 more callers. All matched on at least one completed input. For 220 of them the comparison covers just one input.

In the original replay baseline, 123 standalone entries [found only through data pointers](REFERENCE.md#candidates) start inside another decoded instruction. **121 still passed replay.** Matching the bytes from an address doesn't prove a function starts there. [boundaries.tsv](REFERENCE.md#candidates) shows what else reaches it.

| Other checks | Result |
|---|---|
| [SSE comparisons and sign masks](tests/binary/packed.rs) | 11 standalone entries matched on 244 calls and 4,576 injected faults. Another 48 calls exercised a linked Burnout 3 routine across all 17 pointer slots |
| [Stack helpers](tests/binary/stack_helpers.rs) | 19 standalone entries in the table above matched on 606 calls and 29,354 injected faults |
| [Guest calls](REFERENCE.md#guest-calls) | Four callers ran against a scripted host. 81 complete runs, 1,302 injected failures and 84 incorrect stack returns rejected by the host. |
| [Helper returns](tests/binary/xmm_input.rs) | 27 more Black entries and 49 in Burnout 3. All 76 matched across 1,606 completed calls and 70,858 injected faults. |
| [Long loops](tests/binary/loop_flow.rs) | Fifteen more returns matched with higher limits, including a trace of 101,709 memory accesses. Faults sampled at 244 points. |
| [Narrow and rebased switches](tests/binary/jump_table.rs) | 16 dispatchers and 7 callers recovered. With both discovery options enabled, all 23 matched across 993 completed calls and 41,174 injected faults. A separate pass took each entry through a switch, including the ones that returned early in the first run. |
| [Jump tables](tests/binary/jump_table.rs) | 5,996 calls matched across 801 distinct jumps from table to case, plus 222,483 injected faults |
| [Integer division](tests/binary/divide.rs) | 645 divide faults across 76 entries matched through the last memory access, plus 12,365 injected faults |
| [x87](src/binary/lift/x87.rs) | 511,664 operand pairs matched an independent implementation for add, subtract, multiply, divide, square root, comparison and conversion to binary32, binary64 and signed 32- and 64-bit integers |
| Halo 2 transform at `0x00142a60` | All 13 words matched a handwritten reference on 4,096 finite inputs. The rewrite matched the previous export on 2,560 calls and 81,920 injected faults across 64 buffer layouts. |
| Halo 2 CRC table | All 256 entries and five output registers matched, plus 780 injected memory faults across three buffer layouts |
| Handwritten Halo 2 code | Four node mask routines matched on EAX and the final eight words across 4,096 calls |
| Halo 1 cross product at `0x00011270` | All three components matched on 4,096 vector pairs with a separate output buffer and with the result written over either input |
| Halo 1 quaternion to matrix at `0x000b5f60` | All 13 output words matched the handwritten port on 4,096 inputs |
| zlib, Linux ELF32 | 3 of 12 functions emitted. Both CRC routines matched across 2,048 calls |
| zlib, Win32 DLL | 26 of 148 candidates emitted. Both CRC routines matched across 2,048 calls |
| Small Win32 DLL | Both exports translated. The generated Rust matched across 2,048 calls |

If two indirect calls leave 12 bytes on the stack, how many should each one have popped? 0xidise [compares return paths](REFERENCE.md#guest-calls) and counts pushes before each call. `cleanup.tsv` shows the contract your host has to verify.

The Halo 1, Halo 2 and Burnout 3 workspaces also build with both discovery options enabled. In the default Halo 2 export, `blockers.tsv` lists one recursive call as the first blocker for 395 callers. Fix it and you can hit another blocker. With `--bridge-calls`, `bridge_targets.tsv` finds 747 callers with a single missing host target.

[Compare two exports](REFERENCE.md#compare-exports) of the same binary by address. `--details` includes renames and changed skip reasons. `--fail-on-loss` fails if even one standalone address drops out, however many you gained.

```sh
cargo run --example compare -- --details --fail-on-loss before/ after/ > changes.tsv
```

A function can match every input we try and still have a terrible name.

[Binary and IR reference](REFERENCE.md) · [Synthetic binary tests](tests/binary.rs) · [Try it without a binary](examples/names.rs)
