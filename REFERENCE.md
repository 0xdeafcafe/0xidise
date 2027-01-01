# 0xidise reference

## From a binary

```sh
cargo run --release -- binary app.exe --out recovered
cargo build --manifest-path recovered/Cargo.toml --workspace --offline
```

The [workspace](#splitting-the-output) defaults to `<image-stem>-rust/` in the current directory. Use a new directory each time. Diagnostics go to stderr.

| File | What to look for |
|---|---|
| `candidates.tsv` | Why discovery picked each address and which instructions overlap it. |
| `boundaries.tsv` | [Classify each start](#candidates) and show the instructions that support each interpretation. |
| `entries.tsv` | Each candidate and its first failure. Follow `blocked_by` one callee at a time or jump to `root_blocker`. `checks_frame` and `checks_target` include checks in linked callees. |
| `results.tsv` | What eax, ecx, edx, ebx, esi, edi, ebp and esp hold after each function: `returned` by the function, `unchanged`, `restored`, or `dropped_all_callers_known` with the number of direct callers. A proof of `restored` uses the two assumptions of `--recover-frames`. A register without a proof counts as `returned`. For esp, `restored` comes with the distance from the entry ESP to the ESP after `ret`, and `unproven` means that no single distance is known, as for a function that never returns or leaves by a jump to an unknown address. Written with `bridge_calls`. |
| `results-xmm.tsv` | The same for the 32 vector lanes `xmm0_0` to `xmm7_3`, low word first: `returned` exactly when the lane is in `extra_registers` of `entries.tsv`, `unchanged`, `dropped_all_callers_known` with the number of direct callers, or `unproven`. A function that code outside the export may call returns each lane that it or a linked callee writes. A lane is `unproven` if some return cannot supply it, or if only code behind the host can have changed it. The register file of the host already holds that change. |
| `covered.tsv` | Skipped addresses that no direct call reaches, with up to four exported functions that contain their code. Such an address is part of those functions, usually a branch target inside their frame. Written only if there are any. |
| `view_fields.tsv` | Each recovered field, storage type, possible pointee, reader and writer entries, crates and static site counts. Crate memory maps link to the code. |
| `matches.tsv` | [Reference suggestions](#matching-two-builds), including abstentions. |
| `relations.tsv` | Each pair in a shared view, its field count, matching callback displacement if present, shared reference counts and model score. Written when any views merge. |
| `proposals.tsv` | With `--learned-reconstruction`, the proposed x87 input and output counts, abstentions and rejection reasons. Join `entry` to `entries.tsv` for the final export status. |
| `frame_blocks.tsv` | With `--frame-blocks`, the enclosing entry, stack depth and host requirements for each [continuation](#candidates). |
| `blockers.tsv` | First blockers ranked by affected callers, with direct callers and maximum depth. A fix can expose another blocker. |
| `bridges.tsv` | With [guest calls](#guest-calls) enabled, linked direct host edges and lifted indirect sites with the expected stack cleanup. Indirect sites are listed before branch folding. |
| `bridge_targets.tsv` | In the same mode, rank targets by entries with no other host dependency. |
| `cleanup.tsv` | Expected bytes popped and the evidence for each indirect call site in host mode. |
| `controls.tsv` | Decoded instructions that change the execution mode. |
| `regions.tsv` | Loads and stores in each function by where the address leads. `frame` is stack relative, `global` starts from a constant image address, and `object` starts from a loaded, passed or returned word. A field adds only a constant and an element adds something computed. The last column is the weakest host the function needs. |
| `globals.tsv` | Each run of overlapping writable image bytes and how instructions refer to it. `ownable` means only exported functions use it, always at a constant address. An array accessed from a lower base can still overlap it. |
| `region_sites.tsv` | With `--sites`, every access counted in `regions.tsv`: the function, x86 instruction, region, view and field if one was recovered, width and direction. `offset` is relative to the view, or to the entry stack pointer for a frame, or is the address of a global. A read-modify-write has two rows. Code repeated in branches repeats its rows. `target` is 1 for functions listed with `--entries`. With `--owners` five more columns follow. They give the type of the address, the offset in it, the outcome, and for an address without a type the nearest place whose type would give it one (`source`), and for a typed one the rule that found it (`rule`). An `unknown stride` row gives the offset it reaches in the record, counted from the first element. The outcome is `field` for a declared field, `declared from usage`, why the type has no such field, or where an address without a type came from (an untyped argument, load, global or call result, an unknown stride, a computed address, or types that disagree). `unmatched` marks a site that simplification removed or that could be one of several. |
| `profile.txt` | Effective target settings and analysis limits. |

For a single Rust stream use `--stdout` instead of `--out`. Both modes accept `--report FILE` and `--controls FILE` for separate copies of the reports at new paths.

```rust
let image = std::fs::read(path)?;
let translation = oxidise::binary::translate(&image)?;
translation.write_project(std::path::Path::new("recovered"), false)?;
```

### Checking the wiring

Every workspace export checks the generated Rust against the link graph before writing files. To check a saved workspace or compare two exports of the **same binary**, run

```sh
oxidise check recovered
oxidise check recovered --against previous
cargo check --manifest-path recovered/Cargo.toml --workspace --offline
```

The check parses the indexed Rust pages, follows the generated module exports and crate imports, and counts direct calls per caller and target. For binaries it also cross-checks the candidate ledger in `entries.tsv`. A missing definition, an extra call or a changed direct target fails the check. Folding identical branches can reduce the number of copies of a call. The comparison reports those differences too. `--against` compares guest addresses, so moving a function between crates or renaming it is fine.

Keep the generated layout and reports intact. This check understands the emitter's import and call syntax. It compares counts, so it cannot tell whether two calls exchanged branches, whether arguments changed, or where a runtime pointer goes. Use [execution checks](#running-a-static-linux-executable) for observed paths.

### Replaying one function

`oxidise replay IMAGE ENTRY REWRITE.rs` checks a [hand-written function](README.md#rewriting-a-function-by-hand). The [replay](src/binary/oracle.rs) lifts the entry and everything it calls directly, then runs that in an [interpreter](src/binary/calls/replay.rs) with the arithmetic of the emitted Rust. The rewrite is compiled by `rustc` with overflow checks and runs in its own process, so a crash or an endless loop is reported as a difference. Only replay code you trust. It isn't sandboxed.

A case is plain text with hexadecimal values. `memory` lists bytes from an address up. `answer` gives EAX, ECX and EDX for each call that has no lifted body, in order. The lines after those hold the original's results and are ignored on input.

```text
case 043c5b04b7c33ae0
register eax 01002000
memory 01002000 480069000000
answer 0011c2a0 00000001 00000000 00000000
write 004cd86a 480069000000
return 00000000 00000000 -
outcome returned
```

Methods, traits, closures, `Option` and enums have no fixed place in a register. Pass `--bind FILE.rs` with an adapter: one `pub fn` with the raw interface that builds the arguments, calls the rewrite and encodes its result. It is compiled inside the rewrite's module, so private fields are in reach. An adapter can hide a mistake in the rewrite, so review it as part of the claim.

```rust
pub fn bound(eax: u32, guest: &mut Guest) -> Result<bool, Stop> {
    let authority = match guest.read(eax.wrapping_add(60), 4)? {
        0 => None,
        at => Some(guest.read(at.wrapping_add(48), 1)? as u8),
    };
    Ok(simulation_is_authority(authority))
}
```

An error from the rewrite matches only a division fault in the original. A case is left out if the original reaches a limit, one of its own stack or jump checks, or processor state that a case cannot hold, such as the time stamp counter. Locked operations run as a read and a write. Reads aren't compared, nor are writes to the stack. Any memory a case doesn't mention comes from the image, or is made up from the case number. When the rewrite calls an original function, only the registers and stack arguments it supplies are compared. An entry without a lifted body can't be replayed.

### Exporting functions that only compute

`oxidise clean IMAGE --out DIR` writes an ordinary crate from the functions whose whole call tree touches nothing but its own stack frame. Each gets typed parameters, one result and a file of its own. None takes guest memory, a host or a stack pointer, and the crate has no dependencies. It needs `rustfmt`.

| Option | Use |
| --- | --- |
| `--entries FILE` | Hexadecimal addresses to export. Their callees come too. |
| `--signatures FILE` | [Symbols](#c-signatures) for names, types and modules. If the optimiser moved the parameters and no single placement explains the code, only the name and result are used. |
| `--owners DIR` | Experimental. Tables of the program's own objects: `owners.tsv`, `fields.tsv`, `globals.tsv` and `methods.tsv`. Lowers the wanted functions and what they call as one closed group: calls go straight to the function, a virtual call listed in `methods.tsv` (`owner`, `slot`, `name`, `arguments`, `result` and optionally `parameters`) needs only its object and arguments, and a value written through a pointer argument is returned instead. An owner with virtual methods and nothing else becomes a trait. One that also has fields, or functions in `places.tsv` or the symbols, is a struct. If exactly one function of `Door` has the name of a virtual method, a call of that method is a plain call of the function, `door.open(..)`, and it is refused if the function is. If a written function makes a virtual call through `Door`, it holds `methods: Box<dyn DoorMethods>` at the original table offset, and the call is `door.methods.open(..)`. The trait lists the methods without a single implementation. A parameter declared as a known struct or a pointer to one becomes `&T`, or `&mut T` for `*mut T`. Parameters that name trait-only owners stay `u32`. Overlapping borrows in a virtual call are refused if either borrow is mutable. When a parameter has no declared name, the converter uses the name that the functions of that name agree on in the tables or symbols. A struct has no field in the first four bytes, and one with a trait has no other field `methods` and no type or [callback](#calls-through-a-pointer) interface `DoorMethods` beside it. A callback field at offset 0 counts as such a field. Otherwise it stays a trait and what uses its fields is refused, or the export fails if `places.tsv` gives it functions. A call whose address could stand for methods of two objects, one inside or right after the other, is refused, and so is a function that reads or sets the address of the table as a word. The words in memory become fields of the declared objects, so the exported functions take owners as references and hold no address. Optional tables say more: `params.tsv` (`entry`, `input`, `type`) types an input, `names.tsv` (`entry`, `input`, `name`) names one, `variants.tsv` (`union`, `variant`) lists the payloads of a tag, and `callbacks.tsv` and `dispatch.tsv` say where [calls through a pointer](#calls-through-a-pointer) go. The types go to `src/owners.rs`. A struct lists its fields and no padding. A field called `o` and its offset in `fields.tsv` or `globals.tsv`, such as `o28`, counts as one without a name: it is written only if an exported function uses it, under the name that a declared parameter or method gives its value, or as `unknown_1` and up in the order of the offsets, private to the crate unless `--crates` splits it. `types-layout.tsv` has where the original keeps each written field (`type`, `field`, `offset`, `size`), and in a row without a field the size of the type. For a type with globals the offset is the address. A function that indexes an array or reads a tag payload returns `Result<_, Outside>`: the error means that the index or the kind of tag leads outside the objects, where the original would read other memory. Owners that several functions share go in one context struct. A word that several kinds of payload have in one place is read by kind, padding included. A word that finds an element of a list gets a type of its own, such as `TagIndex`, and so does the address of a function, as `Callback` with a constant for each name in `--names`. A field with a `pointee` in `fields.tsv` holds a handle such as `PartHandle`, one word with `NULL` for no object, unless a table or the code says that the field owns what it leads to (a buffer, a row, `parents.tsv`, what `loans.tsv` lends). A struct never contains another one through such a field, so a type can lead to itself. Handles are copied, tested and compared without the object. A function that follows the field `next` takes the object as a last parameter, `next: Option<&Part>` or `mut next: Option<&mut Part>`, and returns `Outside::Null` if it is `None` there. An input that a caller gives a handle stays a handle, with the object beside it, unless the function follows it on every way, so null gets to the function that tests for it. Its callers in the group pass it on, and the caller outside looks it up by the handle. A function is refused if it steps from one such object to the next, follows a handle that it changed or one of an object that its caller cannot tell, or stores the address of a referenced object as a handle. Two objects may be one if a handle leads to either and they have one type, or one has the type of the other inside, globals included. A function that writes one of two such objects, itself or in what it calls, is refused. If it only reads them, the replay also runs it with one object for both. The payload of a tag has what its fields lead to by value. A function that follows such a field and may write the same object through another input, a global or another such field is refused, and so is one that reads the address and does not follow it on every way, as the tag has no null. If fields of one name lead to several types, their handles stay `u32`. A byte that is only tested becomes a `bool`. Float arithmetic whose result is stored, returned or read as bits is done in `SseFloat`, which gives the NaN that SSE does; a result that is only compared stays an `f32`. An access that no table explains refuses the function. `replay/` is a crate that runs each typed function against its lifted form on made-up objects. It compares the result, every byte and the virtual calls, and prints the cases compared, the blocks reached, the cases for each kind of payload, and the cases left out: where the original left the objects, and where the typed function returned an error. An error over a tag counts as a difference if the original used only proper fields. Replay compares the guest addresses of virtual reference arguments, including recovered stack locals. `UnrecordedVirtualArgument` counts as a failed comparison when a reference has no recorded guest address. It does not run the original machine code. |
| `--names FILE` | Tab-separated address and name for the rest. |
| `--crates yes` | With `--owners`, write a [workspace of small crates](#one-crate-for-each-part-of-the-program) instead of one crate. |
| `--all yes` | With `--owners` and a `places.tsv`, also write the functions that are refused, [each in its final place](#every-function-in-its-final-place). |
| `--plain 0xADDR` | Print one function's original decoded instructions to stdout, with their addresses and bytes. Use the same lift options as the export. This mode does not need `--out`. |

Set `OXIDISE_LIFT_CACHE=DIR` to reuse lifting and frame recovery between runs. The cache also supplies the instruction listing for `--plain`, including notes on switch targets outside a function's bounds or cases it could not decode. Changes to the lifter, its input readers or the saved format invalidate the cache. Ownership inference and export run after loading.

The replay result line ends with a tab-separated `original k/n` field. It counts lifted branch marks reached in all cases for that function, including cases left out of comparison. An `original missed [..]` line lists any unreached mark numbers. `replay/lifted` has the lifted form of each wanted function as `sub_` and its entry. If the function did not link with its callees, each of its calls goes to `Memory::call` instead, which records the target and arguments and makes up an answer for the case. Rewritten code gets the same answers, and leaves the same record, by calling `recorded`. If such a form takes `stack`, pass it `Mem::stack` with the stack arguments. No cases are written for these functions. `not-linked.tsv` lists the wanted functions without a lifted form and why, and the last line of the output counts all of them. Both replay memories share `replay/image.bin`, which holds the file-backed bytes of executable and read-only sections outside the declared globals and dispatch tables. Allocated heap objects take precedence over the image.

Populate the cache with the full entry list, then use a smaller `--entries` file with the same lifting inputs. A request uses the largest valid save that covers it, selecting the requested roots and their callees. A request with an uncovered root saves its own set alongside existing saves. A checksum mismatch or decode error causes that file to be skipped.

A saved full lift keeps its original discovery, caller evidence, register results, frame and argument recovery, and symbol checks. A fresh subset can infer different interfaces or refusals from the code it reaches. Use the full lift to preserve the calling contracts seen across the image. A fresh lift answers what the isolated subset alone can establish.

With `--owners`, some instructions get a plain form because a finished function borrows its objects and has no processor state:

| Original | Written as |
| --- | --- |
| A move of 8 or 16 bytes | A read or write of each word, so of the fields it covers. An address that isn't aligned is no fault here. |
| A locked add, exchange, compare and exchange, and, or, xor | A read and a write. |
| `FNSTSW` after a comparison | C0, C2 and C3 of that comparison, if nothing reads another bit of the word. |
| A read of the clock or of a control word whose value nothing uses | Nothing. |
| A used `RDTSC` | One `UnfinishedHost::read_ticks` call returning a `u64`. EAX and EDX take the low and high halves of that sample. |
| ST(0) that fits an `f32` exactly, or that every possible caller immediately rounds to one | An `f32`. |
| Low XMM0 with a float declaration, or the sole observed result of a closed function with a binary32 consumer and no EAX reader | An `f32`. |
| Other x87 arithmetic | Calls to `Extended`, which rounds as the x87 does at full precision. |
| SSE conversions and square roots | Calls to `Float32`. |

`src/owners.rs` declares `Extended` and `Float32` if a function uses them. A record can use a hidden result pointer. An EDX reader can also establish a second result word. A `double` declaration alone cannot justify rounding to single precision or reading EDX:EAX. Unsupported cases include a control or status word whose unknown bits are used, `FSIN`, `FCOS`, `FPATAN`, `FPTAN`, `FYL2X` and `FRNDINT`, the approximate reciprocals, breakpoints, interrupts and ports, a `double` result, an x87 result that requires extra precision and a float passed on the x87 stack.

With owners, `return-proofs.tsv` records the [return rules](src/binary/clean/returns.rs) by callee and the caller for each recovered host edge. The proofs apply before object binding. Check `index.tsv` for the final clean set. An address-taken integer pair keeps both words when every exit defines them and a caller reads EDX or a decorated C symbol establishes the convention. A decorated function with no XMM write can discard a speculative mask of all 32 lanes only when no reader needs one. A host exchange can become a direct call only when the recovered interface supplies every input and every observed result.

Without a symbol, a parameter is a register or stack word that the code reads, and the result is what some caller reads back. `binds` holds an adapter for each of those, for `oxidise replay --bind`. Known 64-bit helpers such as `_allmul` get their documented types. `refused.tsv` gives the reason for everything left out.

The [frame pass](src/binary/frames.rs) behind it is also available for a normal export as `--recover-frames`, or `analysis.recover_frames`. Private stack slots become variables, stack arguments become parameters named `arg_1` and up, and registers that no caller reads are dropped. A slot stays in memory if its address leaves the function, and so do the locals above it, which can be parts of the same object. A callee that only uses a pointer at fixed distances and keeps no copy exposes just [the bytes it can touch](src/binary/frames/extent.rs). With `--owners`, the size of a type in `params.tsv` bounds a pointer that a callee keeps, unless the callee steps or indexes it, or the type has methods. A pointer that a loop only moves up leaves the slots below it alone. A frame that rounds the stack pointer down keeps its slots too, if nothing reaches them from the entry stack pointer. A slot that restores EBX, EBP, ESI or EDI stays a variable even beside such a local. It assumes that no other pointer reaches a private slot, that a pointer to a local never reaches a saved register, and that a host callee keeps EBX, EBP, ESI and EDI.

With `--owners`, a [local passed by address](src/binary/clean/locals.rs) is a variable of the caller, as in `let mut local = Door::cleared(); fill(&mut local);`. Every argument that leads into it has to go straight to a finished function that uses only known bytes at or above that address. Uses that overlap make one local. Its type is the one that a callee has for the input, from `params.tsv` or from another caller. Without one it is an array of numbers, `[0u32; 2]`, of the bytes that the callees and the caller use, and the callee takes a slice. `cleared` is written for each type that needs it. A function keeps its frame, and stays refused, if it stores, returns or compares such an address, steps it by a number that is not in the code, hands it to a method or in a tail call, calls the function that a field behind it holds, or passes two addresses in one local to one call. So does one whose local reaches the return address or an argument, or could meet the other part of a rounded frame. A type also has to be at least as large as the local and to have a value that is all zeros: one with virtual methods, a field that holds a function, a tag, a buffer, a loan, a field that something follows to another object, or a state without a name for 0 is refused, and so is a row of objects.

The local starts as zeros, where the original has whatever was left on the stack. In `replay/`, the lifted code keeps these locals at made-up addresses from `0xe9a50000`, zeroed whenever their function starts, so both sides begin alike. `lifted-all.txt` shows the same addresses. A difference that comes only from reading a local before anything sets it does not show.

The independent bodies in `lifted-all.txt` can have different inputs and results from those used by linked callers. For targets exported separately or supplied by a declaration, `lifted-abi.tsv` gives the linked signature. Use that signature for a recorded call when the body is missing or incompatible. Never run a declaration as the original.

`lifted-machine.txt` contains the processor portion of the replay prelude. Each side starts with a fresh clock, x87 status and control, and MXCSR in `replay_limit::run`. Processor answers follow the [reference model](src/binary/processor.rs), including binary64 approximations for transcendental functions. Replay checks use of that model. It cannot establish hardware rounding or exception parity.

#### Calls through a pointer

A function that calls through a pointer is refused unless a table says what the pointer is. `methods.tsv` does that for virtual calls. Two more optional files in the `--owners` directory cover a field that holds a function, and a table of functions that the program writes at run time. Both are tab-separated with a header line.

`callbacks.tsv` has one row for each field that holds a function.

| Column | Content |
| --- | --- |
| `owner` | Type in `owners.tsv` that has the field. Empty for a global. |
| `field` | Name of the field, or the hexadecimal address of a global in `globals.tsv`. It must be one `u32` without a pointee. |
| `name` | Name of the method that calls it. |
| `arguments` | Words on the stack, at most 11. |
| `convention` | `cdecl`, `stdcall`, `thiscall` (ECX comes first) or `fastcall` (ECX and EDX come first). |
| `result` | `u32`, or empty if nothing comes back. |

```text
owner	field	name	arguments	convention	result
Door	on_open	opened	1	stdcall	u32
	00460000	rang	0	cdecl	
```

The field becomes `Option<Box<dyn DoorOpened>>`. That trait has the one method and every `FnMut(u32) -> u32` implements it. A call is `door.on_open.as_mut().ok_or(Outside::Tag)?.opened(size)`, so a call through null returns an error. A test for null stays a test.

Storing zero clears the field. Storing the address of a function that is exported in the same run stores a closure that calls it, `Some(Box::new(|argument_1: u32| twice(argument_1)))`. The box can't borrow the owners, so that function may need no owner and take no reference, and it must return a whole word, which is no float in ST(0) or XMM0, if the row has a result. Anything else stored there refuses the function that does it, as does any use of the word as a number.

`dispatch.tsv` has one row for each table.

| Column | Content |
| --- | --- |
| `table` | Hexadecimal address of the first entry. It must not overlap a global. |
| `rows`, `columns` | Size of the table, in entries of four bytes. An empty `columns` is one. |
| `name`, `arguments`, `convention`, `result` | As above. |

```text
table	rows	columns	name	arguments	convention	result
00460100	4	12	step	1	stdcall	u32
```

All tables together are one object, the trait `Dispatch`, which the caller supplies. A call through `table[row * 12 + column]` becomes `step(row * 12 + column, argument)`, with the index in entries first. The index isn't checked against the size. Reading an entry for anything but a call is refused, and so is writing one.

A call is only recognised if its target was read from the field or table since the last call and since any store that could have changed it, in the same path or before it, and if the caller cleans up the stack as the convention says. In the replay a field holds nothing or one of a few made-up functions. Both sides must make the same calls with the same words, and get the same answers.

Check each function against the original. `--root` compiles the whole crate, so calls between its files work.

```sh
oxidise clean default.xbe --entries wanted.txt --signatures symbols.tsv --out clean
oxidise replay default.xbe 0013e3a0 clean/src/integer_math/floor_log2.rs --root clean/src --signatures symbols.tsv
```

#### One crate for each part of the program

With `--crates yes`, the `crate` column of `owners.tsv` [decides the crate of each type](src/binary/clean/crates.rs). Without the switch the column has no effect here.

```text
clean/
├── Cargo.toml               the workspace
├── crates/
│   ├── farm-tools/          Cargo.toml and src, with a module for each source module
│   ├── shared/              what uses no type of the table
│   └── unplaced/            types without a crate, and what fits no single crate
├── merged.tsv               crates that became part of another
├── index.tsv                function → crates/<crate>/src/<module>.rs
├── types-layout.tsv         type, field → offset and size in the original
└── replay/                  depends on every crate
```

| Item | Crate |
| --- | --- |
| Type with a row in `owners.tsv`, and all its methods | The one in its row. An empty cell means `unplaced`. |
| Anything else that leads to no type of the table, such as `Outside` | `shared` |
| Anything else that leads to types of one crate | That crate |
| Anything else that leads to several, such as a view or a free function | The one of them that depends on all the others already, or `unplaced` |

A crate depends on those whose items it names. Every item, field and method is `pub`, since another crate may need it. Crates that need each other, directly or around a longer cycle, become one: the crate with the most types, functions and methods. `merged.tsv` has a row for each of the others, with the columns `crate`, `into`, `items`, `uses` and `used_by`. The last two name one use in each direction, which is where to start if the two should be apart.

The name of a crate is in lower case with hyphens. One that Rust or this layout uses already, such as `core` or `shared`, gets `-crate` at the end. The replay still runs its own copies of the functions, with counters in them. Its dependencies, named `clean-<crate>`, only make sure that the crates compile. Modules in `aliases.tsv` have no crate in front.

#### Every function in its final place

With `--all yes`, a [refused function](src/binary/clean/whole.rs) is written too, in the file and `impl` block that its clean form would have. Which functions are clean, their text and the replay's copies of them stay the same.

| Place | First of these that there is |
| --- | --- |
| File, owner and name | The row of `places.tsv` |
| Owner | The class in the symbol, through the `original` column of `owners.tsv` |
| Otherwise | A free function in the file of its module, or in `unplaced` |

```rust
impl Door {
    /// NOT CLEAN: an access that no table explains
    pub fn open(&mut self, arg_1: u32, memory: &mut dyn Memory) -> Result<u32, ()> {
        let ecx: u32 = memory.place(std::ptr::from_ref(self).cast());
        memory.write(ecx.wrapping_add(8u32), 4, arg_1)?;
        Ok(0u32)
    }
}
```

An input with a row in `params.tsv` is a reference to its type, and the receiver if that is the owner. `memory.place` gives its address. Other inputs stay words with their lifted names. The rest of the body is as in `lifted-all.txt`: a call goes through the memory with the address of the function, and a function that needs its own stack frame shows what it does but cannot run. [Memory](src/binary/clean/guest.rs.txt) and what else the bodies need are in `src/guest_memory.rs`. A type of the program with one of those names keeps it, and the other gets `Guest` in front. A type that no clean function uses is declared without fields. A name that is taken gets the entry at its end.

The optional table `modules.tsv` (`module`, `crate`) says which crate a free function goes to with `--crates yes`. Other columns are ignored. The types in the signatures of lifted functions count as uses, so more crates can need each other and become one than without the switch: see `merged.tsv`. The replay does not depend on the crates then, as the lifted functions may not compile.

`index.tsv` gets a column `state`, which is `clean` or `lifted`. `layout.tsv` has a row for each function with the columns `entry`, `crate`, `file`, `owner`, `name` and `state`. Its state is `missing`, without a file, if there is no lifted body to write; `refused.tsv` says why. Without `--crates yes`, the crate is the one that the tables name.

### Running a static Linux executable

For a trusted, statically linked i386 ELF (`ET_EXEC`), add an executable to the workspace.

```sh
cargo run --release -- binary tree.elf --linux-runner --unwind-entries --out tree-rust
cargo build --manifest-path tree-rust/Cargo.toml --offline
printf 'src/main.rs\nsrc/lib.rs\n' | OX_CHECK=1 tree-rust/target/debug/oxidised --fromfile -J .
```

The executable starts at the ELF entry. It runs Rust blocks in `src/blocks/` with explicit registers, flags and a guest stack. Indirect calls and returns select the next block by address. This lets a caller run when the function lifter failed on a different path. The library and its coverage figures stay separate.

- `OX_CHECK=1` replays eligible completed calls through the structured library. Each call must consume the same reads and writes in order and agree on the stack pointer and returned registers. Replay uses recorded read values and never repeats writes. It covers scalar leaves, including loops where each back edge consumes a memory event. Stderr lists checked addresses and counts.
- `OX_BLOCKS=1` prints each visited block address once. Join with `entries.tsv` to see which skipped starts ran. `OX_CALLS=1` logs calls and syscalls. `OX_TRACE=1` logs block registers.
- An unsupported instruction, missing block, unknown syscall, memory fault, replay mismatch or resource limit stops execution with a diagnostic and status 125. `runner_traps.tsv` includes static traps such as padding. Execution can also stop at a computed target the decoder missed.

The single-threaded host provides arguments, standard streams, an empty environment, a virtual root, TLS and limited allocation. Guest paths never open host files. Library hooks only apply to the library. There is no dynamic loader, general filesystem, complete x86 implementation or Xbox host. The runner caps translated instructions at 500,000, guest memory at 256 MiB and execution at five million blocks. Use trusted inputs. Keep the workspace private because `src/load_*.bin` contains original load segments.

To reproduce the native comparison, build the release CLI and run [bench_export.sh](examples/train_encoder/bench_export.sh) followed by [check_runner.sh](examples/train_encoder/check_runner.sh). The first script builds two stripped, shuffled layouts of tree 2.1.0 with Clang, Zig and LLD. The second builds a native reference from the same source and compares stdout, stderr and status for 20 cases per layout. It also records visited blocks and replayed calls. These cases exercise specific paths. They cannot establish equivalence for every input.

```sh
cargo build --release --locked --bin oxidise
bash examples/train_encoder/bench_export.sh "$TMPDIR/tree-bench"
bash examples/train_encoder/check_runner.sh "$TMPDIR/tree-bench" "$TMPDIR/tree-runs"
```

### Matching two builds

```sh
cargo run --release -- binary fast.elf --unwind-entries --match-reference debug.elf --out recovered
```

Both options support stripped i386 ELF with a section table, `.text` and the LLD-style PC-relative `.eh_frame_hdr` and `.eh_frame` index. Symbol tables, including dynamic ones, are rejected. The benchmark uses statically linked executables.

- `--unwind-entries` (or `analysis.unwind_entries = true`) seeds discovery from unique in-bounds code ranges in the input alone. They count as image seeds. An unwind range can be a fragment. All ordinary lift checks still apply.
- `--match-reference` compares a second build (typically `-O0`) with the input (typically `-O2`). The [encoder and classifier](TRAINING.md#learning-a-function-encoder) use decoded bodies, nearby calls and data references. This flag only adds a workspace report. It never seeds discovery or transfers names.

`matches.tsv` has one row per eligible reference function (at least 12 decoded instructions). A review score ranks suggestions. It isn't a probability. Several rows can point at the same target. Empty source columns mean the target has no emitted Rust. Look up its address in `entries.tsv` to distinguish a skip from an undiscovered address.

### Compare exports

```sh
cargo run --example compare -- before/ after/ > changes.tsv
```

The [comparison](examples/compare.rs) joins both `entries.tsv` files by guest address. Use the same image and load address. It prints counts to stderr and writes one row per status change to stdout. `absent` means discovery missed the address entirely. `skipped` means it found a candidate but couldn't translate it. `emitted` means the linked function needs no host calls. `external` requires `Host` only. `bridged` requires `WordHost`, even when the function also needs `Host`. These statuses include transitive dependencies. They say nothing about compilation or replay. Add `--details` before the two directories to include entries whose status stayed the same but whose name or first skip reason changed. Those counts stay separate from status changes. The command doesn't compare function bodies.

For repeated runs, add `--fail-on-loss`. The command writes the full comparison and exits with an error if any previously standalone address disappears, needs a host or becomes skipped. New standalone addresses can't offset a loss.

### Target profiles

```sh
cargo run --release -- binary app.exe --profile examples/x86.toml
```

[The example](examples/x86.toml) lists the defaults. Omit any section or field to inherit it. Unknown keys fail. The [library](src/binary/profile.rs) accepts `Profile::from_toml(text)?` and `translate_with_profile(bytes, &profile)`.

| Setting | Meaning |
|---|---|
| `target.architecture`, `bits` | Only `"x86"` and `32` are supported by this frontend. |
| `abi` | `"auto"` follows the cleanup on each return. `"cdecl"` rejects callee cleanup. Neither infers a full source signature. |
| `result` | `"eax"` or `"eax-edx"`. The latter also keeps EDX on standalone entries. Tuples follow register order, with EAX first. |
| `direction` | `"forward"`, `"backward"` or `"unknown"` on entry. `cld` and `std` set it on each path. |
| `target.x87.precision` | `"extended"`, `"double"`, `"single"` or `"unknown"`. |
| `target.x87` and `target.sse` | `rounding` accepts `"nearest-even"`, `"up"`, `"down"`, `"toward-zero"` or `"unknown"`. `exceptions` accepts `"masked"`, `"unmasked"` or `"unknown"`. |
| `target.sse` | `flush_to_zero` and `denormals_are_zero` are booleans. |
| `analysis.max_leaf_instructions` | Retry missing flags, XMM words or x87 comparisons by inlining linked straight-line helpers. Defaults to 64 instructions including the return. Zero disables this retry. |
| `analysis.xmm_inputs` | Allow incoming XMM lanes as Rust arguments. On by default. Disable for callers that supply only integer registers. |
| `analysis.segment_inputs` | Allow FS and GS bases as Rust arguments. On by default. Disable if the caller can't supply them. |
| `target.preserve_host_ebp` | Require the guest host to verify EBP is unchanged on return. Off by default. Applies only to guest bridges. |
| `analysis.branch_joins` | [Share code after branches](#control-flow) and count flat continuations separately from nesting. On by default. |
| `analysis.nested_joins` | Follow nested conditions when looking for a shared tail. Requires `branch_joins`. On by default. |
| `analysis.shared_loop_exits` | Retry unresolved cycles using control flow to distinguish the loop body from its exits. On by default. |
| `analysis.learned_islands` | Group related [workspace components](#splitting-the-output) and write `islands.tsv`. On by default. |
| `analysis.jump_tables` | Lift [bounded jump tables](#jump-tables) into Rust. On by default. |
| `analysis.stack_helpers` | Inline [frame helpers and stack probes](#image-and-calling-constraints) at direct calls. On by default. |
| `analysis.structural_recovery` | `--recover-structure` enables [shared guest views and typed handles](#structural-recovery). On for workspace exports without a profile. Off by default in profiles and on stdout. |
| `analysis.learned_cleanup` | `--learned-cleanup` enables [checked vector expressions](#learned-cleanup). On for workspace exports without a profile. Off by default in profiles and on stdout. |
| `analysis.learned_reconstruction` | `--learned-reconstruction` enables [experimental x87 signature recovery](#learned-reconstruction). Off by default. |
| `analysis.frame_blocks` | `--frame-blocks` also exports [continuations](#candidates) with a known stack depth. Off by default. |
| `analysis.block_loops` | `--block-loops` emits [a loop over basic blocks](#control-flow) when no structured form is found, or when that form repeats too much code. Off by default. |
| `analysis.stack_results` | `--stack-results` exports code that starts inside a frame and [returns ESP](#candidates). Off by default. |
| `analysis.partial_cleanup` | `--partial-cleanup` bridges a callee using its known returns when it also has [an unknown exit](#guest-calls). If it has no return at all, each call shows its own cleanup. Off by default. |
| `analysis.access_sites` | `--sites` writes `region_sites.tsv`, one row per guest memory access. It lifts each function a second time. Off by default. |
| `analysis.replay_text` | `--replay-text` [runs the written Rust](#replaying-the-written-text) against the lifted functions and writes `text_replay.tsv`. Off by default. |
| `analysis.drop_results` | `--drop-results` removes returned registers and XMM lanes that no caller reads. A function reached through a host call or from skipped code keeps all of them, and so does one whose address occurs anywhere in the image, since a call by address can read any register. Off by default. |
| `analysis.early_exits` | `--early-exits` [breaks out of nested values and loops](#control-flow) early. Off by default. |
| `analysis.name_by_rule` | `--name-by-rule` [names more locals](#project-layout) after globals, offsets, saved registers and counters. Off by default. |
| `analysis.runtime_stack_checks` | Allow [checked returns](#image-and-calling-constraints) when a call or reload obscures a saved frame. On by default. |
| `analysis.bridge_calls` | Retry blocked callers through [guest calls](#guest-calls). Off by default. |
| `analysis.multi_call_cleanup` | In host mode with `auto` ABI, use `"paths"` for return equations, `"pushes"` to also try argument groups (default), or `"off"` for single-site inference only. |
| `analysis.callback_immediates` | Follow possible callback addresses passed at decoded calls. Off by default. |
| `analysis.isolated_pointers` | Consider isolated aligned data pointers with additional boundary evidence. Off by default. |
| `analysis.exclude_instruction_interiors` | Skip data-only starts inside instructions reached from image seeds or direct call targets. Off by default. |
| `analysis` | `max_call_depth` counts direct call edges. `max_branch_depth` limits nested blocks (0–32). `max_expanded_instructions` counts instructions including duplicated tails (1–65,536). `max_function_lines` (30,000) is the length at which `oxidise check` refuses an exported function. |

These are entry assumptions. Non-default floating-point modes skip arithmetic that would require emulation. Independent integer code and supported exact moves can still translate. The optional `--controls` report lists decoded mode writes by address, even past an earlier blocker. A control word read from memory can change at runtime. `fldcw` and `ldmxcsr` pass the value to the [Machine](src/ir/machine.rs), which must return an error if it selects another mode. The lifter stops at other unsupported state changes instead of assuming the entry mode still holds.

### Candidates

[Discovery](src/binary/discover.rs) starts at the entry point, available function symbols and runs of code pointers. It follows branches and direct calls even through functions the lifter skips. Candidate boundaries are estimates. [Images](src/binary/image.rs) use file-backed bytes at link-time addresses. There's no loader or relocation pass.

Pass `--entries FILE` for starts you already know. Each line begins with a hexadecimal address; later tab-separated columns are ignored. An address outside file-backed code is an error. These starts count as image seeds in the reports.

In `candidates.tsv`, `image_seed` marks starts supplied by the image or `--entries`. `data_slot` and `call_site` give the lowest addresses of a qualifying pointer and a direct call, when present. `inside_instructions` lists decoded instructions that span the start. Check entries found only through data first. On x86, starting a byte late can drop an instruction prefix and change the operation. Overlapping instructions can also be deliberate, so discovery keeps both decodes.

Some known starts are in the middle of a function. They pop registers they never pushed, or test flags set earlier. With `--stack-results`, these return every register they change, then ESP after the `ret`. The order is in `extra_registers`, with `esp` last. `eflags` is an extra argument when the first test needs it. Call them only with the live stack and registers of the function around them. Nothing checks the final ESP, so an indirect call needs its own evidence for its cleanup. Linked Rust never calls these directly.

The [optional discovery pass](src/binary/discover/callbacks.rs) runs once after the ordinary walk. Both options require a valid first instruction in executable bytes that doesn't overlap known code. They reject leading zeroes, NOPs and breakpoints. New functions can lead to direct callees, but cannot seed more callback scans.

- `callback_immediates` looks for a pushed address followed by up to seven more pushes and a call. It also recognises an immediate loaded into a register immediately pushed or called. `callback_site` records the first address of the push or load that proposed the entry.
- `isolated_pointers` looks for single aligned words in data. `data_slot` records the first matching slot.

Both accept a section start or a start immediately after a NOP, INT3 or near RET byte. A data pointer inside a section also needs two consecutive NOPs or INT3s, or a conventional EBP prologue. A constant can meet these conditions by accident. Keep these candidates separate when measuring coverage.

[Boundary detection](src/binary/discover/boundary.rs) walks the decoded control flow twice. In `boundaries.tsv`, `image_kind` starts with addresses supplied by the image. `kind` also follows direct call targets from disconnected code, such as callbacks. The remaining columns give the lowest instruction address supporting each observation in that combined walk. Use `Translation::boundary(entry)` to read it from Rust.

| Kind, in priority order | Evidence |
|---|---|
| `image_seed`, `direct_call` | The image supplies this start or a reached instruction calls it. A call to the next instruction counts as fallthrough. |
| `switch_case`, `branch_target`, `fallthrough` | A checked jump table, branch or preceding instruction reaches this address. It may be a block in another function. |
| `instruction_interior` | A reached instruction spans the address. |
| `unanchored_call` | Discovery saw a call elsewhere, outside this walk. |
| `callback`, `isolated_pointer` | An optional discovery rule proposed this start. Callback evidence takes priority when both apply. |
| `data_overlap`, `data_only` | A data pointer remains. In the first case another speculative decode spans the address. |

[Coverage](src/binary/coverage.rs) counts each candidate once. Each row partitions candidates into `emitted`, `bridged`, `skipped` and `external` using the same definitions as `entries.tsv`. With `--frame-blocks`, `frame_block` is a separate status in both reports. In `coverage.tsv`, `image` includes image seeds and direct calls reached from those seeds. `disconnected` counts direct calls reached only after adding the other call targets. An image-reachable block or overlapping instruction takes precedence over such a call. `control_flow` groups switch cases, branches and fallthroughs. The other tiers keep their names from the table. Each tier describes how the decoder reached the address.

`frame_blocks.tsv` lists each recovered block, its owner, stack depth in bytes, host requirement and Rust symbol. The [stack walk](src/binary/calls/depths.rs) starts at image seeds and direct calls. For a block reached through ordinary branches or fallthroughs, the paths must agree on the owner and depth. The lifter retries the block starting at `return_slot - depth_bytes` and checks every return against the owner's slot. Pass the address of that slot and the live registers and memory at the block, including saved values. A block is never a direct-call target in the recovered graph. Unresolved jumps stop the walk. This checks stack balance on the recovered paths, not reachability from arbitrary machine state.

`coverage_blockers.tsv` groups skips by the caller's tier, immediate failure and underlying failure. Only the first failed dependency appears. Other callees may still block translation after a fix. Use `Translation::coverage_report()` and `coverage_blocker_report()` to get the same tables in memory.

With `exclude_instruction_interiors = true`, only `instruction_interior` entries without a direct call in the raw evidence are skipped. Both reports retain those addresses. The filter can discard working translations, so the benchmark leaves it off.

### Image and calling constraints

The [x86 lift](src/binary/lift.rs) assumes flat, little-endian 32-bit memory and intact return addresses. It tracks integer registers, partial writes and supported flag conditions. ESP must balance at each function return. The [stack checker](src/ir/stack.rs) can cancel a variable adjustment when the same value is added back. Loading it twice from the same address doesn't establish equality. The result includes EAX and preserves ordered data reads, writes and faults. Fetching the saved address on return and final flags are outside the model.

The 32-bit `PUSHAD` saves all eight registers, including the original ESP. `POPAD` reads seven words in reverse order, skipping the saved ESP without touching memory. Reads and writes remain visible to the memory implementation, including faults.

For a 32-bit `pop` into memory, the lifter reads the old top of the stack and computes the destination with the advanced ESP. The store can fault even when both addresses are the same.

Some compilers call a helper to set up or tear down a frame. The helper moves its own return address, so it has no fixed stack delta. The [lifter](src/binary/lift/stack_helper.rs) follows the load back to the slot written by `call` and emits the helper's instructions inside the caller. A [stack probe](src/binary/lift/probe.rs) also needs a known allocation size. The decoded loop supplies the page stride. Each executed instruction counts against the expansion budget, including repeated page touches.

Both paths keep the actual memory accesses. If the moved address differs from the continuation, the caller stops with `TargetError` before it resumes. This sets `checks_target`, just like a [jump table](#jump-tables). If an entry reaches a shared teardown without an established frame, host mode can retry through the usual [guest call](#guest-calls) checks.

An aligned frame can save the original ESP in EBX, EBP, ESI or EDI. A call may change that register. The lifter follows its corresponding result across calls and loop back edges, including through compact return tuples. The [stack checker](src/ir/stack.rs) tracks fixed stack slots, drops overwritten saves and keeps only facts shared by both arms of a join. After dynamic alignment, a spill can cross a branch if both arms agree on the base, displacement and saved value. A write through another pointer might alias that spill, so the match only suggests a runtime check. The Rust still uses the actual register or loaded word. At return it compares ESP with the entry ESP. A mismatch gives `FrameError { expected, actual }`. Earlier accesses can fault and earlier writes remain visible. A known imbalance or a missing original frame still blocks translation.

With `checks_frame = true` in `entries.tsv`, the memory error type must implement `From<FrameError>`. The generated hooks preserve the error as `HookError::Frame`. The unit error type discards the details. Set `analysis.runtime_stack_checks` to false for static checks only.

An explicit FS or GS memory operand takes `fs_base` or `gs_base` as a byte address. These occupy input slots 40 and 41 after the XMM lanes. Only live arguments appear in Rust. Supply the guest thread's bases and keep them stable across calls. They wrap with the offset at 32 bits. `lea` uses only the offset. Segment limits, selector changes, segmented import slots and string overrides are unsupported.

[Direct calls](src/binary/calls.rs) become ordinary Rust calls when the entire chain can be lifted. The caller writes the continuation address to guest memory before entering the callee. Every return path must agree on how many argument bytes `ret` pops. Caller cleanup remains in the caller.

If a caller consumes a changed register, the callee returns a tuple with EAX first. This propagates through nested calls. The report lists the maximum call depth, direct targets in source order and extra registers in tuple order. The library exposes the latter as `Translation::extra_registers`.

[32-bit division](src/binary/lift/divide.rs) uses EDX:EAX as the dividend. `div` and `idiv` return the quotient in EAX and remainder in EDX. A memory fault comes first. A zero divisor or overflowing quotient stops execution before either register changes. The flags become unknown.

[Unlocked exchanges](src/binary/lift/instructions.rs) capture the effective address before updating registers. A failed `cmpxchg` still writes back the old destination. `xadd` returns the old destination through its source operand. Locked forms remain unsupported. Cache prefetch hints produce no guest data accesses. `inc` and `dec` preserve a known carry.

[Carry and shifts](src/binary/lift/carry.rs) covers `adc`, `sbb`, single-step `rcl` and `rcr`, and double shifts (`shld` and `shrd`). Memory destinations preserve the read and write as separate fault points, even when the effective count is zero. Reading a flag with no known definition blocks translation.

[Loops](src/binary/lift/loops.rs) can have forward branches, early returns and several jumps back to one header. At a join, a register counts as overwritten only if every path wrote it. Conditional jumps, `jmp`, `loop`, `loope`, `loopne` and `jecxz` can form back edges. A jump straight to the test can skip the first iteration. A backward jump to a straight-line return sequence is an exit. Loop discovery resolves a direct call's stack cleanup even if another branch skips the call and reaches the next iteration first. Constant `lea esp, [esp + offset]` adjustments count towards the stack balance. Stack offsets must agree at joins and balance on every back edge. Defined scalar XMM lanes can pass between iterations. [Balanced headers](tests/binary/loop_flow.rs) can share one Rust loop. Two use a Boolean to pick where to resume. More use a numeric index. The selector uses a balanced tree when several headers share a loop. If the address range leaves a cycle unresolved, the lifter checks which reachable instructions can get back to the header. That includes out-of-line loop arms and excludes shared cleanup blocks. When expansion or nesting exhausts its budget, the lifter tries a [shared loop tail](tests/binary/flow_recovery.rs) with the same limits. Each incoming path must agree on ESP. An unresolved stack adjustment takes priority over this retry. Unsupported edges and conflicting stack offsets can still block translation.

A [guarded jump table or repeated transfer inside a loop](tests/binary/flow_recovery.rs) can rejoin the outer loop. Each repeated transfer needs a known direction and balanced stack at its resume point. Switch dispatch checks the live table target before executing the case.

Single-step `lods` updates the accumulator and source index. `movs` and `stos` work in either known direction, with or without `rep`. If a callee returns with different directions on different paths, a subsequent string operation needs an explicit direction. Repeated copies read and write one element at a time, so overlapping ranges and faults keep their original order. [Comparisons and scans](src/binary/lift/compare.rs) handle `cmps` and `scas` for bytes, words and dwords. With `repe` or `repne`, a zero count leaves the flags untouched. Otherwise the final comparison supplies them.

[Scalar SSE](src/binary/lift/scalar.rs) tracks single-precision loads, stores, arithmetic, square root, signed integer conversion and comparisons. Arithmetic quiets the first NaN input or returns the negative indefinite NaN for invalid numeric operations. Scalar min and max keep the second operand on ties and unordered inputs. The return projection excludes XMM registers. With exceptions masked, `cvttss2si` (`F32TruncToI32`) rounds toward zero and returns `i32::MIN` for NaN, infinity and out-of-range results.

Legacy `cmpss` and `cmpps` select one of eight predicates with the low three immediate bits. Each result is all ones or zero. `cmpss` preserves the three high words. `cmpps` compares all four lanes. Both preserve integer flags and require masked exceptions with denormals treated as numbers. `movmskps` packs the four sign bits into bits 0–3, low lane first.

[Packed SSE](src/binary/lift/packed.rs) tracks four lanes per XMM register. Moves, shuffles, unpacking, bitwise operations, arithmetic, min, max and square root preserve lane order and rounding. A scalar memory load clears the high lanes. A scalar register move preserves them. Each incoming lane used by the function becomes a `u32` argument carrying the original float bits. In `used_inputs`, slots 0–7 are the integer registers and `8 + 4 * register + lane` identifies an XMM word, low word first. For example, `xmm7_0` is slot 36. Linked callers forward only the required lanes. With `xmm_inputs` enabled, a [linked call](src/binary/lift/xmm_input.rs) preserves words that its body and nested callees leave untouched on every path. If the caller needs a computed word, [leaf recovery](src/binary/lift/float_call.rs) can replay the helper in the caller, including the return-address store and any memory faults. Imports, host calls and unresolved control flow invalidate all lanes. A loop carries only words preserved on every back edge. A store needs every lane it writes. [Examples and fault tests](tests/binary/packed.rs).

[x87](src/binary/lift/x87.rs) starts with an empty stack. If the instructions read or leave up to two values, they become inputs or results of the function. Values can stay live across linked calls and around loops if every edge has the same depth. The lifter can [inline short direct helpers](src/binary/lift/float_call.rs) that read or return temporary x87 values. A branching helper must consume the live stack, restore ESP on every path and use a plain return. The continuation runs once after the join. Arithmetic requires masked exceptions, extended precision and round-to-nearest-even. Constant loads such as `fldpi` are exact 80-bit values. `fldcw` hands its value to the host, which must reject a mode other than the profile's. `fnstsw` after an instruction that generated code doesn't model reads the host's status word. After a call, where a comparison in generated code may have set the bits, it stays unsupported. `fnsave` and `frstor` are host calls too and need an empty stack. If a caller tests the flags that a short leaf helper leaves, the lifter follows the helper on the caller's path.

[MMX](src/binary/lift/mmx.rs) registers hold two 32-bit halves each. A function can use them between its own entry and `emms`. If MMX state could reach a return, an x87 instruction or a call to code that might notice it, the function is refused. A callee is safe if every instruction it can reach is known and none touches x87 or MMX. Unpacking into an undefined register is accepted when the next use of the result shifts the old fields out.

[Locked operations](src/binary/lift/processor.rs), including `xchg` with memory, make one call to `Memory::atomic` per instruction. Its default does a read, then a write. Override it if other threads share the memory. Functions marked `uses_machine` also need the [Machine](src/ir/machine.rs) trait. It supplies `rdtsc`, `int3`, `int`, `cpuid`, `cli`, `sti`, `wbinvd`, `sgdt`, `pushfd`, `popfd`, port access, MXCSR, the x87 control word, the SSE reciprocal approximations, functions such as `fsin` and `fpatan`, and the status word bits that generated code doesn't track. An `int3` with no decoded code after it passes the next address to the host.

[Extended](src/ir/extended.rs) keeps a 64-bit significand and a 15-bit exponent. Binary32, binary64 and signed 16-, 32- and 64-bit integer loads widen exactly. `FIADD`, `FIMUL`, `FISUB`, `FISUBR`, `FIDIV` and `FIDIVR` read signed 16- or 32-bit operands at their original width. They widen the operand directly to extended precision before arithmetic. A [64-bit memory operand](tests/binary/double.rs) uses one `WideMemory` operation, including at unaligned addresses. Add, subtract, multiply, divide and square root round each result to extended precision. Invalid numeric operations yield the negative indefinite NaN. NaNs propagate by quiet bit, then payload, then destination priority. Comparisons feed integer flags directly or go through `fnstsw ax` and `sahf` or a supported `test ah`.

`fst` rounds the stored copy to binary32 or binary64. The original stays on the stack. For example, adding one to 2⁵³, storing and subtracting 2⁵³ still gives one. `fist` and `fistp` store signed integers using nearest-even rounding or truncation under the selected mode. `fistp` also supports 64-bit destinations. `fisttp` always truncates. Invalid conversions produce the signed minimum for that width.

By default, undeclared indirect calls, missing targets and recursion skip the caller. So do other cycles, uses of unknown flags (including across calls) and unsupported instructions. Direct chains can span 24 edges. The first walk uses up to 24 nesting levels and 2,048 expanded instructions per function. For a cycle, exhausted instruction or nesting budget, or unknown XMM input, the lifter can retry up to the profile limits (32 levels and 8,192 instructions by default). Smaller configured limits apply on both walks. A successful short walk keeps its original limits during relinking. The report includes the address and decoded instruction where lifting stopped when available. See [executable examples](tests/binary.rs).

The emitted Rust compiles as a library. To run it, pass the registers it uses and supply a read closure or implement the emitted `Memory` trait for guest memory. Functions marked `uses_wide_memory` also need `WideMemory`, even for reads. The command doesn't execute the image or supply its external APIs.

### Jump tables

[Discovery](src/binary/calls/switch.rs) looks for an unsigned bound followed by an indexed jump. For example, these four slots can point to fewer than four distinct blocks.

```asm
cmp ecx, 3
ja  default
jmp dword ptr [ecx*4 + table]
```

`jae` gives an exclusive bound. The index can pass through a byte map. Independent instructions around the guard keep their original order, including supported SSE moves, scalar arithmetic and pops into non-stack registers. An instruction that overwrites the selector invalidates the bound. So does changing flags before the conditional jump. A path that bypasses the comparison gets no bound. Each slot costs one unit of the instruction budget.

When the check and the jump are further apart, [a second pass](src/binary/calls/bounds.rs) follows every path from the function entry and keeps the set of values each register can hold, up to 1,024. It resolves the jump only if all paths leave the full 32-bit index in such a set. The shapes it adds:

| Shape | What bounds the index |
| --- | --- |
| `lea`, `add`, `sub`, `inc` or `dec` before or after the compare | The constant is applied to every value. A slot before the table has to be valid too. |
| A byte map read into another register, with `movzx` or `xor` and an 8-bit `mov` | Every byte the index can reach is read from the image. |
| `ja`, `jae`, `jb`, `jbe`, `je` or `jne` in an earlier block | Each edge keeps the values that can take it. Where paths meet, the sets are joined. One path without a bound is enough to refuse. |
| `and reg, 2^n - 1` in an earlier block | The mask gives 0 to 2^n - 1. |
| A compare of the low byte or word | It bounds registers that hold a zero extension of the same bits. A plain copy still has unknown high bits. |

This pass reads tables and byte maps only from sections that are not writable. Each destination must be in the section of the jump, at or after the function entry, with no other known function start in between. Known starts are the addresses the image names and the targets of direct calls. A function that is only reached through a pointer is not among them. A call discards all bounds. The pass gives up on an indirect jump that it cannot resolve in the same function, except a tail jump through a fixed slot or field. It does not follow values through memory, or use signed compares or a lower bound that comes before the upper one. A proven table counts as evidence for stack cleanup.

A masked index needs an executable destination in every slot up to the mask. For a signed or unsigned byte or word selector, an index rebased by `lea`, `sub` or `dec`, or a jump at function entry, the decoder can instead collect up to 256 slots. Null holes add no destination. The first other non-code pointer stops the scan. A negative signed index can read a slot before the table. If its destination isn't in the collected set, the call returns `TargetError`. These partial tables never establish a callee's stack cleanup.

[Generated Rust](src/binary/lift/dispatch.rs) reads the live target once. It can follow any case found in the image for this table, even if a slot changed. An unknown destination returns `TargetError` before any case runs. A taken default branch skips the table read. Large tables split into balanced groups. Case blocks don't become function candidates just because a table points at them.

With `checks_target = true`, pass a `Memory` implementation whose error type implements `From<TargetError>`. Hooks expose `HookError::Target`. The [tests](tests/binary/jump_table.rs) exercise changed slots, aliases, failed reads and linked callers.

### Replay limits

The [XBE results](README.md#how-much-gets-through) use a separate reference interpreter and synthetic memory. Each of the first 48 inputs per entry gets up to 1,024 instructions, 256 data accesses, 32 stack frames and 64 iterations per repeated string instruction. The interpreter checks every return address. It requires the stack pointer at each return to match the one at entry, except at identified helper returns that move the address. It still checks the enclosing function's stack. The return instruction's own stack read is outside the data trace. For Halo 2 the reference decodes `_ftol2` from the image. The interpreter's built-in shortcut omits its stack accesses.

If no input completes, the harness retries with direct decoding where the reference lifter has no instruction. It then tries up to 8,192 instructions, 1,024 accesses and 1,024 repetitions. It repeats these passes with small integer arguments and memory contents if needed.

Longer traces get up to 65,536 instructions and 16,384 accesses. The harness tries seven of the original inputs, then file-backed memory outside the synthetic stack, then a calendar record for 19 January 2038 at 03:14:07 UTC as the first argument. The extended and long passes stop at the first complete input. These inputs are specific to the benchmark.

The main table includes 19 entries with relocated returns. Eighteen complete within those limits. Halo 2 at `0x00210280` needs the higher repetition limit below. Its full trace and all 2,172 fault prefixes match.

Fifteen more entries complete with up to 2 million instructions, 500,000 data accesses and file-backed memory outside the synthetic stack and input buffers. Eight use the usual long-trace repetition limit and seven use a limit of 65,536. These runs check the complete trace and inject faults at powers of two and at the final access.

Six Burnout 3 routines complete with dedicated inputs. A one-item list, aligned buffers, a record matching the requested category and an empty circular list match 587, 453, 1,019 and 21 fault prefixes respectively. A three-item free list and a self-linked sentinel cover another 292 and 25 fault prefixes.

A separate pass tries 112 inputs per standalone entry marked `checks_target`, using file-backed table data and small integer indices. It counts only completed calls that take an indirect jump or switch, with at most 1,024 data accesses. It checks every fault prefix again. A default branch alone cannot pass this check. One Halo 2 entry only completes on this pass. All 22 extra returns are separate from the main counts.

Explicit reads of the saved return address count as data accesses. Writes to that slot remain excluded. FS inputs use four synthetic bases, including zero and one near the end of the address space.

Only completed reference returns count in the main table. A separate check runs the first set of inputs against standalone functions that can divide. When the interpreter signals a divide fault, Rust must return an error with the same memory trace and final bytes. This check also injects faults at earlier memory accesses. The harness discards the specific error code. [Synthetic tests](tests/binary/divide.rs) distinguish a zero divisor from quotient overflow.

Unsupported instructions, indirect transfers and exceeded limits can leave an input unchecked. For each completed run, the generated Rust must match EAX, ordered accesses and final bytes. Failing each access in turn must produce the same trace up to the fault and preserve only earlier writes. This checks standalone functions on those inputs. It doesn't test host implementations or boot a game.

### Editable stubs

```sh
oxidise binary app.exe --stubs --out app-rust
```

`--stubs` is shorthand for `--bridge-calls --hooks` on a workspace export.
Add `--externals api.toml` for signatures you know. With surviving host calls,
the workspace includes [STUBS.md](src/binary/externals/STUBS.md), `stubs.tsv`
and `crates/runtime/src/stubs/`. The standalone `--stdout` path has no sidecar files.

The TSV lists one endpoint per declared import in use, direct guest target,
or surviving indirect site and cleanup pair. Join `callers` with `index.tsv`
by address. The index is an export snapshot. For a call through a pointer,
`slot` records a known absolute operand and `label` may include a PE import
name or ordinal. These hints never supply a signature. A site may dispatch to
many targets. Inspect the actual target before acting.

Use `Hooks` to run the endpoints. Explicit bindings and fallbacks take priority.
An untouched stub declines the call with `Ok(None)`. The host reports the
missing call. Return `Ok(Some(value))` to handle a case or propagate a memory
error. Guest results still pass through the register and continuation checks.
Functions skipped during lifting stay in `entries.tsv`. Stubs do not count as
translated functions or supply missing services.

### Guest calls

Pass `--bridge-calls` or set the profile option below. Add `--hooks` to generate a registry for the guest addresses. You can combine it with typed imports.

```toml
[analysis]
bridge_calls = true
```

[Resolve complete functions first](src/binary/calls.rs), then retry blocked callers. A direct guest target needs a reachable return, consistent `ret` cleanup and no unknown exit within the analysis budget. For [guarded jump tables](src/binary/calls/switch.rs), analysis checks the default and every indexed case against the file image. These case addresses stay out of the function list. The host still checks the actual return. With `--partial-cleanup`, a tail jump or breakpoint no longer rules out the bridge. The remaining returns must still agree, and a jump table counts only cases between the function and its table.

For `call r/m32`, declared imports take priority. Otherwise Rust evaluates the target before pushing the continuation and passes the target to the host. A zero cleanup is tried first. In `auto` mode, a fixed stack deficit at a return, loop join or back edge can determine the cleanup for one unresolved indirect call. The lifter retries the whole function and checks the stack on every path. The host must verify the inferred cleanup on each call. The full signature remains unknown.

A direct call through a [forwarding stub](tests/binary/thunks.rs) pushes the continuation **before** reading the destination. The stub sees the callee's ESP. The lifter preserves a receiver load, a constant adjustment or pointer lookup, and a write back to the same stack argument when present. It can follow one direct jump to the final indirect transfer. The caller supplies the stack evidence and the host checks the original return. A direct call found inside a private switch case can use a host contract if its target passes the same return analysis.

When several calls share a deficit, each concrete return gives an equation. If one path needs `a + b = 12` and another needs `a = 4`, the [solver](src/binary/calls/equations.rs) can assign 4 and 8 bytes. It requires a unique nonnegative whole-byte solution within the x86 return range. It bounds work at 32 sites, 256 paths and 4,096 call occurrences. A loop exit can contribute an equation if no unresolved cleanup crosses a back edge. The lifter retries with the inferred sizes and checks stack balance again.

With `multi_call_cleanup = "pushes"`, an underdetermined system can also use separate groups of pushes. The proposed sizes must satisfy every return equation. The lifter can subtract leading register saves matched to reverse-order pops in a straight-line sequence. A group may be empty for a register-based indirect memory call immediately after setting ECX if other groups account for the cleanup on that path. This is a calling convention hypothesis. The [host](src/ir/host.rs) must reject any actual return that violates the contract.

If those equations still disagree, the lifter counts each group again. This time it carries pushes over block boundaries, leaves out arguments that a later direct call removes, and treats an `add esp` shared by several calls as the caller's own clean-up. Every unresolved call on the path needs a known group, otherwise nothing is proposed. The host still checks each cleanup against the real ESP at the return. A path also ends at a linked call to a function that never returns.

`cleanup.tsv` records `zero` for the default, `return` or `loop` for one site, `paths` for a joint solution and `pushes` when push groups were needed. The [tests](tests/binary/bridge.rs) check argument order, separate cleanup sizes, early returns and faults.

A recursive call, a call over the configured depth limit or a call with an unavailable XMM argument can go to the host even when other calls to the same address link to Rust. Check `bridges.tsv` for the reason. The caller sends the XMM words it knows, and its own incoming ones if the target reads them or if the answer is used after the return. A linked callee returns the XMM words its callers read.

A `jmp r/m32` without a recovered table hands the rest of the function to the host as a tail transfer. It gets the whole register state, not a new continuation.

`entries.tsv` marks callers that need a guest implementation as `bridged`, including indirect dependencies through other Rust functions. A new caller can require more register results from an existing function. Check `extra_registers` when switching profiles.

[Implement WordHost](tests/binary/bridge.rs) on the same memory as the caller. Run the guest function or a replacement, or return an error. The caller has already written the continuation. There is no default result.

| On entry to `dispatch_words` | Meaning |
|---|---|
| `target` | Guest entry address |
| `arguments[0..8]` | EAX, ECX, EDX, EBX, ESP after the push, EBP, ESI, EDI |
| `arguments[8..10]` | Expected continuation and callee cleanup in bytes |
| `arguments[10]`, when present | Register preservation mask. Bit 5 requires unchanged EBP. Reject any violation. |
| `arguments[11]`, when present | Address of the indirect call instruction. Resolve the actual target or fail. |
| `Ok([..])` | EAX, ECX, EDX, EBX, EBP, ESI, EDI after the return |

More than twelve arguments carry floating-point state. Arguments 10 and 11 are then zero if they don't apply. Bind these calls with `Hooks::bind_guest_state`, which receives a `GuestState`. Other handlers return `HookError::UnhandledState`.

| Argument | Meaning |
|---|---|
| `[12]` | Live x87 values on entry (bits 0 to 7) and on return (8 to 15). Bit 16 marks XMM words and bit 17 a tail transfer. |
| `[13]` | Address of the return address that ends the transfer |
| Next 3 per x87 value | From ST(0) down: significand low, significand high, sign and exponent |
| Next 33 with bit 16 | A mask of the XMM words the caller passes, then XMM0 to XMM7, low word first. Fail if the target reads a word outside the mask. |

The results add the x87 values left on the stack, then all 32 XMM words. They replace every XMM word of the caller. If the target leaves a word alone, answer with the word that came in. The caller passes each word whose value it holds, its own incoming ones included, or else never uses the answer for it. So a word outside the mask is unknown to the callee, and its answer counts only if the target wrote it. A tail transfer has continuation 0 and cleanup 0xffff, and ESP is the stack pointer at the jump. Run until the function returns through argument 13.

The host must reject a different continuation, a final ESP other than `input_esp + 4 + cleanup` modulo 2³², backward direction, an unbalanced x87 stack or incompatible floating-point controls. The generated caller trusts the host. With `--hooks`, handlers replace a call at a fixed cleanup size. They return seven registers. The adapter checks the saved continuation after the handler succeeds and the caller advances ESP. It does not emulate a service or execute a guest routine.

```rust
let mut host = Hooks::new(memory);
host.bind_guest(target, 4, |memory, call| {
    let output = call.argument(memory, 0)?;
    memory.write(output, 4, 42)?;
    Ok(call.returning(0))
});
```

Run [the guest example](examples/hooks/guest.sh) with Rust, clang and lld-link. The [handler](examples/hooks/guest.rs) uses the same host for a missing call, a fallback and a replacement.

* Bind the actual guest target. For indirect calls, `call.site` identifies where the target was selected. `call.argument(memory, 0)` reads the word at ESP + 4. Register arguments are in `call.registers`. Cleanup is in bytes and does not imply an argument count.
* `returning` changes EAX and preserves the other registers. Return a modified `GuestRegisters` for other results. The adapter rejects a mismatched cleanup before calling the handler, checks required EBP preservation and propagates memory and handler errors.
* An unbound target logs the raw dispatch words and returns `HookError::MissingGuest`. `host.fallback_guest(target, 4, error_code)` opts that address into a logged EAX result without writing any output buffers. Neither path guesses stack arguments. Rebind to replace it, or use `host.unbind_guest(target)` to reveal the configured fallback or missing-call error. `Hooks::with_log(memory, writer)` redirects both logs.

`bridge_targets.tsv` counts each entry once, even if several paths reach the same target. `sole_dependency_for` includes transitive callers and excludes entries with another host call target. It measures the current graph. Translating a missing body may expose further dependencies.

### External calls

Declare only signatures you know. For a PE32 import, match the DLL name ignoring case and the symbol exactly, including decoration. An ordinal uses `"#42"`. For any supported image you can replace both keys with `slot = 0x402050`, the absolute address of the function pointer.

```toml
[[external]]
name = "query"
library = "example.dll"
symbol = "_Query@8"
abi = "stdcall"
args = ["u32", "i32"]
result = "i32"
```

For `oxidise clean --owners DIR`, put the declarations in `DIR/externals.toml`.
Use `entry = 0x401040` in place of `slot` for a function in file-backed code.
`library` and `symbol` are optional labels for an entry. Declare its effects
on program memory with `effects = "none"` or `effects = "memory"`. The clean
export refuses callers of entries with memory effects. With `effects = "none"`,
any `ptr` argument requires `pointer_args = "opaque"`. Only use that setting
for values such as handles that the callee never dereferences. The clean
export refuses an owned object, local, or global address in such an argument.

A fixed `slot` or an entry without memory effects becomes a method of the
`Kernel` trait. Direct calls, tail jumps and indirect transfers with a proven
target use the declared ABI. Arguments and results are `u32` words, including
pointers. Replay compares the call and its argument words and supplies the same
simulated result on both sides.

The exporter checks the declared stack cleanup against the image. When the
body lifts, it checks the stack words and register inputs the body consumes,
preservation of EBX, EBP, ESI and EDI, and the result locations. A body declared
with `effects = "none"` that writes outside its private stack is an error.
Unused declared arguments and scratch writes to EDX are reported and allowed.
The clean export writes `externals-check.tsv` with
columns `entry`, `name`, `verdict` and `detail`. An `unverified` row means
the body could not be checked beyond cleanup. That entry and entries with
incompatible result locations block their callers.
The exporter refuses floating-point external signatures.

| Option | What gets emitted |
|---|---|
| Neither | An unresolved call blocks its caller. |
| `--externals api.toml` | `Host::dispatch` with the slot or entry address and argument words. Supply your own implementation. |
| Add `--hooks` | A typed `Hooks` host with one replaceable handler per declaration when the graph uses external calls. |

Use `Externals::from_toml` and `translate_with_externals(bytes, &profile, &externals)` from Rust. Pass `true` to `translation.write_project(dir, true)?` for hooks. For a string, pick `source()` or `source_with_hooks()`.

The [lifter](src/binary/lift.rs) recognises `call [slot]`, direct calls to `jmp [slot]` thunks, and direct transfers to declared entries. It assumes fixed bindings and forward string direction. A call writes the return address, while a tail jump uses the return address already on the stack. The host receives up to 32 argument words and returns one word in EAX. ECX, EDX, flags and XMM values become unavailable. With `cdecl` the caller cleans up. With `stdcall` and `fastcall` the callee cleans up the stack arguments. `fastcall` takes its first two words in ECX and EDX. `u32`, `i32` and `ptr` occupy one word each. `GuestPtr(u32)` is a guest address in the `Hooks` host. Variadic signatures need a different boundary.

Run the [Win32 example](examples/hooks/host.rs) with Rust, clang and lld-link.

```sh
sh examples/hooks/run.sh
```

Each command calls the same generated function, which returns `Query(32, -1) + 1`.

| Input | Result |
|---|---|
| `strict` | `Err(Missing("example.dll!_Query@8"))` |
| `fallback -1` | Logs `missing example.dll!_Query@8 args=[00000020, ffffffff]` and returns `Ok(0)` |
| `reload examples/hooks/fallbacks.txt` | Loads a replacement set of results from disk. On a fresh host, the example returns `Ok(0)`. |
| `bind` | Installs a handler and returns `Ok(32)` |
| `unbind` | Removes the demo handler and explicit fallback, leaving file settings in place |
| `quit` | Exits the demo |

Use `hooks.on_query.unbind()` to remove a handler and `hooks.on_query.fallback = None` to remove the fallback. The host writes missing-call arguments to stderr only when using a fallback. Pass a different writer to `Hooks::with_log(memory, writer)` to redirect or discard them. Logging is best effort. A fallback cannot initialise output buffers, produce resources or guarantee the caller can continue. [Faults and handler errors](tests/externals.rs) always propagate.

### C++ signatures

Got static symbols for your own build? Pass `--signatures symbols.tsv`. Each row holds the entry in hex, the object file, the decorated name and the undecorated signature, separated by tabs. The file is read from the path you give and nothing from it is stored in the tool. Leave the option out and the export is exactly what the tool recovers by itself.

A signature supplies names, interface types and file placement. The [parser](src/signatures/parse.rs) reads the text, and the [contract](src/signatures/contract.rs) turns it into an x86 interface. The code always wins. If the return cleanup, stack reads, incoming registers or x87 result disagree with the symbol, the function keeps the interface the lifter found.

| File | What's in it |
|---|---|
| `conflicts.tsv` | One row per disagreement: the address, the symbol's view, the code's view and a resolution. Whole-program optimisation often moves arguments into registers. When exactly one placement fits, `resolution` names the registers and the function still gets a typed interface. Otherwise it says `unresolved`, and only the name and module are used. |
| `signatures.tsv` | What happened to every row. |
| `renames.tsv` | The original spelling behind each Rust type, module and function. |
| `types.tsv` | Each shared type with its crate, recovered fields and users. |
| `placement.tsv` | The module and subsystem of each function, and what put it there. |
| `layout-conflicts.tsv` | Calls and type uses that point the wrong way between chosen crates. Written with `--layout`. |
| `unplaced.tsv` | Functions without a crate, with the reason and any crates that call them. Written with `--layout`. |

Names follow Rust conventions:

* `c_paint_set` becomes `PaintSet`, a handle holding a guest address. When two types would clash, the prefix letter moves to the end, as in `BoxC` and `BoxS`. An enumeration is an integer newtype. Its variants aren't in the symbols, so none are listed.
* Members go in an `impl` on the class handle, without the class name repeated. A constructor is `new`, or `new_with_...` when overloaded, and takes the address to initialise. A destructor is `dispose`. Operators use the method of the matching trait, such as `eq` or `index`.
* `T const *` and `T const &` arrive as `&T`, other pointers as `&mut T`. These describe the C++ declaration. They don't prove the guest memory is unaliased. `char const *` is a `GuestCStr`, `wchar_t const *` a `GuestWideStr` and `void *` a `GuestPointer`.
* Parameters are named after their type, with a number on repeats. A function name gets its address only when it would collide.

Each lifted body keeps its machine registers and `stack` argument, so replay works as before. The [typed entry point](src/ir/project/typed.rs) next to it writes the arguments and return address into a `Frame`, as a guest caller would, and runs that body. Free functions have theirs in `<module>_api`. 

Crates and modules follow the object files. Object files whose names start with the same word share a subsystem crate, and each class gets a module. A function without a symbol joins the module of its nearest named callers. If it has none, it joins the object file on both sides of it. Whatever is left goes in `unplaced`. `placement.tsv` records the reason for each. Subsystems that call each other in a cycle share the `engine` crate, with a directory each, because Cargo can't build cyclic crates. In large programs that can be most of the code.

To choose the crates yourself, add `--layout modules.tsv`. Its header needs the columns `module` and `crate`. `side` and `folder` are optional and other columns are ignored.

```text
module	crate	side	folder	evidence
canvas	drawing	renderer	surface	docs/plan.md
clock	rules	simulation		docs/plan.md
```

Each crate in the table becomes one package, and code never moves to another crate to break a cycle. A module goes in its folder, or straight in `src` when that is blank. A class without a row goes with its object files if they all share a crate. A function without a symbol joins a crate only when every path to it starts there, or when it sits inside an object file of that crate. Everything else goes in `unplaced`, and `unplaced.tsv` says why.

Dependencies run one way. `simulation` can't use `renderer`, other sides can't use either, and nothing chosen can use `unplaced`. Between crates of one side, the direction with fewer sites loses. Uses that point the wrong way are left out of the manifests and listed in `layout-conflicts.tsv`, so **a workspace with conflicts doesn't build**. Export without `--layout` to type-check the same bodies.

If some functions already have handwritten Rust, list them with `--native native.tsv`. The columns are `entry`, `crate`, `rust_path` and `evidence`, which starts with `proved` or `unproved`. `aliases.tsv` marks a proved one as `alias` and any other as `candidate`. The lifted body is still exported either way.

Every recovered view of one named type is merged into it as offset accessors. If bodies disagree about a field's width, the most common one gets the accessor and the rest stay plain reads and writes.

No symbol reaches a bundled model. Field roles come from a separate recovery without signatures. `--signatures` can't be combined with `--linux-runner`.

### Owner types

Add `--owners DIR` to `--signatures` to name guest objects from your own tables. `owners.tsv` has the columns `type`, `original`, `size`, `crate`, `side` and `source`. `fields.tsv` has `type`, `field`, `offset`, `width`, `rust_type`, `pointee` and `source`. Extra trailing columns are ignored, except two. The `count` column of `fields.tsv` goes with an array whose length the program decides, such as `[Item]`. Its `width` is that of one element, and `count` names what holds the length: a field of the same record, `Owner.field` in another, or `external`. Nothing may follow such an array in its record. The other one is the `storage` column in `owners.tsv`. There, `device` marks a type as the registers of a device. An access to one does something, so it stays a plain read or write and never becomes a field. `owner_sites.tsv` counts those as `device`. In `fields.tsv`, a source that starts with `union:` marks bytes that hold something else for each state of their owner. Any part of them can be read at any width, so accesses there also stay plain and declare no field. The count is `union_range`. An access that covers two or more whole fields and nothing else, such as one 32-bit read of two 16-bit fields, is a packed access. It stays plain, counts as `packed`, and does not stop the narrow accesses from using their fields. Between fields declared from use, the narrow ones must also be used at least as often. An optional `globals.tsv` in the same folder has `address`, `bytes`, `owner`, `field`, `kind`, `stride`, `count`, `rust_type` and `source`. A `pointer` row says what the word at that address points to, and an `array` or `header_array` row says which records start there. Here those rows only name types. The code still reads the original addresses. A field name that starts with `set_` or `read_` would read as a generated accessor, so it gets the prefix `field_`, repeated if the type already has that name. `field-renames.tsv` in the same folder lists each one. A field whose source starts with `override:widen` is read at its original width, and its owner is named after its symbol or original record, never after the package that extends it.

The folder can hold three more optional tables. `arrays.tsv` has `address`, `stride` and `type`. It names the globals that point to an array header, and the size and type of an element. An address made from the `data` pointer of a `DataArray` record there, plus a multiple of the stride, is an element. `ref-groups.tsv` has `type`, `field_offset`, `group` and `seen`: the tag group that the data itself puts at each reference, and how often. `tag-groups.tsv` has `group` and `type`. Both are needed. A reference seen fewer than ten times, or with more than one group, gives no type, since what the data holds is only an observation. The rules `array` and `ref-group` mark accesses typed this way.

The export has two lists of its own. `owner_accesses.tsv` has each access through a followed address, with its type and the rule that found it: `declared`, `argument`, `result`, `global`, `field`, `element`, `array`, `ref-group`, `join`, `parameter` or `use`. A `parameter` is an address passed to a function that shows the type itself. An address without a type says `none`, or `conflict` when two types reach it. An address inside a record, where nothing names that part, keeps the record and its offset. `owner_sites.tsv` counts those as `interior`, and accesses through fields declared from use as `used`. `owner_conflicts.tsv` shows both of those types and the way each one came. Its last column is 1 when an access gets its address from that value. The export never picks one.

The [pass](src/ir/views/flow.rs) follows each typed pointer through copies, spills, calls, globals, joins and loops. A value that could be two things stays untyped. An access inside a declared field, at its declared width, goes through an accessor. An access to a part that no field covers declares one from its use, named after its offset, such as `unknown_0x1c`. That needs every access there to agree on the width and none to share a byte with another field. It never reaches past the size in `owners.tsv`. `usage-fields.tsv` in `DIR` lists these fields with their reads, writes and pointee, and the parts that were declined with the reason. A row in `fields.tsv` for the same offset replaces the made-up name. Every other access keeps its plain read or write. `rejects.tsv` in `DIR` lists those accesses with the reason, and `owner_sites.tsv` counts them per function. The bytes read and written never change.

### Names from other tools

Pass `--facts names.tsv` as often as you like to name functions that have no signature. It works without `--signatures` too. Convert a list from another tool first:

```sh
cargo run --release -- facts annotations.csv --source notes > names.tsv
```

The [converter](src/facts.rs) accepts commas or tabs and needs a header with `address` or `entry`, and `name`. A `kind` column separates functions from data. A `module` column gives the object file, which places a function that has no signature. Placeholders such as `sub_1000` are dropped. When two files name the same address, the first one wins. `facts.tsv` in the export lists each name, its source, whether it was used, and any disagreement.

`--facts` also reads tables that describe records. The header tells them apart:

- `type original size source` gives a record its size and joins the names two sources use for it.
- `type field offset width rust_type pointee source` gives its fields, with offsets and widths in bytes of the original. `extension` and `param` may follow `source`.
- `entry reason evidence` lists functions that hand-written Rust already calls.

With `--signatures`, the records also name accesses, as an [owner table](#owner-types) would. If you pass both, your owner table wins wherever they overlap. A pointer from one record to another is followed even when neither has a hand-written type. A record whose fields appear one by one inside another, all under one prefix, is taken as a part of it.

A field whose source starts with `override:widen` holds larger numbers in a package outside the program. The export keeps the original type and behaviour, and never names that package. With `param` set to something like `Limits::Index`, three files say what a generic version needs:

- `generic-records.rs` defines each such record over the parameter, with `Retail` as the default. A field stays as stored when its source ends in a note such as `flagged15`, since its bits mean more than one number.
- `generic-functions.tsv` lists the functions that use those records.
- `widen-sites.tsv` lists each place that still relies on the original size, such as a cast or a 16-bit compare, with the read it came from. `reached_from` is `our_rust_only` for a function that nothing in the image refers to.

Facts only name things. They never change a body, and no bundled model sees them.

### Reloading fallbacks

Call `hooks.reload_fallbacks(&text)?` between calls. Your host controls when it reads the file. The [parser](src/binary/hooks.rs) accepts one rule per line.

```text
# Declaration name, without on_
import query -1
# Actual target, decimal stack cleanup in bytes, EAX
guest 0x40001000 8 0xffffffff
```

Signed import results use decimal `i32`. Addresses, unsigned results and guest EAX accept decimal or `0x` hex. Cleanup must fit a `u16` and match the caller at dispatch. A malformed line, duplicate key or unknown import rejects the entire reload. Empty text clears all file settings. The order is bound handler, explicit fallback, configured fallback, missing-call error. A handler error ends the call. Reloading never executes code from the file.

## Structural recovery

When the graph contains record views, `view_fields.tsv` distinguishes `read_only`, `one_writer` and `shared_writers` by distinct emitted functions. A read-modify-write appears in both lists. The offsets are bytes. Aliases, host calls and missing functions prevent inferring exclusive Rust ownership from a single observed writer.

Use `--recover-structure` to opt in with a profile or on stdout or use `Linker::with_structural_recovery(&index)` with `link_named` and your symbols. Supply callback addresses with `StringIndex::callback_table_at`. An unordered list alone can't establish positions.

The [structural role model](TRAINING.md#training-structural-roles) can suggest names for float bits, integer divisors, masked handles and either side of a copy. The values keep their original types. Explicit labels and evidence for stack argument direction take priority.

[Shared views](src/ir/relations.rs) require matching field methods and access order. Each pair needs at least two clues from matching displacements after label callbacks, shared global reads, strings and direct callees. Repeated callbacks lose their position evidence. The [pair model](TRAINING.md#training-shared-views) must score every pair in the group at least 0.95. A match suggests a useful common interface. It doesn't establish the original class or its lifetime.

When at least two functions use the same [table layout](src/ir/tables.rs), the exporter shares a descriptor containing the root address, mask, stride and offsets. `lookup` rereads the root pointer, optional base and entry in order. `lookup_from_slot` uses a slot address already computed by the guest and rereads the pointer there. Neither form folds across an intervening effect. Multiplication wraps unless the mask proves it fits.

[Table names](src/ir/tables/names.rs) use inferred module and result roles. At least two functions and a strict majority of users must agree, with no competing hint. A lookup feeding a shared field copy supports `RECORDS`. Weak evidence leaves a structural name or the address. Shared views take a topic only when all members agree. A name never selects a layout.

The descriptor stores no guest values. Changes are visible on the [next lookup](tests/tables.rs), including after a write through an alias. Each CLI invocation analyses its input and profile afresh and requires a new output directory. Model weights are embedded at build time. Rebuild after changing weights. When using the IR API, start a new `Linker` for each changed program. Within one program a linker deliberately reuses registered dependencies.

A [shared field copy](src/ir/relations/transfer.rs) takes a single destination when all members agree on the offsets. Independent addresses keep the array form. The exporter folds a lookup into the copy only if the copy alone consumes the result and no effect separates them. Aliased fields still read and write in the original order. Only a function that clears and fills one returned record with no other writes or calls qualifies as `write_record`.

[`Memory::read_arg(stack, position)`](src/ir/memory.rs) counts from one for a 32-bit stack with a four-byte return address and four-byte slots. For aligned four-byte locals, `read_local(stack, depth)` and `write_local(stack, depth, value)` use a byte depth below the entry stack pointer. `write_locals` saves consecutive words towards lower addresses. `read_locals` restores them towards higher addresses. The first fault ends the sequence. These helpers still access guest memory every time. Other layouts keep explicit byte offsets. `clear_words` replaces unrolled clears and single-store countdown loops with an exact four-byte stride. It stops at the first fault. Repeated passes remain visible. Adapters overriding these defaults must preserve the same ordered accesses and errors.

## Learned cleanup

Use `--learned-cleanup` to opt in with a profile or on stdout or use `Linker::with_learned_cleanup()` with your own IR. It works independently of x87 recovery. The [classifier](TRAINING.md#training-vector-cleanup) chooses between leaving a sum alone and suggesting `Float32::dot`, `length_squared` or `distance_squared`. Scores below 0.8 leave the sum alone.

The [emitter check](src/ir/cleanup.rs) requires two to four quiet binary32 products added left to right in one block. It keeps both operand orders, starts with the first product and rounds at each operation. A squared length needs identical operands in every product. A squared distance also needs a subtraction per lane. When another calculation uses a difference, the emitter keeps the binding and computes the squared length of the differences. Shared products and partial sums stay available. Memory operations remain in place.

## Learned reconstruction

The lifter first derives x87 inputs and results from the stack depth. If that fails, the [network](src/binary/proposals.rs) gets one guess per address. It can abstain. A guess specifies up to two inputs and two outputs, with ST(0) first. For example, a function ending in `fld1; ret` can return one extended value.

The [lifter](src/binary/lift.rs) retries with that signature. It requires a returning path, matching depths at every recovered return and valid IR. If both counts are positive, removing one input and output must cause an input underflow. The smaller signature is never substituted. Passing these checks establishes consistency on the recovered paths. The original calling convention and behaviour on unobserved paths remain unproven.

A linked producer passes extended results directly to its caller. A host call carries them in the [wide word form](#guest-calls).

## From a lift

The crate is called `oxidise`. Supply typed operations directly if you already have them.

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

Inputs get the first slots. Each operation adds one, except stores and fences. Branches inherit the parent slots. `used_inputs` gives the original indices in emitted argument order.

| You have | Use | Example |
|---|---|---|
| One function | `compile` or `compile_with_stack` | [Stack slots](examples/stack.rs) |
| Entry addresses | `Linker::link_from` | [Call graph](examples/graph.rs) |
| All definitions | `define_all` | [Direct links](examples/link.rs) |
| Shared pointers | `link_with_views` | [Typed accessors](examples/views.rs) |
| A graph to name | `link_named` | [Counter and pointer](examples/names.rs) |
| Live registers or flags | `CallMany` and `ReturnMany` | [Carry flag](examples/results.rs) |

Return `Ok(None)` for a missing dependency. Scalar calls can use `Host::dispatch`. Missing roots fail the link. Unresolved tuple calls require `Linker::with_word_calls()` and `u32` results. Inspect `graph.boundaries` and `calls_host`. Emit the views and functions together.

```rust
graph.write_project(std::path::Path::new("recovered"))?;
```

Scalar readers without runtime guards take a callback. Writes, fences and runtime guards use [Memory](src/ir/memory.rs). `sfence` calls `Memory::store_fence`. The default uses a sequentially consistent host fence for ordinary RAM. Override it for buffered writes or devices. [Host](src/ir/host.rs) adds external calls. A failed operation stops execution. Earlier writes stick.

In typed IR, `Op::CheckTarget { actual, expected }` compares a `u32` value against a literal destination. It produces no result slot. A mismatch reports the actual address and the expected address at that check.

`Op::CheckFrame` has no result slot. To validate a dynamic stack return, put it last in the block with `actual` equal to the return pointer and `expected` equal to the entry stack pointer. `RustFunction::checks_frame` includes transitive checks.

Use `Op::Wide` for one 8- or 16-byte access. Supply consecutive lanes starting at zero with the same address, width and direction. Each load lane defines a `u32` slot. Each store lane takes a `u32` and defines no slot. The validator rejects incomplete groups. Even a discarded load still performs the whole access.

```rust
let [_, y, z, _] = memory.read_words::<4>(source, 16)?;
memory.write_words(destination, 1, [y, z])?;
```

[WideMemory](src/ir/memory.rs) receives one call per access. Words follow increasing guest addresses. Check alignment before touching memory. `Wide::AlignedQuad` requires 16-byte alignment, while `Wide::Quad` and `Wide::Pair` allow unaligned addresses. Return an error on a fault. A failed store should leave the block unchanged.

## Splitting the output

The [exporter](src/ir/project.rs) writes a library called `oxidised`. Import it as a path dependency or use individual crates. No network access is needed to build them.

* The workspace README links the five shared functions with the most call sites and counts distinct direct callers separately. Crate READMEs link to definitions and callees. The Called from table links each imported function back to its direct callers in other crates. Search `index.tsv` by address or symbol.
* Callers share an `ox_shared` dependency for ungrouped leaves with multiple callers, no shared views and no host calls.
* Direct calls, shared views and matching module names form the initial groups. Smaller anonymous groups share crates by behaviour. Fallback crates roll over at 1,024 functions.
* `ox_runtime` supplies the common memory and host interfaces. Two independent crates can still touch the same guest memory.

The [island model](src/ir/islands/group.rs) looks for relationships between those components. A witness is a distinct common caller, callee, callback roster, string or fixed data address. Callers can contribute even when they fail to lift. A witness with more than 16 users is ignored. Repeated sites count once, and a read-only constant pool alone can't join functions. Above 131,072 distinct candidate pairs the exporter discards every hint and falls back to the dependency groups.

The [placement model](src/ir/islands/placement.rs) looks at the strongest eligible pair, the share of functions with supporting evidence, the density of pairs scoring at least 0.95 and the component sizes. It needs at least one eligible pair. Groups merge in descending placement score, with a cutoff of 0.90. Every pair of original components in the result needs its own supporting edge. The combined size is capped at 32 functions. Shared helpers, conflicting topics and the generic `labels` namespace stay out. An entry that overlaps a preceding instruction cannot contribute a shared caller or callee, and its component stays out of learned groups. IR adapters can mark such entries with `StringIndex::exclude_from_grouping`. This only changes placement. The emitted functions keep their symbols, bodies and calls.

A learned group inherits an existing topic when available. Otherwise four or more functions get a crate. Pairs and triples get separate source pages in `related` crates. Reserving the original page boundaries keeps unrelated files stable. `islands.tsv` lists the root, supporting pair, its `score`, the component `placement` score and the pair's witness counts. Scores are [trained on synthetic examples](TRAINING.md#training-the-island-model).

With an index, [packaging](src/ir/project/domains.rs) can split a mixed group into domain crates. A function can borrow a placement from its direct neighbours if their known topics agree and it has at most eight neighbours. The hint stops after one hop. Another [signal](src/ir/project/families.rs) is a callback at the same relative slot after three or more distinct labels that share a phrase. The callbacks must also share a low-fanout callee.

The compiler's memory grows with the crate, at about 9 KB a line. A crate therefore holds at most 100,000 lines of functions, unless one function or a call cycle is longer. The first part keeps the name. Later ones add `_part_2`, `_part_3` and so on, filled from callees to callers. `crate-parts.tsv` lists each with its parent. Named domains that together pass the limit because they call each other are taken apart first. If shared layouts alone still hold code past the limit in one crate, those layouts move to `crates/runtime/src/shared_views.rs`. A topic can then span crates. Each of them, and the root library, joins its parts in one module of that name.

One long function takes just as much memory, and no crate can be cut below it. `lengths.tsv` lists every function over `analysis.max_function_lines` and the longest crate by lines of functions. `oxidise check` fails on such a function and names it.

A recovered record used by independent crates lives in `crates/runtime/src/shared_views.rs` if it has no typed pointers to or from other views. A call adds a directed dependency. Sharing a private view or referring to another private view ties both sides together. The exporter merges strongly connected components of the proposed crates, then pools unnamed helpers without introducing cycles. `dependencies.tsv` maps each proposal to its final crate and lists outgoing calls and private type constraints. A one-way call can cross a crate boundary.

Look under `src/modules/` for named functions, `src/sections/` for inferred groups and operations, and `src/views/` for guest memory layouts. Pages split at 32 functions or about 48 KiB, keeping individual functions intact. Each crate with views has a `memory.md` linking byte offsets, types and access modes to their consumers. With `--recover-structure`, a private single-user view can take its consumer’s module name. Distinct layouts keep distinct names. Views can overlap, so their names imply no exclusive ownership.

### State clusters

The [cluster pass](src/ir/project/clusters.rs) looks inside call groups for smaller sets of functions that share mutable state. A pair needs a common fixed address written by at least one of them, plus a direct call or a score of at least 0.95 from the island model. Each member needs evidence for every other member. Different known topics cannot merge. A pair cannot extend a known domain across a boundary the component placement model kept separate.

A cluster needs at least one address used by every member and written only by members. An excluded or missing user disqualifies that address, as do more than 16 users. Known domains take priority. A group can keep an existing isolated crate or reserved page. Otherwise its crate takes the name `state_<address>`. Dedicated state crates put functions in `src/sections/state_writers.rs` or `src/sections/state_readers.rs` according to their access to those globals. Large sections split into numbered files. The same dependency check applies to all of them.

| File | What to look for |
|---|---|
| `clusters.tsv` | Members, observed writers, supporting globals and direct calls into and out of each cluster. Call boundaries follow the cluster even when two clusters share a crate. |
| `ownership.tsv` | One row per fixed address used by emitted code. A function that both reads and writes counts as a writer. Multiple writer crates give `conflict`. Missing or excluded users take priority and give `unknown`. |
| `crates/*/state.md` | Links from each address to the local functions that use it. |

These reports cover observed accesses at exact addresses. They cannot rule out overlapping accesses, computed pointers or host writes. The exporter keeps guest memory calls and the workspace API intact.

For an IR adapter, supply the same evidence with `StringIndex::call`, `reference`, `callback_table` and `global_access(function, address, write)`. Pass the index to `graph.write_project_with_index(dir, &index)`. Plain `write_project` on a linked graph uses only the original grouping rules.

Use [`graph.islands()`](src/ir/islands.rs) to inspect raw groups by direct calls and shared views before packaging.

```rust
for island in graph.islands() {
    let ids = island.functions.keys().collect::<Vec<_>>();
    println!("{ids:x?} imports={:x?} host={:?}", island.imports, island.boundaries);
}
```

Include all directly linked definitions in one graph before exporting. Missing definitions fail the export. [Tests](tests/graph.rs).

## Control flow

```text
two paths meet              → one if expression and one shared tail
same condition on this path → reuse the known outcome
one arm finishes            → early return
3+ tests on the same slot   → match, if nothing observable intervenes
direct self tail call       → loop, if the adapter opts in
```

For a conditional with a shared tail, use `Exit::Join { condition, yes, no, next }`. Each arm can contain more joins. Follow its continuations to `Exit::Yield(values)`. Both arms must yield the same number and types of values. Only the chosen arm runs. The shared block sees the outer slots followed by the yielded values. Private slots stay in their own arm. When the condition is known, the compiler folds the chosen arm into the shared block if the result fits the IR's 64-level nesting limit. Unused values disappear, but reads and writes keep their order and can still fail. [IR examples](tests/join.rs).

The [x86 lifter](src/binary/lift/join.rs) first looks up to 32 instructions down each straight path. At a nested conditional it can search a graph of up to 128 instructions. For each instruction it tracks which blocks every path must visit. The first block common to both arms becomes the shared tail. Calls, loop headers and unknown edges stop the search.

The lifter can merge registers and defined XMM lanes. A balanced push and pop can rejoin the incoming stack pointer while preserving the actual load. A missing lane can rejoin only if the continuation never needs its old value. If the stack, x87 state or live flags prevent a join, it lifts the paths separately. Each search can lower up to six inner joins along a path. [Tests](tests/binary/joins.rs) cover nested loads, side returns, fault order, flags and a chain of 12 branches at depth one.

A function with no structured form becomes a loop over its basic blocks. With structural recovery on, [the emitter](src/ir/emit/nest.rs) turns that loop back into nested loops, branches and early exits. Assignments that no path reads again go. It compares the flow graph of the result with the original and keeps the old loop if they differ, if a loop has two entries, or if an unreached block still makes a direct call.

The workspace writer then [names locals](src/ir/project/locals.rs) after the field they are read from or stored to, the parameter they are passed as, or the function that returned them. Conflicting evidence or a name already in use leaves the generated name. Every name must still refer to the same binding afterwards.

`--name-by-rule`, or `analysis.name_by_rule`, adds [more rules](src/ir/project/locals/rules.rs). It is off by default. They look at where each value comes from:

| Value | Name |
| --- | --- |
| Word at a fixed address | Its field in `globals.tsv`, else `global_4e0300` |
| Record made from an address | The record, `actor_datum`, and `actor_datum_ptr` for the address |
| Read from a field with a generic name | The record and the field, `actor_datum_flags` |
| Stack argument with a declared record or enum type | `actor_datum_ptr`, or the enum's name |
| Read at an offset | The view's field, else `field_44`, or `field_minus_08` below the base |
| Read below `ebp` | `frame_8` |
| Stack slot | Whatever was last stored there on every path, else `local_12` for its depth |
| Register that the callee provably returns unchanged | The value that went in |
| Variable with one constant step, also across calls that keep it | `index`, `cursor`, `offset` or `remaining` |
| Variable that only ever takes one register | That register |
| Cast, or the result of a branch or loop | The name that all its sources share |
| Vector lane returned by a call | `xmm3_1` |
| Named value plus or minus a constant | `esi_plus_20`, `esi_less_20` |

A value that is stored to one field and passed as another parameter gets neither name. An inner name can hide an outer one that is no longer read there. Otherwise a repeated name gets a number. A name is a hint: it proves nothing about the type of a value. After the export, the command prints how many names each rule gave.

With `branch_joins` on, the first 24 continuations along a path after calls, joins or straight-line early returns don't consume `max_branch_depth`. Further continuations count towards that limit. The instruction budget counts a shared tail once. With the option off, each branch gets its own tail and each continuation consumes a level.

For a structured loop, use `Exit::Loop { initial, body }`. The body inherits the outer slots and appends the initial values as loop parameters. `Exit::Continue(values)` updates the nearest loop's parameters simultaneously. It must match their count and types. A loop may run forever. A function with no return keeps the ordinary `u32` signature. A pre-test with one repeating arm can become `while` when the condition preserves all header effects, including a single comparison read. When a body exit and the failed header test lead to identical straight-line cleanup, the body can `break` and run that cleanup after the loop. The [comparison](src/ir/suffix.rs) accounts for private slot numbers and checks every operation and return value. Escaping header temporaries and more complex header effects keep the explicit `loop`. The emitter follows dependencies across iterations to drop unused parameters and updates. Reads and writes stay in order even when their results go unused. [Example and validation tests](tests/flow.rs).

Every exported function then goes through [one more pass](src/ir/emit/flat.rs). The last branch of a function or loop becomes a guard that returns or continues early. An `else` after an arm that already left goes away, `else { if` becomes `else if`, and tests that only wrap each other join with `&&`. A branch stays as it was if moving it would let one of its names hide another.

`--early-exits`, or `analysis.early_exits`, goes [further](src/ir/emit/exits.rs). It is off by default. When both arms of a branch end in the same lines, those lines are [written once](src/ir/emit/ends.rs) behind it, and a test that then does nothing goes away. A branch that ends a labelled block leaves it with `break` once the short arm is done. A value picked by nested branches, or by a chain of `else if`, becomes a labelled block that breaks out with each answer. When a loop only ends by returning, the lines that run once on the way out move behind it, and the loop breaks with the values they read, up to six. Guards in a row that leave the same way join with `||`.

With `--block-loops`, a function that has no structured form becomes `loop { match block { .. } }`. The [lifter](src/binary/lift/machine.rs) starts a block only where paths meet, so straight code and private branches stay nested. It passes a register, flag, XMM lane or x87 value between blocks only if some path reads it. A stack pointer at a fixed distance from the entry pointer is recalculated instead of passed. If a call or reload hides it, the return checks it when it runs. A function that already converts takes this form only if its structured version has more than 4,096 operations and blocks need at most half as many. Splitting paths at every branch repeats the code after them, and rustc needs gigabytes for the worst cases.

### Replaying the written text

The replay below compares lifted forms, so it says nothing about what emission, loop nesting or renaming do afterwards. Add `--replay-text` to check those too. Once the export is on disk, an [interpreter](src/binary/spoken.rs) reads every file back and runs each function from its text. Accessors and table lookups run from their text as well. The lifted function runs on the same registers and memory, with the same arithmetic. Every read, write, call, processor effect, failed check and result must match in order.

Each body is checked alone: both sides get the same made-up answer from every call. A function starts with 12 made-up inputs. The lifted run then notes [where each word came from](src/binary/calls/trail.rs): a register, memory or an earlier call. For every test that only went one way, the search works back from the wanted outcome to those words and changes them. It goes on until each test went both ways or it runs out of ideas. Memory can also change across a call, as if the callee had written it. If no input reached an end, memory can also change between any two reads, as a device register does. The last attempt gives every run 25 times the steps.

`text_replay.tsv` has one row per function:

| Column | Meaning |
| --- | --- |
| `verdict` | `equal` needs an input that ran to a return or a failed check. `unfinished` agreed as far as it went, but only ever ran out of steps. `endless` agreed too, and its machine code has no path to a return. `not-runnable` met code that the interpreter does not know, and it never guesses. |
| `blocks`, `entered` | Blocks in the text and how many ran. A block that no input entered is unchecked, whatever the verdict. |
| `dead` | Blocks that [cannot run](src/binary/spoken/dead.rs), because a test around them settles the one in front of them. |
| `linked`, `ended` | With `--callees`, inputs run again with the real bodies of exported callees, up to six calls deep, and how many of those came to an end. |

`--existing DIR` replays an export that is already on disk and writes only the table to `--out`. The other options have to be those of that export. `--only FILE` limits the replay to the listed addresses.

That compares the text with the lifted function. Add `--machine-code` for the other half. It [runs the original bytes](src/binary/original.rs) on the processor of the Linux runner, which shares no code with the lifter except 80-bit arithmetic. Both sides enter their real callees. The result registers, the x87 results and every byte outside the dead stack have to match, and `machine_replay.tsv` says so per function. The verdict `lanes` means that only vector lanes differed, in as many runs as its column says. The comparison goes on past them, so they hide no register or memory. The `lost` column lists registers that the code changed and the lifted function does not return. That is harmless only if no caller reads them.

Both sides get the same clock, control words, reciprocal estimates and x87 functions, so this checks when they are used and with what, not their numbers. Calls to code without a lifted form get the same made-up answer on both sides. A run is undecided if it needs anything else from the processor, meets an instruction the runner lacks, runs out of steps or ends in a failed check. Undecided says nothing about that input.

Types are not checked either, so run `cargo check` too.

### Replaying lifted forms

[A replay test](src/binary/calls/replay.rs) lifts each structured function a second time in block form. It runs both on made-up registers and memory, then compares every read, write, call, failed check and result. Floating-point arithmetic is symbolic. Point it at an image:

```sh
OXIDISE_IMAGE=game.xbe cargo test --release --lib block_form -- --ignored --nocapture
```

Use `Linker::default().with_tail_loops()` only when re-entry needs no host effects. It handles word inputs without a stack layout. Arguments update together. [Executable cases](tests/flow.rs).

## Names and modules

The binary path does this automatically. With your own lift, feed string references and call edges into one index for the whole image. Include rejected functions. They can still carry useful names.

```rust
use oxidise::ir::{Linker, StringIndex, Symbols};

let mut index = StringIndex::default();
let mut symbols = Symbols::default();
index.function_order(entries.iter().copied());
for table in callback_tables { index.callback_table(table); }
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

[Module scores](src/ir/topics.rs) rank terms shared by distinct strings. Split mixed-case words and acronyms before folding case, so `HTTPServer` gives `http_server`. A diagnostic shared by three or more independently named modules counts as shared noise. Functions with only those messages or no strings get a second pass over callers, callees, two-hop links and optionally the four functions on either side. Each source votes once. Predictions never feed back into the graph. `supported` needs two independent anchors and a lead of 0.20.

The [string classifier](examples/train_topics.rs) uses punctuation, spacing and formatting around each term to filter prose before ranking. It sees how the term appears here and across the image. When connected functions suggest competing modules, another classifier looks at who calls whom. A candidate needs at least two direct anchors for this boost. A reciprocal pair counts as one anchor.

For each contiguous table of 3–128 function pointers, `callback_table` records the distinct callbacks. Supply `function_order` too. A table suggestion needs two independently named callbacks that agree, no conflicting direct evidence and a model score of at least 0.90. Shared callbacks are excluded.

`calibrate()` hides each function's strings in one of five folds. For call graph suggestions, `rate(&ranked)` measures exact token matches by score decile. For tables it measures agreement with the module inferred from the hidden strings. `preferred` requires at least ten trials and a smoothed hit rate of 75%. Tables also need a 50% token match estimate across all masked predictions. The original source names are still unknown.

[Operation names](src/ir/naming.rs) come from the data flow. A fixed-address word copy can become `copy_u32`. Two loads and a store can become `store_f32_difference` if the subtraction uses those exact loads and supplies the stored result. A getter can borrow the model's field role when it returns the field directly. For a three-factor product, each input must come from a distinct load. Names follow the operands, even when the loads run in a different order. The two multiplies retain their original grouping.

A stack argument used for reads gets the local name `source`. Writes suggest `destination`. Mixed or masked accesses get `pointer`. These names describe observed uses and don't imply ownership or disjoint memory. Tagged addresses keep the neutral name even when one access uses an unmodified pointer. The original argument slot stays visible in `arg_1_addr` and similar names. A function that writes a scalar argument through an output pointer can become `write_u32`. A `copy_u32` needs a separate data read.

The [emitter](src/ir/emit.rs) prints negative wrapping offsets as subtraction when that shortens the magnitude. A truncation followed by a signed interpretation can use one cast. Both changes preserve the original arithmetic width. Comparisons against the signed minimum or maximum can fold to a constant at the operand's width. Conditions can use the complementary integer comparison directly. A negated ordered floating-point comparison keeps the negation because either input can be NaN.

Simple leaves can describe a direct or indirect load, an input mask, a constant return or an unchanged input. `return_input` describes the translated return value. It makes no claim about unused registers or the original function's purpose.

[Known names](src/ir/symbols.rs) take priority. Supply `symbols.functions` by address, `globals` by address and width, or a `Record` at a function and input index. A layout must agree with the accessed offsets and widths. [Executable examples](tests/symbols.rs).

## Layout evidence

When every observed load of a word leads to one compatible layout, `RecoveredField::pointee` names it. A conflicting target or unexplained nonzero write cancels the hint. The [typed getter](tests/views.rs) wraps one guest read. The same view survives branches. Null checks, arithmetic and calls use its raw guest address.

The [scanner](src/ir/layouts.rs) looks for rows of string pointers with callback columns, or member names and consecutive offsets followed by callbacks. With your own lift, run this per data section before linking. `words` are aligned guest words and `entries` contains discovered function addresses.

```rust
symbols.layouts.scan(base, &words, &entries, &symbols.strings);
```

The [model](examples/train_layouts.rs) scores the table and access pattern. A score of at least 0.95, a returned base and writes to at least two fields are required. Shared callbacks and conflicting names can veto a suggestion. Member names need an exact match for every observed 32-bit field. Naming never merges pointers or changes offsets.

`entries.tsv` records the table address, score and any member names. Scores come from synthetic training data. They aren't measured probabilities for your binary.

## Operations

`Function::suggest_concept()` ranks range checks, min/max, clamps and counters. The [interval pass](src/ir/interval.rs) checks integer results independently. [Counter updates](src/ir/counter.rs) require matching loads and stores in the right order.

[Op::Divide](src/ir/division.rs) packs the remainder above the quotient in a `u64`. A pure divider returns `Result<T, DivideError>`. A fallible memory or host implementation needs an error type implementing `From<DivideError>`. Workspaces include the helper. For individual functions with `divides` set, import `oxidise::ir::DivideError` or include `DIVISION_SOURCE` once.

`Unary::I32ToF32` converts a signed 32-bit integer to binary32. `Unary::F32Sqrt` and `Binary::F32Add`, `F32Sub`, `F32Mul`, `F32Div` use `u32` bits at the boundary. The adapter must allow Rust's scalar rounding and NaN behaviour or explicitly handle differences. `F32Eq`, `F32Lt` and `F32Unordered` compare two binary32 bit patterns and return a boolean. Unordered is true if either input is NaN. [Tests](tests/math.rs).

For explicit NaN bits use `F32QuietAdd`, `F32QuietSub`, `F32QuietMul`, `F32QuietDiv` and `F32QuietSqrt`. They preserve the first NaN's sign and payload, set its quiet bit and return `0xffc00000` for invalid arithmetic on numbers. The x86 frontend uses this policy for scalar SSE. x87 has its own operand selection rules.

[Transform recovery](src/ir/transforms.rs) follows the values stored by a straight-line function returning its destination pointer. It checks all nine dot products for a 3×3 matrix multiply, plus any translation and uniform scale. Both inputs and the destination must use the same field offsets. The [emitter](src/ir/transforms/emit.rs) preserves operand order, grouping, memory access widths and fault order. If any lane disagrees or a read is missing, ordinary emission takes over. [Tests](tests/transforms.rs).

The portable IR represents extended intermediates as `Type::F80`. Use `Unary::F32ToF80` for raw binary32 bits and `F80Quiet` for a masked load. `I32ToF80` widens a signed dword. `F80Relation` encodes less, equal, greater and unordered as binary32 −1, 0, 1 and NaN for comparison with zero. Integer operations, casts and raw literals cannot construct an extended value. Generated projects include [Extended](src/ir/extended.rs) only when needed. For a single function with `uses_extended()`, import `oxidise::ir::Extended` or include `EXTENDED_SOURCE` once.

Workspaces put [Float32](src/ir/float32.rs) in the runtime crate. `LinkedGraph::source()` includes it once when needed. For standalone functions where `uses_float32()` is true, import `oxidise::ir::Float32` or include `FLOAT32_SOURCE` once.

## Rebuilding the models

[Training guide](TRAINING.md) · [Examples and labels](TRAINING.md#where-to-make-a-change) · [Weight format](TRAINING.md#weight-format)

Run `git lfs pull` first. The [reference matcher](TRAINING.md#expanding-the-shortlist) needs its paired compiler builds. Run the [x87 training check](TRAINING.md#training-x87-proposals), [structural roles](TRAINING.md#training-structural-roles) and [vector cleanup](TRAINING.md#training-vector-cleanup) separately. Compare the six single-command trainers with clean runs. The [placement trainer](TRAINING.md#training-file-placement) continues from the installed weights and writes its selected checkpoint separately.

```sh
out=$(mktemp -d) || exit 1
for pair in names:roles-v2 concepts:concepts topics:topics layouts:layouts islands:islands relations:relations; do
    cargo run --release --offline --example "train_${pair%:*}" > "$out/weights.bin" || exit 1
    cmp "models/${pair#*:}.bin" "$out/weights.bin" || exit 1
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
