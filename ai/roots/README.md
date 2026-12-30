# Supplied functions

Set `OXIDISE_FINISHED` to a platform path list of TSVs when running
`oxidise clean` with owners. The order does not resolve duplicates.
The files describe bodies and their guest interfaces.

- `ledger.tsv` beside its Rust files. Only `written` and `equal` rows with a
  positive matching case count qualify. The method must have a matching
  owner, method name and `// original XXXXXXXX: register=role, … -> result`
  comment. Roles identify lifted inputs after optimization. Rust-only
  context, services and fixture data do not become guest arguments.
- `replacements.tsv` with an entry, a Rust signature in lifted ABI order
  and evidence for the replacement. Use register names or one-based
  `arg_N` stack slots. The platform supplies these bodies.
- `adapters.tsv` with columns `entry`, `adapter` and `evidence` describes
  guest types where a verified method takes a resolved value or uses a
  generic result. Include the ledgers for those methods in the same path
  list. An adapter must name the same input words in replay order and
  cannot supply an implementation by itself.

For example, load the roots and both external ledgers together.

```sh
export OXIDISE_FINISHED="ai/roots/replacements.tsv:ai/roots/ledger.tsv:$LEDGER:$LEDGER_B:ai/roots/adapters.tsv"
```

For a verified reference to a private view, a known guest owner on the
same lifted input supplies the adapter layout. The implementation supplies
mutability. A required reference obtained from a handle checks for null
at the call. Read-only array adapters returning scalars take the concrete
header by reference, preserving its element type. Explicit scalar arguments stay values
even when another caller offers an address. A borrowed result and live
registers travel together in a tuple. A provider returning a reference
without a lending input must supply a static reference.

The converter uses these contracts for register liveness, parameter
binding, local borrows and results. The actual Rust signatures and roles
are in `finished.tsv`. The whole-program index separates `verified`,
`replaced` and `forward` from generated `clean` functions. Only the latter
contribute to the clean count. A refusal can disappear because a different
obstacle became visible. `measure.sh` counts newly clean callers separately.

## Linking

The analysis reads the implementation signature. It does not copy an
external crate, service providers, globals or ownership model into the
generated workspace. The port installs a function pointer with the
generated adapter signature for each used entry using
`guest_memory::Provided::install`. For example, a two-word addition adapter
can register `Provided::install(entry, add as fn(u32, u32) -> u32)`.
For a generic header parameter, install one function pointer per concrete
signature. The registry keys each pointer by entry and Rust type.
The call checks the pointer type and releases the registry lock before
invoking it. Adapters are responsible for any additional live register
results. Replay uses recorded calls where a word representation exists.
Missing or mismatched adapters fail explicitly at runtime.

The variadic rule checks the C ellipsis and the actual instructions
including the first extra word, capacity, terminator and destination
alias. The formatter and typed variadic arguments are supplied by the
port. The generated buffer wrappers are in `variadic.rs`. An ABI that
cannot carry an argument or result, including an unrounded x87 result,
can still leave a caller refused.

## Checks

From this checkout use `sh ai/roots/check.sh` to compile the modules and
reconcile source markers with the ledger. `sh ai/roots/test-imports.sh`
checks a small ELF through the converter, including a row lookup, an
invalid adapter declaration and two signatures for one entry. `sh ai/roots/replay.sh`
takes space-separated entry IDs. It builds a scratch replay16m harness,
runs at most two cases concurrently and writes one log per entry in
`$RUSH_KEEP/replay`. Check the totals in the logs even on success.

The cases compare synthetic inputs, writes and recorded calls. Callee
implementations and omitted arguments are outside that comparison.
The projections in the production modules use named fields. The test
adapters alone map the original layout to byte offsets.

## Replay scope

- The view establishment case uses the whole19 lift for the recursive
  entry. The texture cache case uses the original x86 from the replay
  image under Unicorn, with four call hooks, because vt2 cannot lift the
  XMM input. It checks EAX, stack cleanup, timestamps and the miss flag.
- Normalization, random range and entity relevance use f64 intermediates.
  x87 can round differently. The random result is compared as f32 and
  relevance treats NaNs as equal. The priority lift discards its returned
  float. Its stand-in cannot set the followed-player output.
- The leave protocol fixture supplies the leaving answer for states with
  empty jump slots. Player lookup is limited to 40 slots. The iterator
  tests use valid starting positions. Actor selection seeds the actor
  register and its service callbacks stand in for the context and outputs.
- The dispatcher reserve callback leaves eight preallocated slots in
  place. Action requests cover kinds 0 through 3 and the result byte.
  Online tasks have a 20-byte stride. The hopper check uses the argument
  recorded by the lift.
- Screen setup with panes checks stores, stack arguments and the full
  call trace. Its shared epilogue may fail after the final recorded call
  because the stub does not supply a valid stack pointer. The pane path
  does not verify that return.
