# Training the models

The binary frontend and the IR API share four weight files. Each trainer generates its own labelled examples in Rust. No game files, symbol maps, GPU or model service required.

The networks suggest names, layouts and operations. The [emitter](src/ir/emit.rs) writes Rust. A high score alone can't justify a rewrite. For example, [interval analysis](src/ir/interval.rs) checks what a suspected clamp actually returns.

## Where to make a change

| Weights | Trainer and labels | Inputs | Check |
|---|---|---|---|
| `roles-v2.bin` | [names](examples/train_names.rs) samples 96,000 hand-labelled use patterns with random extra uses. An increment stored back suggests a counter. An increment alone can mean anything. | [23 use flags](src/ir/naming/features.rs) → 32 hidden → 9 roles including unknown | [role benchmark](tests/role_benchmark.rs) |
| `concepts.bin` | [concepts](examples/train_concepts.rs) generates 50,000 typed functions for contains, min, max, clamp, counter and unknown. Near misses change the compared operand, signedness or store. | [20 relationships](src/ir/concepts/features.rs) → 24 hidden → 6 classes | [concepts](tests/concepts.rs) |
| `topics.bin` | [topics](examples/train_topics.rs) invents subsystems, strings, calls and callback tables. The generator knows which group owns each function. | [Five binary classifiers](src/ir/topics/features.rs) rank candidate module names | [symbols](tests/symbols.rs) |
| `layouts.bin` | [layouts](examples/train_layouts.rs) generates 96,000 table and callback pairs. Shared callbacks, missing fields and mismatched offsets supply negative examples. | [16 table and access facts](src/ir/layouts/features.rs) → 16 hidden → 2 classes | [binary fixtures](tests/binary.rs) |

For example, if log messages keep turning into module names, start with `train_evidence` in the topic trainer. Use the same word in a label and in unrelated prose. Add a test with a different word. The network sees patterns in how a term is used. It doesn't learn a list of game-specific names.

## Retrain one

Run from the repo root. Pull the existing files first because the library embeds them at compile time. Cargo needs its dependencies cached for `--offline`.

```sh
git lfs pull
out=$(mktemp -d)
cargo run --release --offline --example train_topics > "$out/topics.bin" &&
    cmp models/topics.bin "$out/topics.bin"
```

With unchanged sources and the same toolchain and platform, expect a byte match. A different math library can change floating-point results. To [check all four](REFERENCE.md#rebuilding-the-models), run the loop in the reference.

After changing a trainer, inspect the candidate before replacing the tracked file. An interrupted redirect straight into `models/` would truncate the current weights. For a change that keeps the same architecture, check the byte count first.

```sh
test "$(wc -c < "$out/topics.bin")" -eq "$(wc -c < models/topics.bin)" &&
    cp "$out/topics.bin" models/topics.bin &&
    cargo test --offline --test symbols
```

Rebuild before comparing exports. Run the same images and profiles to fresh output directories. Compare `entries.tsv` and `index.tsv` by address. Review the names that changed, including the ones the model stopped suggesting. Check the generated workspaces and replay affected functions when changing semantics.

## How to judge a change

- Test examples the trainer never sees. Include plausible wrong answers and check that ambiguous cases stay unnamed. Report wrong guesses and abstentions alongside correct guesses.
- For topics, [calibration](src/ir/topics.rs) hides strings from one fifth of the functions at a time and rebuilds the evidence. Call graph scores measure hidden token matches. Callback scores measure agreement with withheld inferred labels and separately count token matches. Neither recovers ground truth about the original source.
- Keep the trainer, features, tests and updated weights together. Run `git lfs ls-files` and check that the changed model is tracked. Keep benchmark binaries and generated game code out of Git.

## Weight format

[The shared CPU trainer](src/mlp.rs) uses a fixed xorshift seed per trainer, one ReLU hidden layer, softmax cross-entropy and single-example SGD at 0.015. Each run starts from fresh weights. Only binary weights go to stdout. Log diagnostics to stderr.

Each network stores row-major little-endian `f32` values in this order.

```text
input → hidden weights | hidden biases | hidden → output weights | output biases
bytes = 4 × (inputs × hidden + hidden + hidden × outputs + outputs)
```

There is no header. Feature order and class indices are part of the format. A reorder can invalidate a model without changing its size. If either changes, update training and inference together, retrain and test the new mapping.

The [topic reader](src/ir/topics.rs) expects these networks concatenated in **file order**. Training consumes one random stream and trains evidence before tables, then writes evidence last.

| Network | Input → hidden → output | Bytes |
|---|---|---:|
| Candidate term | 8 → 12 → 2 | 536 |
| Neighbours | 9 → 12 → 2 | 584 |
| Call direction | 6 → 8 → 2 | 296 |
| Callback table | 5 → 8 → 2 | 264 |
| Local string evidence | 16 → 12 → 2 | 920 |

The separate [expression](src/synth.rs), [hybrid](src/hybrid.rs) and [guided trace](src/trace.rs) searches train small operation rankers in memory from synthetic observations. They don't read or update these four files.
