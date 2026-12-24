# Training the models

The binary frontend and the IR API share six weight files. A seventh predicts x87 signatures in the binary frontend. Each trainer generates its own labelled examples in Rust. No game files, symbol maps, GPU or model service required.

The networks suggest names, layouts, operations and groups of related functions. The [emitter](src/ir/emit.rs) writes Rust. A high score alone can't justify a rewrite. For example, [interval analysis](src/ir/interval.rs) checks what a suspected clamp actually returns.

## Where to make a change

| Weights | Trainer and labels | Inputs | Check |
|---|---|---|---|
| `roles-v2.bin` | [names](examples/train_names.rs) samples 96,000 hand-labelled use patterns with random extra uses. An increment stored back suggests a counter. An increment alone can mean anything. | [23 use flags](src/ir/naming/features.rs) → 32 hidden → 9 roles including unknown | [role benchmark](tests/role_benchmark.rs) |
| `concepts.bin` | [concepts](examples/train_concepts.rs) generates 50,000 typed functions for contains, min, max, clamp, counter and unknown. Near misses change the compared operand, signedness or store. | [20 relationships](src/ir/concepts/features.rs) → 24 hidden → 6 classes | [concepts](tests/concepts.rs) |
| `topics.bin` | [topics](examples/train_topics.rs) invents subsystems, strings, calls and callback tables. The generator knows which group owns each function. | [Five binary classifiers](src/ir/topics/features.rs) rank candidate module names | [symbols](tests/symbols.rs) |
| `layouts.bin` | [layouts](examples/train_layouts.rs) generates 96,000 table and callback pairs. Shared callbacks, missing fields and mismatched offsets supply negative examples. | [16 table and access facts](src/ir/layouts/features.rs) → 16 hidden → 2 classes | [binary fixtures](tests/binary.rs) |
| `islands.bin` | [islands](examples/train_islands.rs) generates modules, private resources and shared services. A pair is positive if both functions come from the same module. | [12 shared-use features](src/ir/islands/features.rs) → 12 hidden → 2 classes | [island tests](tests/island_model.rs) |
| `placement.bin` | [placement](examples/train_placement.rs) scores file placement across whole synthetic graphs. Module membership supplies the pair labels. | [12 component features](src/ir/islands/placement.rs) → 12 hidden → 2 classes | [placement tests](tests/island_model.rs) |
| `proposals.bin` | [Proposals](examples/train_proposals.rs) generates x87 functions with known stack inputs and outputs. | [76 operation features](src/binary/proposals.rs) → 32 hidden → 10 classes | [signature tests](tests/binary/proposals.rs) |

For example, if log messages keep turning into module names, start with `train_evidence` in the topic trainer. Use the same word in a label and in unrelated prose. Add a test with a different word. The network sees patterns in how a term is used. It doesn't learn a list of game-specific names.

## Training x87 proposals

```sh
out=$(mktemp -d)
cargo run --quiet --release --offline --example train_proposals > "$out/proposals.bin" &&
    cmp models/proposals.bin "$out/proposals.bin"
```

Training mixes generated scalar functions, expression trees, balanced stores and stack operations. Scalar functions usually return one value and take their arguments outside the x87 stack. Inference sees a histogram of 15 operation classes, the first three and last operations, and a count of calls it couldn't follow. The trace covers at most 256 instructions and follows up to four distinct direct calls. Labels 0–8 encode `3 × inputs + outputs`. Label 9 covers unsupported shapes. Empty traces, labels 0 and 9, and scores below 0.20 yield no proposal.

One network runs for 40 epochs of 10,000 examples. The learning rate is `0.015 / (1 + 0.09 × epoch)`. Keep the first checkpoint with the most correct nonempty proposals on 8,192 fixed validation examples. The trainer reports correct, proposed and eligible counts for validation, fresh mixed examples, spills and wrappers. The last three sets use a separate random stream after checkpoint selection. A high count can hide false positives. Compare against always proposing one return and [replay](src/verify.rs) new exports independently. The selected file is 11,176 bytes.

## Training the island model

```sh
out=$(mktemp -d)
cargo run --quiet --release --offline --example train_islands > "$out/islands.bin" 2> "$out/scores.tsv" &&
    cmp models/islands.bin "$out/islands.bin"
```

The trainer fits 500 candidates. Each starts with fresh weights and gets four ordinary graphs, four with extra shared services and 8,192 SGD updates. The initial weights and sampling use a different counter stream from either set of graphs. The high 32 bits identify the stream. The low 32 bits count draws.

All candidates see the same 48 validation graphs at scoring time. Keep the highest F0.5 with at least 97% precision there. An exact tie goes to the first model. If none qualify, training fails. The exporter only loads the 728-byte winner.

The last four rows compare the eligibility filter alone with the selected model on two fresh sets of 48 graphs. `stress` has more shared services. Precision counts same-module pairs among accepted pairs. Recall counts matches among same-module pairs that share at least one retained observation. These are synthetic pair scores. They don't measure final crate accuracy.

### Training file placement

The [placement trainer](examples/train_placement.rs) starts one network from `models/placement.bin`. It keeps the pair network in `models/islands.bin` fixed. If you change pair scoring, install those weights first. The original placement seed is candidate 380 from revision `6f089bb`.

```sh
out=$(mktemp -d)
cargo run --quiet --release --offline --example train_placement -- \
    --checkpoints "$out/steps" > "$out/placement.bin" 2> "$out/placement.tsv"
```

Training scores the files produced by clustering. A confident edge can still put unrelated functions together or separate good neighbours.

1. Each of 96 rounds tries 16 changes in both directions on the same 16 fresh [synthetic graphs](examples/islands/corpus.rs). The changes affect the output bias, output weights or hidden units. Steps halve every 32 rounds.
2. Score up to four improvements from each round on a fixed panel of 256 **training** graphs. Keep the one that improves the panel score most. Both comparisons use adjusted F0.5 minus twice the precision shortfall below 91%. Reject a change that loses at least as many same-module pairs as it adds, or retains less than 75% of the reference count of new same-module pairs. The round compares with its incumbent. On the panel, keep at least the shipped model's precision and adjusted F0.5. Use its original pair count for the floor.
3. Freeze one challenger. Compare it once against the shipped model on 64 ordinary and 64 stress validation graphs. It must improve adjusted F0.5, reach 90% precision and add more same-module pairs than it loses. A tie keeps the shipped weights. Only then run 128 ordinary and 128 stress test graphs.

The counter streams for training, validation and testing start with `0x91`, `0x92` and `0x93` respectively. The trainer reads no game inputs. Only training scores guide the search. Test results never select a checkpoint.

* `added_same` and `added_other` count new file neighbours by module. `lost_same` and `lost_other` count separated pairs. `possible` counts same-module pairs initially apart. Adjusted F0.5 charges lost same-module pairs as extra misses.
* Numbered rows show accepted training rounds. `--checkpoints` saves the incumbent after every round, including unchanged rounds. Stdout holds the selected weights. `selected 0` means the shipped model won.

The simulation alternates interleaved addresses with module runs. It uses random roles, synthetic function sizes, the exporter's clustering algorithm and the 32-function and 48 KiB page limits. It omits topic splits. To evaluate one frozen checkpoint without training, run the following from the same shell.

```sh
cargo run --quiet --release --offline --example train_placement -- \
    --evaluate "$out/placement.bin"
```

If a test result informs a change, reserve new test seeds before the next evaluation. Check the same images with `learned_islands` on and off. Compare function bodies, names, ordered calls and cross-crate dependencies. Inspect `islands.tsv` for misleading joins and check that unrelated files stayed put.

## Retrain one

Run from the repo root. Pull the existing files first because the library embeds them at compile time. Cargo needs its dependencies cached for `--offline`.

```sh
git lfs pull
out=$(mktemp -d)
cargo run --release --offline --example train_topics > "$out/topics.bin" &&
    cmp models/topics.bin "$out/topics.bin"
```

With unchanged sources and the same toolchain and platform, expect a byte match. A different math library can change floating-point results. To [check all six models trained from scratch](REFERENCE.md#rebuilding-the-models), run the loop in the reference.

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

[The shared CPU trainer](src/mlp.rs) uses one ReLU hidden layer. Placement uses paired weight perturbations. The other trainers use softmax cross-entropy with single-example SGD with a base rate of 0.015. The island and placement trainers use disjoint counter streams. The other trainers use fixed xorshift seeds. Only placement starts from saved weights. Only binary weights go to stdout. Log diagnostics to stderr.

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

The separate [expression](src/synth.rs), [hybrid](src/hybrid.rs) and [guided trace](src/trace.rs) searches train small operation rankers in memory from synthetic observations. They don't read or update these seven files.
