# Training the models

The IR API and binary frontend share nine weight files. The frontend adds an x87 predictor and two weights for optional cross-build matching. The role and cleanup trainers read Rust source. The matcher uses paired open-source C builds and linker maps for labels. No game data, GPU or model service required.

The networks suggest names, layouts, operations and groups of related functions. The [emitter](src/ir/emit.rs) writes Rust. A high score alone can't justify a rewrite. For example, [interval analysis](src/ir/interval.rs) checks what a suspected clamp actually returns.

## Where to make a change

| Weights | Trainer and labels | Inputs | Check |
|---|---|---|---|
| `roles-v2.bin` | [names](examples/train_names.rs) samples 96,000 hand-labelled use patterns with random extra uses. An increment stored back suggests a counter. An increment alone can mean anything. | [23 use flags](src/ir/naming/features.rs) → 32 hidden → 9 roles including unknown | [role benchmark](tests/role_benchmark.rs) |
| `roles-v3.bin` | [Structural roles](#training-structural-roles) expands v2 with Rust examples and generated patterns. | 31 use flags → 32 hidden → 14 roles including unknown | [role benchmark](tests/role_benchmark.rs) |
| `concepts.bin` | [concepts](examples/train_concepts.rs) generates 50,000 typed functions for contains, min, max, clamp, counter and unknown. Near misses change the compared operand, signedness or store. | [20 relationships](src/ir/concepts/features.rs) → 24 hidden → 6 classes | [concepts](tests/concepts.rs) |
| `topics.bin` | [topics](examples/train_topics.rs) invents subsystems, strings, calls and callback tables. The generator knows which group owns each function. | [Five binary classifiers](src/ir/topics/features.rs) rank candidate module names | [symbols](tests/symbols.rs) |
| `layouts.bin` | [layouts](examples/train_layouts.rs) generates 96,000 table and callback pairs. Shared callbacks, missing fields and mismatched offsets supply negative examples. | [16 table and access facts](src/ir/layouts/features.rs) → 16 hidden → 2 classes | [binary fixtures](tests/binary.rs) |
| `islands.bin` | [islands](examples/train_islands.rs) generates modules, private resources and shared services. A pair is positive if both functions come from the same module. | [12 shared-use features](src/ir/islands/features.rs) → 12 hidden → 2 classes | [island tests](tests/island_model.rs) |
| `placement.bin` | [placement](examples/train_placement.rs) scores file placement across whole synthetic graphs. Module membership supplies the pair labels. | [12 component features](src/ir/islands/placement.rs) → 12 hidden → 2 classes | [placement tests](tests/island_model.rs) |
| `cleanup.bin` | [Vector cleanup](#training-vector-cleanup) mines Rust expressions and method calls. | [8 arithmetic features](src/ir/cleanup/features.rs) → 12 hidden → 4 classes | [bit and memory tests](tests/cleanup.rs) |
| `relations.bin` | [Shared views](#training-shared-views) learns whether two views belong to the same synthetic record family. | [9 graph and access features](src/ir/relations/features.rs) → 12 hidden → 2 classes | [alias and fault tests](tests/relations.rs) |
| `proposals.bin` | [Proposal study](examples/proposal_study/main.rs) mixes compiled C with generated x87 stack operations. | [76 operation features](src/binary/proposals.rs) → 32 hidden → 10 classes | [signature tests](tests/binary/proposals.rs) |
| `reference-encoder.bin`, `reference-pair.bin` | [Compiler pairs](#learning-a-function-encoder) from the same functions built at different optimisation levels. | 32-dimensional embedding and a [pair classifier](src/retrieval/ranker.rs) | [Export tests](tests/binary.rs) and [held-out audits](#expanding-the-shortlist) |

For example, if log messages keep turning into module names, start with `train_evidence` in the topic trainer. Use the same word in a label and in unrelated prose. Add a test with a different word. The network sees patterns in how a term is used. It doesn't learn a list of game-specific names.

## Training structural roles

`--recover-structure` uses v3. Ordinary named exports use v2. Both versions look at how a value is used, including uses in direct callees. The [collector](examples/role_corpus.rs) reads syntax and identifier hints from [pinned projects](examples/train_cleanup/sources.tsv). It emits one label per distinct, unambiguous set of features. The network sees neither identifiers nor source text.

The counted tables are in the repo, so retraining needs no downloads and takes about 20 seconds on ten cores.

```sh
out=$(mktemp -d)
cargo run --release --offline --example train_roles -- \
    --counted examples/train_roles/corpus "$out/runs" > "$out/roles-v3.bin"
cmp "$out/roles-v3.bin" models/roles-v3.bin
```

To count a different corpus, point the collector at a directory of unpacked crates, such as a Cargo registry's `src/index.crates.io-*`.

```sh
cargo run --release --example role_corpus --features cleanup-training -- --registry "$crates" "$out/corpus"
```

Each row holds a label, its uses, the number of samples and the number of project families that agree. The bundled tables come from 1,257 published crates with 812,521 functions. Only 25,466 values had a clear label. Crates sharing a name prefix stay in one split, and a function body copied between splits counts only in the held-out one.

[Training](examples/train_roles.rs) runs eight seeds for 20 million SGD updates each and keeps the checkpoint with the best validation score. A third of updates draw a role evenly, then a pattern by how many projects support it. A third use generated patterns. The rest replay confident answers from the [previous weights](examples/train_roles/teacher.bin) on random combinations of uses, because Rust syntax never shows most combinations a binary produces. Without replay, the network stopped recognising some dereferenced pointers in real exports.

| 264 held-out crates, one vote per project and pattern | Right | Wrong | Abstained |
|---|---:|---:|---:|
| Previous weights | 632 | 4 | 34 |
| Commonest training label for the same uses | 641 | 11 | 18 |
| Bundled weights | 643 | 6 | 21 |

The gains are in `index` and `shift`. On generated test patterns the new weights name three negatives that the previous ones left alone, out of 3,385. **More data won't move this model much further.** It sees 31 yes-or-no uses, and 693,000 training functions produced only 185 distinct rows. A better role model needs richer inputs. These numbers measure the classifier, not recovery of original names from a fresh binary.

## Training shared views

The [relation model](src/ir/relations/features.rs) scores pairs. The [topic](src/ir/topics.rs) and [role](src/ir/naming.rs) models supply hints for [table names](src/ir/tables/names.rs) and [view names](src/ir/relations.rs). The exporter checks the [lookup and copy](tests/relations.rs) against the IR independently. New naming rules can reuse the shipped weights.

The [trainer](examples/train_relations.rs) generates 2,400 graphs of pools, services, listeners and registries. It labels pairs by the record each function uses. The network gets counts and flags about fields, access order, callback positions and shared references. It never sees the addresses or the words in a string.

```sh
out=$(mktemp -d)
cargo run --release --example train_relations > "$out/relations.bin"
cmp "$out/relations.bin" models/relations.bin
```

One network trains for 100,000 SGD updates on 117,838 pairs. The learning rate is `0.02 / (1 + step / 40000)`. Every 5,000 updates we score 400 separate adapter graphs at a 0.95 cutoff. The highest validation F0.5 selects the weights, favouring precision.

The bundled checkpoint at step 45,000 scored 96.78% precision and 71.78% recall on 37,870 pairs from 800 held-out plugin graphs. Those numbers measure synthetic pairs only. If you tune on those examples, reserve a fresh graph family for the next test. Check the [export rules](REFERENCE.md#structural-recovery) separately.

## Training vector cleanup

The [trainer](examples/train_cleanup.rs) parses local Rust with `syn`. It never builds the input projects or expands their macros. It skips common generated paths and file headers. Use source trees you've checked, and keep whole projects in one split. The trainer trusts the split you supply.

For the bundled weights, put each [pinned source tree](examples/train_cleanup/sources.tsv) under `$src` using its project name. Use the extracted crate root for registry packages and the repository root for games. Only Rust files are needed. The test sample from Veloren covers `common/src/util`, `common/src/comp/body`, `common/systems/src` and `world/src/util`. Package checksums cover the archives. Git checksums cover the sorted `shasum -a 256` listing of the selected Rust files.

```sh
out=$(mktemp -d)
cargo build --release --features cleanup-training --example train_cleanup
trainer="${CARGO_TARGET_DIR:-target}/release/examples/train_cleanup"
"$trainer" "$src/bevy" "$src/bevy_math" "$src/bevy_transform" "$src/cgmath" \
    "$src/ggez" "$src/glam" "$src/jumpy" "$src/macroquad" "$src/mint" \
    "$src/nalgebra" "$src/ultraviolet" "$src/vek" "$src/zemeroth" \
    --valid "$src/fyrox-core" "$src/fyrox-impl" \
    --test "$src/parry3d" "$src/rapier3d" "$src/veloren" > "$out/cleanup.bin" &&
    cmp "$out/cleanup.bin" models/cleanup.bin
```

1. **Labels.** The trainer takes short sums from function tails and local bindings. Names like `dot` or `length_squared` supply weak labels. Other names count as leave alone. It also expands known vector calls to two, three or four lanes. These calls teach the vocabulary and make the combined score optimistic.
2. **Inputs.** The network sees lane count and fractions of products, repeated operands, differences and constants. It sees no identifiers. An expression like `dx * dx + dy * dy` looks like squared length unless the differences are visible. The IR check can follow local subtraction slots.
3. **Selection.** One seeded network takes 100,000 class-balanced updates at `0.02 / (1 + step / 20000)`. Every 2,000 updates the trainer measures mean recall across labels present in validation. It keeps the earliest best checkpoint and scores the test projects afterwards. The bundled run selected step 18,000. Its 277 rows produced only 22 distinct feature vectors. Fyrox supplied no squared-distance labels.
4. **Evaluation.** Read the scalar-only matrix separately. Rows are source labels and columns are predictions, both ordered leave alone, dot, squared length, squared distance. The rule baseline always chooses the most specific matching arithmetic shape. Use separate files with real scalar implementations as a second `--test` set. A label match measures naming agreement. [Generated Rust tests](tests/cleanup.rs) check result bits, read order and fault prefixes independently.

The standard test split contains no explicitly named scalar positives. Repeat the command with the [scalar holdout](examples/train_cleanup/scalar.tsv) files as the arguments after `--test`. They come from separate packages and were chosen to include explicit implementations. Check the SHA-256 of each file before comparing runs.

| Scalar-only label | Examples | Rule matches | Network matches |
|---|---:|---:|---:|
| Leave alone | 51 | 30 | 31 |
| Dot | 20 | 20 | 20 |
| Squared length | 7 | 7 | 7 |
| Squared distance | 5 | 1 | 1 |

The model avoids one extra rewrite on this sample. The four missed distances look like squared lengths at the final expression. This small, deliberately selected set gives no estimate of overall readability.

To add a new idiom, change the label miner and shared features, then add a [checked lowering](src/ir/cleanup.rs) and a differential test before replacing the weights. Keep the original arithmetic available whenever the check fails.

## Training x87 proposals

The exporter asks for one signature after ordinary lifting fails on the x87 stack. The [verifier](REFERENCE.md#learned-reconstruction) still checks every proposal. Training and Clang are offline only.

```sh
out=$(mktemp -d)
cargo build --release --offline --features proposal-study --example proposal_study
study="${CARGO_TARGET_DIR:-target}/release/examples/proposal_study"
"$study" "$out/corpus" &&
    "$study" --scalar "$out/corpus" "$out/run" &&
    cmp models/proposals.bin "$out/run/selected.bin"
```

1. [Generate C](examples/proposal_study/compiler.rs) from 31 families. Clang builds freestanding i386 objects at `-O0`, `-O1`, `-O2`, `-O3` and `-Os` with SSE disabled. Set `CLANG` to choose another compiler executable. The reference run used Apple Clang 21. Keep entire families together across optimisation levels, skip relocated bodies and remove duplicate machine code across all three splits.
2. Start one 32-unit network on [synthetic examples](examples/train_proposals.rs). The first 400,000 single-example SGD updates reproduce the synthetic reference. For the remaining 4.6 million, draw 30% from compiled scalar returns and 70% from the synthetic stream, including nonstandard inputs and negatives. The learning rate is `0.015 / (1 + 0.09 × epoch)` with 10,000 updates per epoch.
3. Every 100,000 updates, calculate the mean of three F1 scores on compiled scalar returns, unusual stack shapes and mixed examples. Keep the earliest best checkpoint. The scalar subset approximates which compiled functions need help. The full compiler test still includes balanced functions. Test scores never select a checkpoint.
4. Read `validation.tsv`, `selected.txt` and `test.tsv`. A hit needs the exact nonempty signature. Compare against both a fixed one-return guess and the synthetic reference. Check accepted entries by address and [replay](src/verify.rs) new exports independently. High recall can come with more rejected proposals.

The [76 features](src/binary/proposals.rs) count 15 operation classes, encode the first three and last operations and count calls the trace couldn't follow. The trace spans at most 256 instructions and four distinct direct helpers. Labels 0–8 encode `3 × inputs + outputs`. Label 9 covers unsupported shapes. No x87 evidence, labels 0 or 9, or a score below 0.20 yield no proposal.

### Comparing training data

```sh
"$study" "$out/corpus" "$out/comparison" path/to/training-image
```

Omit image paths for a compiler-only comparison against synthetic training. Supply XBE, PE32 or ELF32 paths to add an archive run. The [offline teacher](src/binary/teacher.rs) checks eight signatures on isolated functions and keeps a result only when exactly one passes. It drops contradictory feature vectors and counts duplicates once. These are weak labels. Keep whole projects out for evaluation and watch for shared library code.

The comparison uses all compiled labels, including balanced functions. Its validation scores and the scalar run's scores describe different populations. The comparison also tries a wider network. Its 64-unit weights won't fit the bundled 32-unit reader. Only the scalar run reproduces the 11,176-byte bundled weights. No archive is used in that run.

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

## Learning a function encoder

[The encoder](src/retrieval/encoder.rs) learns to match a function compiled at `-O0` to the same function at `-O2`. It can suggest matches for manual review. It never transfers names or changes generated code.

[The corpus script](examples/train_encoder/corpus.sh) needs Bash, Clang, Zig's musl headers, ld.lld, curl, shasum and bsdtar. Use `MUSL_HEADERS` to point directly at Zig's `libc/include` directory. [The manifest](examples/train_encoder/sources.tsv) pins 522 C translation units across 30 open-source projects by archive digest. Pass an optional second directory containing `<project>.tar` archives for offline builds. **Never run the linked fixtures.** They have no startup code or external implementations.

```sh
work=$(mktemp -d)
bash examples/train_encoder/corpus.sh "$work/corpus"
cargo build --locked --release --example train_encoder --features domain-training
enc="${CARGO_TARGET_DIR:-target}/release/examples/train_encoder"
images="$work/corpus/images"
"$enc" train "$images" "$work/run"
"$enc" test "$images" "$work/run"
"$enc" match "$work/run" "$images/flac.0.elf" "$images/flac.2.elf" > "$work/matches.tsv"
```

[Matching](examples/train_encoder/matcher.rs) reads the checkpoint, validation margin and two stripped i386 ELF images with the supported LLD unwind format. It needs no maps. The shortlist contains up to five target addresses in cosine order. `review` requires mutual first place and a sufficient lead over the runner-up in both directions. Everything else gets `abstain`. A similarity score cannot establish behavioural equivalence.

1. Shuffle code sections separately for each build. [Decode each view](examples/train_encoder/data.rs) and construct the graph before reading the linker map. The input object and function section supply the training label. Require 12 decoded instructions on both sides. Exclude identical pairs and repeated input vectors in train, validation, test order.
2. Embed mnemonics, hashed operand shapes and ordered mnemonic pairs. Square-root the counts and normalise each sparse vector. Neighbours share calls, callers, callees or fixed data. Project their pooled embedding through a learned 32 × 32 matrix, add the body embedding and normalise again.
3. [Train](examples/train_encoder/main.rs) one shared table and message matrix for 100,000 updates. Sample projects proportional to pair count. Each batch contains six distinct pairs from one project. Minimise cross-entropy in both directions on the cosine matrix scaled by 12. SGD uses `0.012 / (1 + step / 20000)`.
4. Train on 17 projects and check five separate projects every 10,000 steps. Keep the earliest highest project-mean reciprocal rank. Use the smallest 0.01-spaced mutual margin with at least 30 validation flags and 90% observed precision on paired queries. If none qualifies, abstain everywhere. The eight test projects play no part in selection.

| Report | Question |
|---|---|
| `retrieval.tsv` | With one known counterpart per query, how do the old statistics, raw tokens, random embeddings, body-only and graph embeddings compare? |
| `full-pool.tsv` | Can each paired query find its counterpart among all eligible targets? How often does the next, unrelated project trigger a review? |
| `all-queries.tsv` | What happens when queries can also have no eligible counterpart? |
| `modules.tsv` | Does weighting graph edges by embedding similarity improve same-object pair F1? Tune resolution and exponent on validation alone. |

`encoder.bin` contains 8,192 rows of 32 little-endian floats followed by the message matrix in row order. Each of the three token families has 2,048 slots. The last 2,048 rows are unused. Keep `margin.txt` with the weights. Changes to token IDs, normalisation or graph rules require retraining.

### When to suggest a match

[Refine](examples/train_encoder/refine.rs) freezes the selected encoder. One 48 → 32 → 2 classifier learns two questions. Does this candidate match the query? Do two linked functions come from the same translation unit? Both outputs are for inspection. The exporter never reads this checkpoint.

```sh
"$enc" refine "$images" "$work/run" "$work/pairs" 300000
bash examples/train_encoder/corpus.sh "$work/holdout" "$work/downloads" fresh
held="$work/holdout/images"
"$enc" audit "$held" "$work/pairs"
"$enc" review "$work/pairs" "$held/libuv1.0.elf" "$held/libuv1.2.elf"
"$enc" group "$work/pairs" "$held/libuv1.2.elf"
```

The optional final argument sets the number of classifier updates (default 200,000). Each run replays the seeded trajectory from the frozen encoder. The run directory holds the lowest-loss checkpoint. `last/` holds the final update with its own validation cutoff. Pass either directory to `review`, `group` or `audit`.

- **Inputs.** Compare instruction shapes, graph neighbours, small immediates and possible field offsets. Score up to five encoder candidates per query using forward and reverse margins and neighbourhood agreement. The group task uses the same body comparisons plus call and data relationships.
- **Training.** Keep all eligible queries, including repeated bodies and queries missing a counterpart. Label candidates by exact object and section. Add the best match from the next unrelated training project as a negative. Sample uniformly across task and class for each SGD update at `0.012 / (1 + step / 60000)`. Keep the earliest minimum balanced validation log loss, checked every 10,000 updates and at the final step.
- **Review.** Rank by the positive class score. Multiply the winner's score by one minus the runner-up's. Abstain on ties and singletons. Only the unique highest scoring query can claim each target. Pick the lowest 0.001-spaced cutoff giving at least 30 flags, 90% observed precision and at most 1% unrelated flags on validation. Otherwise abstain everywhere. The score is a ranking signal. It offers no guarantee on a new binary.
- **Groups.** Tune resolution and edge power on validation by mean same-file pair F1. `learned_group` reweights existing edges. [`extended_group`](examples/train_encoder/affinity.rs) separately adds up to six mutual neighbours per function across disconnected components using rare shared features. Both are experimental. A group ID is a representative address. It carries no ownership guarantee.

[The independent manifest](examples/train_encoder/fresh.tsv) pins 126 translation units from nine other projects. `audit.tsv` compares both matchers over all eligible queries. `audit-ranking.tsv` counts correct suggestions at equal review budgets before applying the cutoff. It reports tied scores together. `audit-queries.tsv` records errors and the correct candidate's original rank (zero for absent or outside the shortlist). `audit-groups.tsv` counts all labelled optimised functions on multi-file projects, including those with no unoptimised counterpart. Compare correct and false pairs as well as F1.

Run the same projects at `-Os` with another section shuffle using `fresh-size` in place of `fresh`. The output still uses the `.2` target slot. Copy the run directory before calling `audit` again to keep both sets of reports. Only training and auditing read maps. Keep `encoder.bin`, `margin.txt`, `pair.bin` and `pair-settings.txt` together. The `refine` pair file starts with `OXPAIR01` and stores little-endian floats in [MLP parameter order](src/mlp.rs). Retrain if features, the encoder or graph construction change.

### Expanding the shortlist

```sh
bash examples/train_encoder/corpus.sh "$work/extra" "$work/downloads" train-o1
"$enc" refine-wide "$images" "$work/run" "$work/wide" 300000 "$work/extra/images"
"$enc" audit "$held" "$work/wide"
"$enc" review "$work/wide" "$held/libuv1.0.elf" "$held/libuv1.2.elf"
```

[Structural search](src/retrieval/structure.rs) keeps the original five graph candidates, appends up to twelve matches from rare shared features, then adds up to five body-only neighbours. Each target appears once. The index counts features in the two stripped images. It compares operand shapes, small constants, field widths and offsets, index scales and fingerprints of printable strings referenced in `.rodata`. The classifier also compares instruction, branch, call and field access counts. The 16 edge inputs double as structural inputs on match rows. Task indicators distinguish the two uses.

`train-o1` compiles just the 17 training projects at `-O0` and `-O1` with another section shuffle. The optional last directory adds those examples to training. Omit it for the original compiler mix. Validation stays on the five original `-O0` / `-O2` project pairs.

`refine-wide` checks every 10,000 updates and at the final step. It picks the highest validation average precision among checkpoints with a qualifying cutoff. The ranking pools the unrelated searches with the real ones, counts tied scores together and gives zero credit for missed counterparts. If no checkpoint qualifies, the highest average precision wins and the model abstains on every query. `pair-validation.tsv` logs both loss and ranking metrics.

The `OXPAIR02` header selects this search automatically in `review`, `audit` and `audit-test`. In `audit-queries.tsv`, ranks above five identify candidates added by the wider search. Use `audit-test "$images" RUN` for the eight original test libraries. Each audit writes the same report names, so use separate copies of the checkpoint directory. The export command shares the [ranking implementation](src/retrieval/ranker.rs). It writes suggestions to [matches.tsv](REFERENCE.md#matching-two-builds).

The bundled pair classifier used 300,000 updates with the encoder frozen. Validation selected step 90,000 at a cutoff of 0.527. Keep the three files together when updating the checkpoint. Only the first line of the settings file controls review. The remaining lines are offline grouping parameters.

```sh
cp "$work/wide/encoder.bin" models/reference-encoder.bin
cp "$work/wide/pair.bin" models/reference-pair.bin
cp "$work/wide/pair-settings.txt" models/reference-settings.txt
cargo test --release --features domain-training --example train_encoder --test binary
```

Before accepting new weights, compare the first four columns of `matches.tsv` with `review` on the same pair, excluding headers. Check the generated Rust against an export without matching. Count application functions separately from any linked runtime when scoring with linker maps.

### Whole executable check

[Run the benchmark](examples/train_encoder/bench_export.sh) from the repo root with Clang, Zig, LLD and the corpus tools above. It downloads the pinned `tree` 2.1.0 archive or takes a local tarball as the second argument. It never runs the guest.

```sh
cargo build --locked --release --bin oxidise
bash examples/train_encoder/bench_export.sh "$work/tree"
```

The script compiles two stripped i386 executables with independently shuffled code sections. It compares normal discovery with unwind seeds, checks that adding the matcher leaves generated Rust unchanged and runs `cargo check`. Only then does it read the linker maps. It scores unique object and function section pairs in application code. A correct address can still point at an unlifted function. Linked runtime functions count only in the source location check.

## Guessing a domain from machine code

The [domain experiment](examples/train_domains/main.rs) runs offline. Its four labels describe whole libraries. A memory allocator in a codec inherits the codec's label. The exporter never loads these weights.

```sh
work=$(mktemp -d)
sh examples/train_domains/fetch.sh "$work/archives"
cargo run --locked --release --example train_domains --features domain-training -- "$work/archives" "$work/run"
```

[The manifest](examples/train_domains/sources.tsv) pins 48 Debian i386 packages by SHA-256. The script needs curl, shasum and bsdtar. To work offline, pass a second directory containing packages named `<package>.deb`. Only the specified static archive is extracted. Keep the archives outside the repo.

- Split by source project. Train on 28, select on eight, then open the final 12. Earlier splits keep the first occurrence of each distinct feature vector.
- [ELF symbols](examples/train_domains/archive.rs) bound functions and resolve edges within one archive. [48 instruction statistics](src/retrieval/features.rs) exclude symbol names, addresses and literal values. Reject invalid bodies and those shorter than 12 instructions.
- Train one 48 → 32 → 4 network for 400,000 updates. Sample a domain, project and function uniformly in turn. Use 1/8 feature dropout and a learning rate of `0.02 / (1 + step / 50000)`. Output order is image, compression, text, audio.
- Check every 100,000 updates. Pick the earliest best validation score for combined calls and shared data. `selected.txt` points to the winning step. Each `<step>.bin` holds 6,800 bytes in the [shared format](#weight-format).

[Scoring](examples/train_domains/score.rs) averages accuracy by project, then by domain. `test.tsv` compares a function alone with a 50/50 blend of its prediction and the mean of its neighbours. Calls work both ways. Skip callees with over 16 callers and data with over 16 users. The random control draws as many peers from the same library. The last two columns count correct predictions on linked functions.

`components.tsv` also compares a single vote per connected group with 100 shuffles preserving group sizes. It excludes isolated functions. Each member counts once. Libraries have a single weak label, so even random groups get an advantage. Check the per-project results before trusting a gain.

Run `cargo test --locked --features domain-training --example train_domains -- --include-ignored` with Clang's i386 ELF target to include the relocation fixture.

## Recovering module boundaries

The [group benchmark](examples/train_groups/main.rs) asks whether two functions came from the same object file. An object is a proxy for a source module. Inlining and templates blur the boundary. The experiment leaves the exporter and its bundled weights alone.

Continue with `$work` from [the domain run](#guessing-a-domain-from-machine-code). The [link script](examples/train_groups/link.sh) needs `ld.lld`. It builds stripped i386 analysis fixtures and separate linker maps. **Never run these fixtures.** They have no startup code and unresolved external calls.

```sh
sh examples/train_groups/link.sh "$work/archives" "$work/elf"
cargo build --locked --release --example train_groups --features domain-training
groups="${CARGO_TARGET_DIR:-target}/release/examples/train_groups"
"$groups" train "$work/elf" "$work/groups"
"$groups" test "$work/elf" "$work/groups" "$work/run/$(cat "$work/run/selected.txt").bin"
```

- [Read the stripped ELF](src/retrieval/stripped.rs). Unwind records supply candidate ranges. This tests grouping on decodable bodies with unwind information. It doesn't measure function discovery.
- [Build edges](src/retrieval/graph.rs) from direct calls, common callers and callees, and observed data accesses. Suppress hubs above 16 users. Addresses serve as keys. The reader rejects symbol tables. Only the evaluator and training labels use maps.
- Sample a same-object or different-object edge with equal probability, then sample a project and edge uniformly within that class. Train a 16 → 24 → 2 network for 400,000 updates with a learning rate of `0.015 / (1 + step / 80000)`.
- Merge mutually preferred neighbours when their combined edge weight exceeds the expectation from their weighted degrees. Validate every 100,000 steps. Choose the checkpoint, resolution and score exponent with the highest mean pairwise F1 on multi-object validation projects. Tune the equal-weight baseline separately. `selected.txt` records those four values in order.

| Output | What to check |
|---|---|
| `validation.tsv` | Power zero gives every edge equal weight. |
| `test.tsv` | Pair counts include disconnected functions. Compare uncut components, equal weights and 50 edge-score shuffles. The last columns count domain votes and writer evidence. A pure group contains only functions from the object's defining file. |
| `mixed.tsv` | Each fixture combines four held-out libraries and shuffles code sections. Compare individual domain votes with group votes, equal-weight grouping and 50 shuffles of eligible group assignments. These are the same test projects in a second layout. |

To inspect an existing export, run `"$groups" report "$work/groups" path/to/workspace "$work/review"`. The [report reader](examples/train_groups/reports.rs) uses only entry IDs, calls and complete fixed-address observations. `groups.tsv` lists members. `links.tsv` lists distinct calls across groups. `owners.tsv` proposes a group when all observed writers agree and lists read-only consumers. These are hypotheses. Aliases, indirect writes and missing callers can change the answer. The report never edits the workspace.

## Studying function verbs

[This study](examples/train_encoder/verbs.rs) asks whether machine code alone can suggest names like `get`, `init` or `destroy`. The exporter doesn't use it yet. Labels come from verbs in open-source C function names. Inputs are instruction bags plus [facts](examples/train_encoder/facts.rs) about each function, its callees and its callers, such as what it returns, what it stores and the words in strings it mentions.

```sh
"$enc" verbs "$work/corpus/images"
FRESH=path/to/other/images "$enc" verbs "$work/corpus/images"
```

The first form cross-validates over whole projects. The second scores projects that never train or set a cutoff. We tuned on 496 projects, then scored 282 fresh ones with 19,980 optimised functions, 7,640 of which had a listed verb.

| Target precision | Named | Right | Precision |
|---|---:|---:|---:|
| 0.7 | 549 | 406 | 74.0% |
| 0.8 | 198 | 169 | 85.4% |
| 0.9 | 61 | 56 | 91.8% |

**It names about 1% of functions at 85% precision.** On the tuning projects, most confident names were `destroy` or `create`. Names like `kv_finish` counted as wrong until the verb list covered them, so check the label list before blaming the network.

## Retrain one

Run from the repo root. Pull the existing files first because the library embeds them at compile time. Cargo needs its dependencies cached for `--offline`.

```sh
git lfs pull
out=$(mktemp -d)
cargo run --release --offline --example train_topics > "$out/topics.bin" &&
    cmp models/topics.bin "$out/topics.bin"
```

With unchanged sources and the same toolchain and platform, expect a byte match. A different math library can change floating-point results. To [check the other models trained from scratch](REFERENCE.md#rebuilding-the-models), run the loop in the reference.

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

The function encoder has its own format [above](#learning-a-function-encoder). [The shared CPU trainer](src/mlp.rs) uses one ReLU hidden layer. Placement uses paired weight perturbations. The other trainers use softmax cross-entropy with single-example SGD. The base rate is 0.015 unless specified above. The island and placement trainers use disjoint counter streams. The other trainers use fixed xorshift seeds. Only placement starts from saved weights. The proposal study, domain experiment and group benchmark write checkpoints and reports to a new directory. The other trainers write weights to stdout and diagnostics to stderr.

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

The separate [expression](src/synth.rs), [hybrid](src/hybrid.rs) and [guided trace](src/trace.rs) searches train small operation rankers in memory from synthetic observations. They don't read or update the bundled weights.

## Paired Rust structure experiment

The Rust pair experiment workflow builds the checksum-pinned projects in
[projects.tsv](examples/train_pairs/projects.tsv) for i686 Linux at speed
and size optimisation, plus i586 with frame pointers at optimisation level 2. Each family belongs to one split. The collector
uses debug locations and function names as labels, rejects ambiguous source
ranges and repeated text addresses, then joins those labels to the stripped
binary export by entry. It never executes the linked binaries. The runner
keeps the paired syntax trees locally for the job only. No game inputs are
used to train or tune this model.

The trainer removes identical clean block token streams crossing splits
and counts each remaining block once per optimisation. Nine binary models
predict source constructs from recovered syntax, with thresholds selected
on the validation projects. A threshold of 2 disables a label with too
little support. The test table compares predictions to simply detecting
the construct in recovered Rust. Neither classifier F1 nor a source match
establishes semantic equivalence. The data measures LLVM x86 recovery,
not generalisation to other compilers. Only exported, matched functions
contribute to the scores.

Use the artifact's checkpoint on a separate local export for suggestions.
Keep private inputs and suggestions outside the repository.

```sh
target/release/examples/train_pairs suggest "$checkpoint" "$export" > "$private/suggestions.tsv"
```

The output is advisory. It never edits Rust or replaces bundled models.

The trainer records validation F1 at 30 passes over the training split
and at 100,000, 200,000 and 400,000 single-example updates per classifier
in `validation.tsv`. Each label keeps its earliest best validation checkpoint
and cutoff. Only that checkpoint scores the test projects. Optimisation
variants of one function are correlated observations.

For private inference the reader workflow also builds a WASI executable.
Run `bash examples/train_pairs/read.sh READER.wasm CHECKPOINT_DIR EXPORT`
with Node 24. Redirect output to a private file.

Collection runs three separate projects at a time. Reports separate the
test projects and compiler profiles. The i586 profile varies both the
instruction set and frame pointers, so a change in score cannot be
attributed to either factor in isolation. Geometry (kurbo) and audio
(hound) serve as fresh test projects alongside font parsing (ttf-parser).
