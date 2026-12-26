#!/usr/bin/env bash
# read.sh READER.wasm CHECKPOINT_DIR PRIVATE_EXPORT > predictions.tsv
set -euo pipefail
umask 077
node --input-type=module - "$@" <<'JS'
import { WASI } from 'node:wasi';
import { readFileSync, realpathSync } from 'node:fs';
const [, , wasm, model, input] = process.argv;
const wasi = new WASI({
  version: 'preview1',
  args: ['train_pairs','suggest','/model/structure.bin','/export'],
  preopens: {'/model':realpathSync(model),'/export':realpathSync(input)}
});
const mod = await WebAssembly.compile(readFileSync(wasm));
process.exitCode = wasi.start(await WebAssembly.instantiate(mod, wasi.getImportObject()));
JS
