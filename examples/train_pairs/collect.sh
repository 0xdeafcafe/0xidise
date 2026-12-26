#!/usr/bin/env bash
# Execute only on an isolated Linux runner. Never run the linked corpus.
set -euo pipefail
root=$1
bin=$PWD/target/release
target=i686-unknown-linux-gnu
mkdir -p "$root"
echo "pub fn link_support() {}" | rustc --target "$target" --crate-type staticlib - -o "$root/support.a"
while IFS=$'\t' read -r split name version checksum; do
  project="$root/$split/$name"
  mkdir -p "$project/src"
  curl -fsSL --retry 3 "https://static.crates.io/crates/$name/$name-$version.crate" -o "$project/archive"
  echo "$checksum  $project/archive" | sha256sum -c -
  tar xzf "$project/archive" -C "$project/src" --strip-components=1
  crate=${name//-/_}
  for opt in 2 s; do
    out="$project/$opt"
    mkdir "$out"
    (
      cd "$project/src"
      CARGO_TARGET_DIR="$out/build" cargo rustc --lib --locked --release --target "$target" \
        -- --emit=obj -C codegen-units=1 -C link-dead-code=yes -C debuginfo=2 \
        -C opt-level="$opt" -C relocation-model=static
    )
    (
      cd "$out"
      deps="build/$target/release/deps"
      # Keep the project object and resolve its imports with the matching Rust runtime.
      echo "int main(void){return 0;}" | gcc -m32 -no-pie -x c - -x none "$deps/$crate"-*.o  -Wl,--start-group "$deps"/*.rlib "$root/support.a" -Wl,--end-group -lm -ldl -lpthread -o labeled
      nm -n --defined-only labeled | awk '$2 ~ /^[tT]$/ {print $1}' | uniq -u > addresses
      addr2line -e labeled -f -C < addresses | paste - - | paste addresses - > locations.tsv
      awk -F '\t' -v root="$project/src/" 'index($3,root)==1 {print $1}' locations.tsv > entries
      test -s entries
      strip --strip-all -o rough.elf labeled
      "$bin/oxidise" binary rough.elf --out export --entries entries --bridge-calls
      "$bin/examples/train_pairs" pair "$project/src" "$out"
    )
  done
done < examples/train_pairs/projects.tsv
