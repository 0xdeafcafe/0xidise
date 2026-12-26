#!/usr/bin/env bash
# Execute only on an isolated Linux runner. Never run the linked corpus.
set -euo pipefail
root=$1
# Corpus crates may pin a different toolchain without the installed x86 targets.
export RUSTUP_TOOLCHAIN="$(rustup show active-toolchain | cut -d" " -f1)"
bin=$PWD/target/release
mkdir -p "$root"
if [[ $# == 1 ]]; then
  for arch in i686 i586; do
    echo "pub fn link_support() {}" | rustc --target "$arch-unknown-linux-gnu" --crate-type staticlib - -o "$root/$arch.a"
  done
  xargs -P 3 -n 4 bash "$0" "$root" < examples/train_pairs/projects.tsv
  exit
fi
split=$2 name=$3 version=$4 checksum=$5
project="$root/$split/$name"
mkdir -p "$project/src"
curl -fsSL --retry 3 "https://static.crates.io/crates/$name/$name-$version.crate" -o "$project/archive"
echo "$checksum  $project/archive" | sha256sum -c -
tar xzf "$project/archive" -C "$project/src" --strip-components=1
for opt in 2 s i586; do
  arch=i686 level=$opt frame=no
  if [[ $opt == i586 ]]; then arch=i586 level=2 frame=yes; fi
  target=$arch-unknown-linux-gnu
  out="$project/$opt"
  mkdir "$out"
  (
    cd "$project/src"
    CARGO_PROFILE_RELEASE_LTO=false CARGO_TARGET_DIR="$out/build" cargo rustc --lib --locked --release --target "$target" \
      -- --emit=obj="$out/project.o" -C codegen-units=1 -C link-dead-code -C debuginfo=2 \
      -C opt-level="$level" -C force-frame-pointers="$frame" -C relocation-model=static
  )
  (
    cd "$out"
    shopt -s globstar nullglob
    # Keep the project object and resolve its imports with the matching Rust runtime.
    echo "int main(void){return 0;}" | gcc -m32 -no-pie -x c - -x none project.o -Wl,--start-group build/**/*.rlib "$root/$arch.a" -Wl,--end-group -lm -ldl -lpthread -o labeled
    nm -n --defined-only labeled | awk '$2 ~ /^[tT]$/ {print $1}' | uniq -u > addresses
    addr2line -e labeled -f -C < addresses | paste - - | paste addresses - > locations.tsv
    awk -F '\t' -v root="$project/src/" 'index($3,root)==1 {print $1}' locations.tsv > entries
    test -s entries
    strip --strip-all -o rough.elf labeled
    cargo clean --manifest-path "$project/src/Cargo.toml" --target-dir "$out/build"
    "$bin/oxidise" binary rough.elf --out export --entries entries --bridge-calls
    "$bin/examples/train_pairs" pair "$project/src" "$out"
  )
done
