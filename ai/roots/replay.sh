#!/bin/sh
# Use replay16m's RNG, memory, imports and comparison against vt2's lifted
# functions. All generated code and the link target live in scratch.
set -eu
cd "$(dirname "$0")"
K=${K:-$(cd ../../.. && pwd)}
r="$K/replay16m"
t=$(mktemp -d "$TMPDIR/roots.XXXXXXXX")
mkdir -p "$t/src" "$t/lifted/src" "$RUSH_KEEP/replay"
ln -s "$r/image.bin" "$t/image.bin"
cp "$K/7628c9ff/Cargo.toml.replay" "$t/Cargo.toml"
cp "$K/7628c9ff/Cargo.lock.replay" "$t/Cargo.lock"
cp "$K/7628c9ff/Cargo.toml.lifted" "$t/lifted/Cargo.toml"
sed -n '18041,18048p' "$r/src/owners.rs" > "$t/src/owners.rs"
sed -n '1,1278p;51949,51951p' "$r/src/main.rs" > "$t/src/main.rs"
echo 'fn local_layout(_:u32)->Option<(u32,LocalInitializer)>{None}' >> "$t/src/main.rs"
sed '/^pub fn sub_/,$d' "$r/lifted/src/lib.rs" > "$t/lifted/src/lib.rs"
sed -n '51249,51250p' "$r/src/main.rs" > "$t/main"
: > "$t/src/list.rs"
for file in g_*.rs; do
    echo "#[path=\"$PWD/$file\"] mod ${file%.rs};" >> "$t/src/list.rs"
done
for id in "$@"; do
    echo "pub fn sub_$id (" >> "$t/matches"
    echo "include!(\"$PWD/cases/$id.rs\");" >> "$t/src/list.rs"
    echo "run(&only,\"$id\",0x$id,0,case_$id);" >> "$t/main"
done
echo '}' >> "$t/main"
cat "$t/main" >> "$t/src/main.rs"
rg -Ff "$t/matches" "$K/vt2/out/lifted-all.txt" > "$t/lifts"
for id in "$@"; do
    code="$t/lifted/src/lib.rs"
    if test -f "imports/$id.rs"; then
        echo "mod bridge$id {" >> "$code"
        cat "imports/$id.rs" >> "$code"
    fi
    if ! grep "^pub fn sub_$id " "$t/lifts" >> "$code"; then
        grep "^pub fn sub_$id " "$K/89b057d8/whole19/out/lifted-all.txt" >> "$code"
    fi
    if test -f "imports/$id.rs"; then
        echo "} pub use bridge$id::sub_$id;" >> "$code"
    fi
done
cd "$t"
RUSTC_WRAPPER= cargo build --offline --release -j1
export logdir="$RUSH_KEEP/replay"
printf '%s\n' "$@" | xargs -P2 -n1 sh -c '
    id=$1
    REPLAY_PLAIN=1 nice -n 15 timeout -k 2 45 ./target/release/replay "$id" > "$logdir/$id.txt" 2>&1 || exit 1
    tail -1 "$logdir/$id.txt"
' sh
