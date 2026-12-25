#!/bin/bash
# A whole executable outside the matcher corpus. Never run either guest.
set -euo pipefail
export LC_ALL=C
bin=${CARGO_TARGET_DIR:-target}/release/oxidise
bin="$(cd "$(dirname "$bin")" && pwd)/oxidise"
test -x "$bin"
mkdir "${1:?usage: bench_export.sh NEW_DIR [TREE_TARBALL]}"
root=$(cd "$1" && pwd)
if [[ -n ${2:-} ]]; then
    archive=$2
else
    archive="$root/tree.tar.gz"
    curl -fsSL --retry 2 https://deb.debian.org/debian/pool/main/t/tree/tree_2.1.0.orig.tar.gz -o "$archive"
fi
digest=$(shasum -a 256 < "$archive")
test "${digest%% *}" = 0160c535bff2b0dc6a830b9944e981e3427380f63e748da96ced7071faebabf6
mkdir "$root/src"
bsdtar -xf "$archive" -C "$root/src" --strip-components=1
inc=${MUSL_HEADERS:-$(zig env | awk -F'"' '/[.]lib_dir = /{print $2;exit}')/libc/include}
export ZIG_GLOBAL_CACHE_DIR="$root/cache" ZIG_LOCAL_CACHE_DIR="$root/work"
cd "$root/src"
for opt in 0 2; do
    mkdir "$root/obj$opt"
    for src in *.c; do
        clang -target i386-linux-musl -nostdlibinc -isystem "$inc/x86-linux-musl" -isystem "$inc/generic-musl" \
            -std=c11 -D_LARGEFILE64_SOURCE -D_FILE_OFFSET_BITS=64 -O"$opt" -ffunction-sections \
            -funwind-tables -fno-stack-protector -fno-pic -c "$src" -o "$root/obj$opt/$src.o"
    done
done
# Use Zig to build the static runtime, then ask LLD for maps independently.
cd "$root"
zig cc -target x86-linux-musl -static -fno-pic -no-pie -v -Wl,--eh-frame-hdr obj0/*.o -o bootstrap.elf 2>link.log
# Zig caches both an intermediate object and the final startup object.
crt=$(awk '/bootstrap[.]elf/ {for (i=1;i<=NF;i++) if ($i ~ /\/crt1[.]o$/) print $i}' link.log)
test -f "$crt" || { echo "Cannot identify startup object in link.log" >&2; exit 1; }
for opt in 0 2; do
    ld.lld -m elf_i386 -static --no-relax --eh-frame-hdr -s "--shuffle-sections=.text*=$((9100+opt))" \
        --Map="tree.$opt.map" "$crt" obj"$opt"/*.o cache/o/*/libc.a cache/o/*/libzigc.a \
        cache/o/*/libcompiler_rt.a -o "tree.$opt.elf"
done
flags=(--recover-structure --bridge-calls --hooks --learned-cleanup --learned-reconstruction)
"$bin" binary tree.2.elf "${flags[@]}" --out baseline
"$bin" binary tree.2.elf "${flags[@]}" --unwind-entries --out control
"$bin" binary tree.2.elf "${flags[@]}" --unwind-entries --match-reference tree.0.elf --out recovered
diff -ru -x matches.tsv -x README.md control recovered
cargo check --manifest-path recovered/Cargo.toml --workspace --offline --target-dir "$root/check"
# Maps enter only here. Score application sections separately from musl.
awk '
function addr(s) { return substr("00000000" s, length(s)+1) }
FILENAME == ARGV[1] || FILENAME == ARGV[2] {
    if ($5 ~ /^obj[02]\/.*\.o:\(\.text\..+\)$/ && $3 != "0") {
        id=addr($1)
        name=substr($5,6)
        if (FILENAME == ARGV[1]) { ref[id]=name; sources[name]++ }
        else { target[id]=name; targets[name]++; total++ }
    }
    next
}
FNR == 1 { next }
FILENAME == "baseline/entries.tsv" || FILENAME == "recovered/entries.tsv" {
    if ($1 in target) {
        found[FILENAME]++
        if ($2 != "skipped") emitted[FILENAME]++
        if ($2 == "emitted") pure[FILENAME]++
    }
    next
}
$5 != "" {
    file="recovered/" $7
    for (i=1; i<=$8; i++) if ((getline line <file) <= 0) { bad++; break }
    close(file)
    sub(/^.*::/, "", $5)
    if (!index(line, "fn " $5)) bad++
    linked++
}
$1 in ref {
    eligible++
    if ($2 == "review") {
        suggested++
        if ($5 != "") app_links++
        if (($3 in target) && target[$3] == ref[$1] && sources[ref[$1]] == 1 && targets[ref[$1]] == 1) {
            correct++
            if ($5 != "") usable++
        }
    }
}
END {
    if (!total || !eligible || bad) exit 1
    print "application starts",total
    for (i=0; i<=1; i++) {
        path=(i ? "recovered" : "baseline") "/entries.tsv"
        print path,"discovered",found[path]+0,"emitted",emitted[path]+0,"host-free",pure[path]+0
    }
    print "application queries",eligible,"suggested",suggested+0,"correct",correct+0,"linked",app_links+0,"correct links",usable+0
    print "source locations checked including runtime",linked+0
}' tree.0.map tree.2.map FS='\t' baseline/entries.tsv recovered/entries.tsv recovered/matches.tsv
