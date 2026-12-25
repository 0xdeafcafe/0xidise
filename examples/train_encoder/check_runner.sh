#!/bin/bash
# After bench_export.sh. Only the native source build and generated Rust are run.
set -euo pipefail
export LC_ALL=C
root=$(cd "${1:?usage: check_runner.sh BENCH_DIR NEW_DIR}" && pwd)
mkdir "${2:?provide a fresh results directory}"
out=$(cd "$2" && pwd)
bin=${CARGO_TARGET_DIR:-target}/release/oxidise
native="$out/native"
clang -std=c11 -O2 -D_DARWIN_C_SOURCE -D_DEFAULT_SOURCE "$root"/src/*.c -o "$native"
ctype=C.UTF-8
if [[ $(uname -s) == Darwin ]]; then ctype=en_US.UTF-8; fi
bad=0
run_case() {
    local label=$1 kind status stream
    shift
    for kind in native guest; do
        status=0
        env -i LC_CTYPE="$ctype" LC_COLLATE=C "${!kind}" "$@" < "$log/input" > "$log/$label.$kind.out" 2> "$log/$label.$kind.err" || status=$?
        printf '%s\n' "$status" > "$log/$label.$kind.code"
    done
    # Capture visited blocks separately, leaving stderr clean for comparison.
    status=0
    env -i OX_CHECK=1 OX_BLOCKS=1 "$guest" "$@" < "$log/input" > /dev/null 2> "$log/$label.trace" || status=$?
    if [[ $status != "$(cat "$log/$label.guest.code")" ]] || grep -q '^0xidise:' "$log/$label.trace"; then
        echo "$label replay failed" >&2
        tail -6 "$log/$label.trace" >&2
        bad=1
    fi
    for stream in out err code; do
        if ! cmp -s "$log/$label.native.$stream" "$log/$label.guest.$stream";then
            echo "$label $stream mismatch"
            diff -u "$log/$label.native.$stream" "$log/$label.guest.$stream" | head -12 || true
            bad=1
        fi
    done
}

for opt in 0 2; do
    project="$out/tree-$opt"
    log="$out/cases-$opt"
    mkdir "$log"
    /usr/bin/time -p "$bin" binary "$root/tree.$opt.elf" --linux-runner --unwind-entries \
        --recover-structure --bridge-calls --hooks --learned-cleanup --learned-reconstruction --out "$project"
    /usr/bin/time -p cargo build --manifest-path "$project/Cargo.toml" --target-dir "$out/build-$opt" --offline -j 3
    guest="$out/build-$opt/debug/oxidised"
    printf 'src/main.rs\nsrc/lib.rs\nsrc/ir/node.rs\nREADME.md\ndocs/index.md\n' > "$log/input"
    run_case version --version
    run_case help --help
    run_case invalid --no-such-option
    run_case text --fromfile --charset=ASCII .
    run_case json --fromfile -J .
    run_case xml --fromfile -X .
    run_case reverse --fromfile --charset=ASCII -r -L 1 .
    run_case pattern --fromfile --charset=ASCII -P '*.rs' --prune .
    run_case missing /nonexistent-0xidise-directory
    run_case full --fromfile -fi --noreport .
    run_case ignore --fromfile -I '*.md' --charset=ASCII .
    run_case directories --fromfile -d --charset=ASCII .
    run_case compact --fromfile -Ji --noreport .
    run_case html --fromfile -H . -T "Example" --charset=ASCII .
    run_case unicode --fromfile --charset=UTF-8 .
    printf 'a&b/<tag>\nq"uote/one\nq"uote/two\na&b/a\\b\n' > "$log/input"
    run_case escape_xml --fromfile -X .
    run_case escape_json --fromfile -J .
    printf 'a/b/c/d/e/f\na/b/c/d/g/h\nz\na/b/other\n' > "$log/input"
    run_case deep --fromfile -L 4 --charset=ASCII .
    : > "$log/input"
    run_case empty --fromfile -J .
    awk 'BEGIN {for(i=0;i<512;i++) printf "pkg%02d/src/mod%03d.rs\n",i%17,i}' > "$log/input"
    run_case large --fromfile -J .
    awk '$1=="block" {print $2}' "$log"/*.trace | sort -u > "$log/visited.txt"
    awk -F '\t' 'NR==FNR {seen[$1]=1; next} FNR==1 || $1 in seen' \
        "$log/visited.txt" "$project/entries.tsv" > "$log/visited-entries.tsv"
    awk '$1=="checked" {count[$2]+=$3} END {for (pc in count) print pc, count[pc]}' "$log"/*.trace | sort > "$log/checked.txt"
    test -s "$log/checked.txt"
    awk '{n+=$2} END {print n, "calls checked across", NR, "entries"}' "$log/checked.txt"
    echo "O$opt — distinct block addresses and matching candidate starts"
    wc -l < "$log/visited.txt"
    awk 'NR>1 {count[$2]++} END {for (k in count) print k, count[k]}' "$log/visited-entries.tsv"
done
exit "$bad"
