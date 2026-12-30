#!/bin/sh
# The root modules carry their named projections of the records. Compile
# each module in isolation and reconcile signatures and the replay ledger.
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d "$TMPDIR/root-check.XXXXXX")
export LC_ALL=C
awk '/^impl[< ]/ {owner=$2;sub(/<.*/,"",owner)}
     /^    \/\/ original /{id=substr($3,1,8)}
     id && /^    pub fn / {name=$3;sub(/[(<].*/,"",name);print id,name,owner,FILENAME;id=""}' g_*.rs |sort > "$tmp/methods"
awk -F '\t' '$5=="written" {name=$2;sub(/<.*/,"",name);print $1,name,$3,$4}' ledger.tsv |sort > "$tmp/expected"
diff -u "$tmp/expected" "$tmp/methods"
test -z "$(cut -d' ' -f1 "$tmp/methods"|uniq -d)"
for file in g_*.rs; do
    rustc --edition 2024 --crate-type lib --emit metadata "$file" --out-dir "$tmp"
done
awk -F '\t' 'NR>1 {split($7,n,"/"); if($6!="equal" || n[1]!=n[2] || n[1]+0<=0) exit 1; total+=n[1]}END{print NR-1,"methods,",total,"equal cases"}' ledger.tsv
