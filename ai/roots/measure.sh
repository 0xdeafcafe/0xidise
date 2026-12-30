#!/bin/sh
# Compare refusals that name a root. Count rows once even for two references.
set -eu
K=${K:-$(cd "$(dirname "$0")/../../.." && pwd)}
D=${D:-"$K/rt1"}
awk -F '\t' -v OFS='\t' -v out="$D" -v run="$(basename "$D")" '
FILENAME==ARGV[1] {order[++n]=$1; roots[$1]=$2; next}
FNR==1 {next}
FILENAME==ARGV[2] || FILENAME==ARGV[4] {
    k=FILENAME==ARGV[2] ? 0 : 1
    if ($5=="clean") {clean[k]++; if(!k) prior[$1]=1}
    if (k && ($5=="verified" || $5=="replaced" || $5=="forward")) {
        supplied++
        if ($1 in prior) moved++
    }
    if (k) state[$1]=$5
    next
}
{
    k=FILENAME==ARGV[3] ? 0 : 1
    for (id in roots) if (index($2,id)) {
        counts[id,k]++
        seen[$1,k]=1
        callers[$1]=1
        if ($2 ~ /^(reads another register from |calls |uses the stack pointer: passes the address of a local to )/) core[k]++
    }
}
END {
    path=out "/roots.tsv"
    print "root","vt2_direct","vt2_named",run "_named",run "_state" > path
    for(i=1;i<=n;i++) {
        id=order[i]
        print id,roots[id],counts[id,0]+0,counts[id,1]+0,state[id] > path
    }
    for(c in callers) {
        before+=seen[c,0]; after+=seen[c,1]
        if (seen[c,0] && !seen[c,1]) {
            gone++
            if (state[c]=="clean") converted++
        }
        if (seen[c,1] && !seen[c,0]) added++
    }
    print "metric","vt2",run,"delta"
    print "clean",clean[0]+0,clean[1]+0,clean[1]-clean[0]
    print "direct",core[0]+0,core[1]+0,core[1]-core[0]
    print "named refusals",before+0,after+0,after-before
    print "supplied or forwarded",supplied+0
    print "of which clean in vt2",moved+0
    print "no longer named",gone+0
    print "of which clean",converted+0
    print "newly named",added+0
}' "$K/roots-46.tsv" "$K/vt2/out/index.tsv" "$K/vt2/out/refused.tsv" "$D/out/index.tsv" "$D/out/refused.tsv" > "$D/counts.tsv"
cat "$D/counts.tsv"
