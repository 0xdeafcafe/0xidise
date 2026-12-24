#!/bin/sh
# Produce analysis fixtures only. Undefined external calls have no implementation.
set -eu
src=${1:?usage: link.sh ARCHIVE_DIR OUTPUT_DIR}
dest=${2:?usage: link.sh ARCHIVE_DIR OUTPUT_DIR}
mkdir -p "$dest"
while read -r split domain key rest; do
    ld.lld -m elf_i386 -static --whole-archive --no-relax --eh-frame-hdr \
        --unresolved-symbols=ignore-all --defsym=__stack_chk_fail_local=0 \
        --entry=0 -s --Map="$dest/$key.map" "$src/$key.a" -o "$dest/$key.elf"
done < "$(dirname "$0")/../train_domains/sources.tsv"

# Mix one held-out archive per domain and randomise code-section order.
# These fixtures are for static inspection only, just like the singletons.
for i in 1 2 3; do
    set --
    for domain in image compression text audio; do
        name=$(awk -v d="$domain" -v n="$i" '$1=="test" && $2==d && ++k==n {print $3}' "$(dirname "$0")/../train_domains/sources.tsv")
        set -- "$@" "$src/$name.a"
    done
    ld.lld -m elf_i386 -static --whole-archive --no-relax --eh-frame-hdr \
        --unresolved-symbols=ignore-all --defsym=__stack_chk_fail_local=0 \
        --entry=0 -s --Map="$dest/mix$i.map" '--shuffle-sections=.text*=8173' \
        "$@" -o "$dest/mix$i.elf"
done
