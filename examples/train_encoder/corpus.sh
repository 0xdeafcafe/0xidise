#!/bin/bash
# Static analysis fixtures only. No library build scripts or guest code run.
set -euo pipefail
export LC_ALL=C
manifest="$(cd "$(dirname "$0")" && pwd)/sources.tsv"
mkdir "${1:?usage: corpus.sh NEW_DIR [ARCHIVE_CACHE]}"
root=$(cd "$1" && pwd)
cache=${2:-"$root/downloads"}
mkdir -p "$cache" "$root/src" "$root/obj" "$root/images"
inc=${MUSL_HEADERS:-$(zig env | awk -F'"' '/[.]lib_dir = /{print $2;exit}')/libc/include}
test -d "$inc/x86-linux-musl"
while IFS=$'\t' read -r part name uri hash files options; do
    archive="$cache/$name.tar"
    if ! test -s "$archive"; then
        curl -fsSL --retry 2 "https://deb.debian.org/debian/$uri" -o "$archive" </dev/null
    fi
    actual=$(shasum -a 256 < "$archive")
    test "${actual%% *}" = "$hash" || { echo "Checksum mismatch for $name" >&2; exit 1; }
    mkdir "$root/src/$name" "$root/obj/$name"
    bsdtar -xf "$archive" -C "$root/src/$name" --strip-components=1
done < "$manifest"

cd "$root/src"
cp libpng1.6/scripts/pnglibconf.h.prebuilt libpng1.6/pnglibconf.h
touch libharu/include/hpdf_config.h
mkdir -p yajl/build/yajl
cp yajl/src/api/*.h yajl/build/yajl/
cat > libogg/include/ogg/config_types.h <<'EOF'
#include <stdint.h>
typedef int16_t ogg_int16_t;
typedef uint16_t ogg_uint16_t;
typedef int32_t ogg_int32_t;
typedef uint32_t ogg_uint32_t;
typedef int64_t ogg_int64_t;
typedef uint64_t ogg_uint64_t;
EOF

while IFS=$'\t' read -r part name uri hash files options; do
    echo "$part $name"
    cd "$root/src/$name"
    read -ra flags <<< "$options"
    for src in ${files//,/ }; do
        for opt in 0 2; do
            clang -target i386-linux-musl -nostdlibinc -isystem "$inc/x86-linux-musl" \
                -isystem "$inc/generic-musl" -std=gnu11 -w -fno-stack-protector \
                -fno-pic -ffunction-sections -funwind-tables -O"$opt" -I. -Iinclude -Isrc \
                ${flags[@]+"${flags[@]}"} -c "$src" -o "$root/obj/$name/${src//\//_}.$opt.o"
        done
    done
    cd "$root/obj/$name"
    for opt in 0 2; do
        prefix="$root/images/$name.$opt"
        ld.lld -m elf_i386 -static --no-relax --eh-frame-hdr --unresolved-symbols=ignore-all \
            --entry=0 -s "--shuffle-sections=.text*=$((8161+opt))" --Map="$prefix.map" \
            *."$opt".o -o "$prefix.elf"
    done
done < "$manifest"
