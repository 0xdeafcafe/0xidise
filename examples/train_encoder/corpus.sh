#!/bin/bash
# Static analysis fixtures only. No library build scripts or guest code run.
set -euo pipefail
export LC_ALL=C
seed=8161
target=2
case ${3:-sources} in
    train-o1) manifest="$(cd "$(dirname "$0")" && pwd)/sources.tsv"; seed=37199; target=1 ;;
    fresh-size) manifest="$(cd "$(dirname "$0")" && pwd)/fresh.tsv"; seed=23497; target=s ;;
    sources|fresh) manifest="$(cd "$(dirname "$0")" && pwd)/${3:-sources}.tsv" ;;
    *) echo "Expected sources, train-o1, fresh or fresh-size" >&2; exit 1 ;;
esac
mkdir "${1:?usage: corpus.sh NEW_DIR [ARCHIVE_CACHE] [sources|train-o1|fresh|fresh-size]}"
root=$(cd "$1" && pwd)
cache=${2:-"$root/downloads"}
mkdir -p "$cache" "$root/src" "$root/obj" "$root/images"
inc=${MUSL_HEADERS:-$(zig env | awk -F'"' '/[.]lib_dir = /{print $2;exit}')/libc/include}
test -d "$inc/x86-linux-musl"
while IFS=$'\t' read -r part name uri hash files options; do
    if [[ ${3:-sources} == train-o1 && $part != train ]]; then continue; fi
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
if [[ ${3:-sources} == fresh* ]]; then
touch libaec/config.h libsixel/config.h
cp libsixel/include/sixel.h.in libsixel/include/sixel.h
echo '#define CBOR_EXPORT' >libcbor/src/cbor/cbor_export.h
cat >libcbor/src/cbor/configuration.h <<'HEADER'
#define CBOR_MAJOR_VERSION 0
#define CBOR_MINOR_VERSION 8
#define CBOR_PATCH_VERSION 0
#define CBOR_BUFFER_GROWTH 2
#define CBOR_MAX_STACK_SIZE 2048
#define CBOR_RESTRICT_SPECIFIER restrict
#define CBOR_INLINE_SPECIFIER inline
HEADER
else
cp libpng1.6/scripts/pnglibconf.h.prebuilt libpng1.6/pnglibconf.h
touch libharu/include/hpdf_config.h
if [[ -d yajl ]]; then
    mkdir -p yajl/build/yajl
    cp yajl/src/api/*.h yajl/build/yajl/
fi
cat > libogg/include/ogg/config_types.h <<'EOF'
#include <stdint.h>
typedef int16_t ogg_int16_t;
typedef uint16_t ogg_uint16_t;
typedef int32_t ogg_int32_t;
typedef uint32_t ogg_uint32_t;
typedef int64_t ogg_int64_t;
typedef uint64_t ogg_uint64_t;
EOF
fi

while IFS=$'\t' read -r part name uri hash files options; do
    if [[ ${3:-sources} == train-o1 && $part != train ]]; then continue; fi
    echo "$part $name"
    cd "$root/src/$name"
    read -ra flags <<< "$options"
    for src in ${files//,/ }; do
        for opt in 0 2; do
            clang -target i386-linux-musl -nostdlibinc -isystem "$inc/x86-linux-musl" \
                -isystem "$inc/generic-musl" -std=gnu11 -w -fno-stack-protector \
                -fno-pic -ffunction-sections -funwind-tables -O"${opt/2/$target}" -I. -Iinclude -Isrc \
                ${flags[@]+"${flags[@]}"} -c "$src" -o "$root/obj/$name/${src//\//_}.$opt.o"
        done
    done
    cd "$root/obj/$name"
    for opt in 0 2; do
        prefix="$root/images/$name.$opt"
        ld.lld -m elf_i386 -static --no-relax --eh-frame-hdr --unresolved-symbols=ignore-all \
            --entry=0 -s "--shuffle-sections=.text*=$((seed+opt))" --Map="$prefix.map" \
            *."$opt".o -o "$prefix.elf"
    done
done < "$manifest"
