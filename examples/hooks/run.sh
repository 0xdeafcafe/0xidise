#!/bin/sh
# Build the import library, a small Win32 caller and its Rust host.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
start=$PWD
dir=$(mktemp -d "${TMPDIR:?}/oxidise-hooks-XXXXXX")
cd "$dir"
cat > api.c <<'C'
__declspec(dllexport) int __stdcall Query(unsigned token, int offset) {
    return (int)(token + offset);
}
C
cat > client.c <<'C'
__declspec(dllimport) int __stdcall Query(unsigned token, int offset);
__declspec(dllexport) int UseQuery(void) { return Query(32, -1) + 1; }
C
for file in api client; do
    clang --target=i686-pc-windows-msvc -O1 -ffreestanding -march=i386 -c "$file.c" -o "$file.obj"
done
lld-link /dll /noentry /nodefaultlib /out:example.dll api.obj
lld-link /dll /noentry /nodefaultlib /base:0x10000000 /out:client.dll client.obj example.lib
if [ "$#" -eq 0 ]; then
    set -- cargo run --quiet --manifest-path "$here/../../Cargo.toml" --
fi
"$@" binary client.dll --stdout \
    --externals "$here/externals.toml" --hooks > generated.rs
cp "$here/host.rs" "$here/ram.rs" .
rustc --edition 2024 host.rs -o host
cd "$start"
exec "$dir/host"
