#!/bin/sh
# A stripped Win32 caller with no declared imports or service library.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
dir=$(mktemp -d "${TMPDIR:?}/oxidise-guest-XXXXXX")
cd "$dir"
cat > guest.s <<'ASM'
.text
.globl _UseQuery
_UseQuery:
  pushl $-1
  pushl $32
  call *0x20000000
  incl %eax
  ret
ASM
clang --target=i686-pc-windows-msvc -c guest.s -o guest.obj
lld-link /dll /noentry /nodefaultlib /safeseh:no /export:UseQuery /base:0x10000000 /out:guest.dll guest.obj
if [ "$#" -eq 0 ]; then
    set -- cargo run --quiet --manifest-path "$here/../../Cargo.toml" --
fi
"$@" binary guest.dll --stdout --bridge-calls --hooks > generated.rs
cp "$here/guest.rs" "$here/ram.rs" .
rustc --edition 2024 guest.rs -o host
exec ./host
