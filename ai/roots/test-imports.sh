#!/bin/sh
# A four-entry ELF32 (header layout as in tests/clean.rs). One callee
# traps with UD2, the other has an ordinary ADD that can be lifted.
set -eu
cd "$(dirname "$0")/../.."
exe="$PWD/target/release/oxidise"
K=${K:-$(cd .. && pwd)}
t=$(mktemp -d "$TMPDIR/imports.XXXXXXXX")
cd "$t"
printf '%s\n' '7f454c4601010100000000000000000002000300010000000010000034000000' \
 '0000000000000000340020000100000000000000010000000001000000100000' \
 '0010000000020000000200000500000004000000' | xxd -r -p > test.elf
dd if=/dev/zero bs=1 count=172 2>/dev/null >>test.elf
dd if=/dev/zero bs=512 count=1 2>/dev/null | LC_ALL=C tr '\000' '\303' >>test.elf
write_code() { printf '%s' "$2" | xxd -r -p | dd of=test.elf bs=1 seek="$1" conv=notrunc 2>/dev/null; }
write_code 256 6a0b6a07e83700000083c40883c00131c931d2c3
write_code 320 0f0bc20800
write_code 384 6a0b6a07e83700000083c00231c931d2c3
write_code 448 8b44240403442408c20800
printf '%s\n' 00001000 00001040 00001080 000010c0 > entries
cat > decl.tsv <<'EOF'
entry	signature	evidence
00001040	fn imported(arg_1: u32, arg_2: u32) -> u32	test import
EOF
cat > ledger.tsv <<'EOF'
address	name	owner	file	status	replay	cases	first_pass	evidence
000010c0	plus	Math	method.rs	written	equal	1/1	1/1	fixture
00001040	pending	Math	missing.rs	written	pending	-	-	ignored
EOF
cat > method.rs <<'EOF'
pub struct Math;
impl Math {
    // original 000010c0: arg_1=x, arg_2=y -> own
    pub fn plus(x: u32, y: u32) -> u32 { x.wrapping_add(y) }
}
EOF
cat > sig.tsv <<'EOF'
00001000	math	?first@@YGIXZ	unsigned int __stdcall first(void)
00001040	math	?imported@@YAIII@Z	unsigned int __cdecl imported(unsigned int, unsigned int)
00001080	math	?second@@YGIXZ	unsigned int __stdcall second(void)
000010c0	math	?plus@@YGIII@Z	unsigned int __stdcall plus(unsigned int, unsigned int)
EOF
OXIDISE_FINISHED="$t/decl.tsv:$t/ledger.tsv" OXIDISE_CALLEES_BY_SIGNATURE=yes "$exe" clean "$t/test.elf" --signatures "$t/sig.tsv" --entries "$t/entries" --out "$t/out" --profile "$K/inputs/max-blocks.toml" --owners "$K/halo1/tables42" --all yes
awk -F '\t' 'NR>1{n[$5]++} END{exit !(n["clean"]==2 && n["verified"]==1 && n["replaced"]==1)}' out/index.tsv
test "$(wc -l <out/refused.tsv)" -eq 1
test "$(wc -l <out/todo.tsv)" -eq 1
cat > out/src/probe.rs <<'EOF'
mod guest_memory;
mod math;
include!("../../method.rs");
fn main() {
    guest_memory::Provided::install(0x1040, u32::wrapping_mul as fn(u32, u32) -> u32);
    guest_memory::Provided::install(0x10c0, Math::plus as fn(u32, u32) -> u32);
    assert_eq!(math::first(), 78);
    assert_eq!(math::second(), 20);
}
EOF
rustc --edition 2024 -Awarnings out/src/probe.rs -o probe
./probe
cat out/src/math.rs
