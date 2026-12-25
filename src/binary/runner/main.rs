#![allow(dead_code, unused_imports, unused_variables, non_upper_case_globals)]
mod blocks;
mod check;
mod cpu;
mod linux;
use cpu::{Arg::*, Op::*, *};

fn run() -> Result<u8, Fault> {
    let mut m = Cpu::default();
    let mut pc = load(&mut m)?;
    m.checking = std::env::var_os("OX_CHECK").is_some();
    let trace = std::env::var_os("OX_TRACE").is_some();
    let coverage = std::env::var_os("OX_BLOCKS").is_some();
    let mut seen = std::collections::BTreeSet::new();
    for _ in 0..5_000_000 {
        if coverage && seen.insert(pc) {
            eprintln!("block {pc:08x}");
        }
        if trace {
            eprintln!("{pc:08x} {:x?}", &m.r[..8]);
        }
        match blocks::step(&mut m, pc) {
            Ok(next) => pc = next,
            Err(Fault::Exit(code)) => {
                if m.checking {
                    for (entry, n) in &m.checked {
                        eprintln!("checked {entry:08x} {n}");
                    }
                }
                return Ok(code);
            }
            Err(err) => {
                eprintln!("execution stopped in block {pc:#010x}");
                return Err(err);
            }
        }
    }
    Err(Fault::Limit)
}
fn main() -> std::process::ExitCode {
    match run() {
        Ok(status) => status.into(),
        Err(e) => {
            eprintln!("0xidise: {e:?}");
            125.into()
        }
    }
}
