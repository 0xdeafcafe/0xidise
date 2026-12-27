//! Compiler memory follows the longest function and the longest crate. Report
//! both, so an export that is too long says so instead of running out.
use super::{BTreeMap, Files, LinkedGraph, Path, Unit, fs, invalid, io};
use std::fmt::Write as _;

/// Lines of one function that still compile in a few gigabytes.
pub(super) const FUNCTION_LINES: usize = 30_000;

const HEADER: &str = "kind\tname\tfile\tlines\tlimit\n";

/// Every function over the limit, longest first, then the longest crate.
pub(super) fn report(graph: &LinkedGraph, units: &BTreeMap<String, Unit>, files: &Files) -> String {
    let limit = graph.function_lines.unwrap_or(FUNCTION_LINES);
    let mut long: Vec<_> = graph
        .functions
        .iter()
        .map(|(id, f)| (f.source.trim_end().lines().count(), id, f))
        .filter(|&(lines, ..)| lines > limit)
        .collect();
    long.sort_by_key(|&(lines, id, _)| (std::cmp::Reverse(lines), id));
    let mut rows = String::from(HEADER);
    for (lines, id, f) in long {
        let file = &files.index[id].1;
        writeln!(rows, "function\t{}\t{file}\t{lines}\t{limit}", f.symbol).unwrap();
    }
    let crates = units
        .iter()
        .map(|(name, u)| (super::domains::lines(u), name));
    if let Some((lines, name)) = crates.max() {
        let limit = graph.crate_lines.unwrap_or(super::domains::CRATE_LINES);
        writeln!(rows, "crate\tox_{name}\tcrates/{name}\t{lines}\t{limit}").unwrap();
    }
    rows
}

/// Refuse an export with a function over the limit it was written with.
/// Exports from before the report pass.
pub fn check_lengths(dir: &Path) -> io::Result<()> {
    let rows = match fs::read_to_string(dir.join("lengths.tsv")) {
        Ok(rows) => rows,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e),
    };
    let rows = rows
        .strip_prefix(HEADER)
        .ok_or_else(|| invalid("unexpected header in lengths.tsv"))?;
    let mut long = String::new();
    for row in rows.lines().filter(|row| row.starts_with("function\t")) {
        let [_, name, file, lines, limit] = row.split('\t').collect::<Vec<_>>()[..] else {
            return Err(invalid(format!("invalid row in lengths.tsv: {row}")));
        };
        write!(
            long,
            "\n  {name} has {lines} lines, over the limit of {limit} ({file})"
        )
        .unwrap();
    }
    if long.is_empty() {
        return Ok(());
    }
    Err(invalid(format!(
        "functions too long to compile safely:{long}\n\
         Such a function can take the compiler several gigabytes. Check whether its entry is a \
         misread address, then whether the same code is written out once per path. If it really \
         is this long, raise analysis.max_function_lines and measure the memory its crate needs."
    )))
}
