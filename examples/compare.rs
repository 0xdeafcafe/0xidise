//! Compare two exports of the same image at the same load address.
//! The summary goes to stderr, the address-level changes to stdout.
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Write};
use std::path::Path;

type Entries<'a> = BTreeMap<u32, (&'a str, &'a str)>;

fn parse(text: &str) -> Result<Entries<'_>, String> {
    let mut lines = text.lines();
    if !lines.next().is_some_and(|s| {
        s.split('\t')
            .take(3)
            .eq(["entry", "status", "name_or_reason"])
    }) {
        return Err("expected an entries.tsv header".into());
    }
    let mut entries = BTreeMap::new();
    for (i, line) in lines.enumerate() {
        let mut cols = line.split('\t');
        let invalid = || format!("invalid entry on line {}", i + 2);
        let id =
            u32::from_str_radix(cols.next().ok_or_else(invalid)?, 16).map_err(|_| invalid())?;
        let status = cols.next().ok_or_else(invalid)?;
        let detail = cols.next().ok_or_else(invalid)?;
        if !matches!(status, "skipped" | "bridged" | "external" | "emitted") || detail.is_empty() {
            return Err(invalid());
        }
        if entries.insert(id, (status, detail)).is_some() {
            return Err(format!("duplicate address {id:08x}"));
        }
    }
    Ok(entries)
}

fn compare(
    old: &Entries,
    new: &Entries,
    mut out: impl Write,
    mut summary: impl Write,
) -> io::Result<()> {
    let mut changes = BTreeMap::<_, usize>::new();
    let addresses: BTreeSet<_> = old.keys().chain(new.keys()).collect();
    writeln!(
        out,
        "entry\tbefore\tafter\told_name_or_reason\tnew_name_or_reason"
    )?;
    for id in addresses {
        let &(before, a) = old.get(id).unwrap_or(&("absent", ""));
        let &(after, b) = new.get(id).unwrap_or(&("absent", ""));
        if before != after {
            *changes.entry((before, after)).or_default() += 1;
            writeln!(out, "{id:08x}\t{before}\t{after}\t{a}\t{b}")?;
        }
    }
    writeln!(summary, "{} → {} candidates", old.len(), new.len())?;
    if changes.is_empty() {
        writeln!(summary, "No status changes")?;
    }
    for ((before, after), count) in changes {
        writeln!(summary, "{before} → {after}  {count}")?;
    }
    out.flush()
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [old, new] = args.as_slice() else {
        return Err("usage: cargo run --example compare -- OLD_DIR NEW_DIR".into());
    };
    let files = [old, new].map(|arg| Path::new(arg).join("entries.tsv"));
    let [a, b] = files
        .each_ref()
        .map(|file| std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display())));
    let (a, b) = (a?, b?);
    let read = |i: usize, err: String| format!("{}: {err}", files[i].display());
    compare(
        &parse(&a).map_err(|e| read(0, e))?,
        &parse(&b).map_err(|e| read(1, e))?,
        io::BufWriter::new(io::stdout().lock()),
        io::stderr().lock(),
    )?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    const HEADER: &str = "entry\tstatus\tname_or_reason\tmore\n";

    #[test]
    fn accept_host_only_entries() {
        let text = format!("{HEADER}04\texternal\tquery\tx\n");
        let entries = parse(&text).unwrap();
        assert_eq!(entries[&4].0, "external");
    }

    #[test]
    fn report_status_changes_even_when_totals_are_equal() {
        let a = format!(
            "{HEADER}04\temitted\told\tx\n03\tbridged\tfn\tx\n02\temitted\thit\tx\n01\tskipped\tcycle\tx\n"
        );
        let b = format!(
            "{HEADER}01\temitted\tnew\tx\n02\tbridged\thit\tx\n04\temitted\trenamed\tx\n05\tskipped\tcycle\tx\n"
        );
        let (mut out, mut summary) = (Vec::new(), Vec::new());
        compare(
            &parse(&a).unwrap(),
            &parse(&b).unwrap(),
            &mut out,
            &mut summary,
        )
        .unwrap();
        assert_eq!(
            String::from_utf8(out)
                .unwrap()
                .lines()
                .skip(1)
                .collect::<Vec<_>>(),
            [
                "00000001\tskipped\temitted\tcycle\tnew",
                "00000002\temitted\tbridged\thit\thit",
                "00000003\tbridged\tabsent\tfn\t",
                "00000005\tabsent\tskipped\t\tcycle",
            ]
        );
        assert!(
            String::from_utf8(summary)
                .unwrap()
                .contains("emitted → bridged  1")
        );
    }

    #[test]
    fn reject_ambiguous_reports() {
        assert!(parse("wrong file").is_err());
        for rows in [
            "xx\tskipped\tbad",
            "01\tother\tbad",
            "01\temitted\ta\n1\temitted\tb",
        ] {
            assert!(parse(&format!("{HEADER}{rows}")).is_err());
        }
    }
}
