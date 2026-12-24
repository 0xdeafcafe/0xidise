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
        if !matches!(
            status,
            "skipped" | "bridged" | "external" | "emitted" | "frame_block"
        ) || detail.is_empty()
        {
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
    details: bool,
    mut out: impl Write,
    mut summary: impl Write,
) -> io::Result<usize> {
    let mut lost = 0;
    let mut changes = BTreeMap::<_, usize>::new();
    let (mut renamed, mut reasons) = (0, 0);
    let addresses: BTreeSet<_> = old.keys().chain(new.keys()).collect();
    writeln!(
        out,
        "entry\tbefore\tafter\told_name_or_reason\tnew_name_or_reason"
    )?;
    for id in addresses {
        let &(before, a) = old.get(id).unwrap_or(&("absent", ""));
        let &(after, b) = new.get(id).unwrap_or(&("absent", ""));
        if before != after {
            lost += usize::from(before == "emitted");
            *changes.entry((before, after)).or_default() += 1;
        } else if details && a != b {
            if before == "skipped" {
                reasons += 1;
            } else {
                renamed += 1;
            }
        } else {
            continue;
        }
        writeln!(out, "{id:08x}\t{before}\t{after}\t{a}\t{b}")?;
    }
    writeln!(summary, "{} → {} candidates", old.len(), new.len())?;
    if changes.is_empty() {
        writeln!(summary, "No status changes")?;
    }
    for ((before, after), count) in changes {
        writeln!(summary, "{before} → {after}  {count}")?;
    }
    if details {
        writeln!(
            summary,
            "Same status · {renamed} renamed, {reasons} changed skip reason"
        )?;
    }
    out.flush()?;
    Ok(lost)
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    const USAGE: &str =
        "usage: cargo run --example compare -- [--details] [--fail-on-loss] OLD_DIR NEW_DIR";
    let [flags @ .., old, new] = args.as_slice() else {
        return Err(USAGE.into());
    };
    let (mut details, mut fail_on_loss) = (false, false);
    for flag in flags {
        if flag == "--details" && !details {
            details = true;
        } else if flag == "--fail-on-loss" && !fail_on_loss {
            fail_on_loss = true;
        } else {
            return Err(USAGE.into());
        }
    }
    let files = [old, new].map(|arg| Path::new(arg).join("entries.tsv"));
    let [a, b] = files
        .each_ref()
        .map(|file| std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display())));
    let (a, b) = (a?, b?);
    let read = |i: usize, err: String| format!("{}: {err}", files[i].display());
    let lost = compare(
        &parse(&a).map_err(|e| read(0, e))?,
        &parse(&b).map_err(|e| read(1, e))?,
        details,
        io::BufWriter::new(io::stdout().lock()),
        io::stderr().lock(),
    )?;
    if fail_on_loss && lost != 0 {
        return Err(format!("{lost} previously standalone entries lost").into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    const HEADER: &str = "entry\tstatus\tname_or_reason\tmore\n";

    #[test]
    fn continuations_are_distinct_from_standalone_functions() {
        let text = format!("{HEADER}1\tframe_block\tframe_blocks::resume_00000001\n");
        assert_eq!(parse(&text).unwrap()[&1].0, "frame_block");
    }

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
            false,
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
    fn details_separate_names_and_failures_from_status_changes() {
        let a = format!(
            "{HEADER}1\temitted\tsub_1\n2\tskipped\tcycle\n3\texternal\tkeep\n4\tskipped\tcycle\n"
        );
        let b = format!(
            "{HEADER}1\temitted\tread_u32\n2\tskipped\tunknown flags\n3\texternal\tkeep\n4\temitted\tsub_4\n"
        );
        let (mut out, mut summary) = (Vec::new(), Vec::new());
        compare(
            &parse(&a).unwrap(),
            &parse(&b).unwrap(),
            true,
            &mut out,
            &mut summary,
        )
        .unwrap();
        let rows = String::from_utf8(out).unwrap();
        assert_eq!(rows.lines().count(), 4);
        assert!(rows.contains("emitted\temitted\tsub_1\tread_u32"));
        assert!(rows.contains("skipped\tskipped\tcycle\tunknown flags"));
        let summary = String::from_utf8(summary).unwrap();
        assert!(summary.contains("skipped → emitted  1"));
        assert!(summary.contains("1 renamed, 1 changed skip reason"));
    }

    #[test]
    fn new_addresses_cannot_hide_a_lost_standalone_entry() {
        let a = format!(
            "{HEADER}1\temitted\ta\n2\temitted\tb\n3\temitted\tc\n4\temitted\td\n5\temitted\te\n"
        );
        let b = format!(
            "{HEADER}1\tbridged\ta\n2\texternal\tb\n3\tskipped\tcycle\n5\temitted\tnew_name\n6\temitted\tf\n7\temitted\tg\n8\temitted\th\n9\temitted\ti\n"
        );
        let (old, new) = (parse(&a).unwrap(), parse(&b).unwrap());
        for details in [false, true] {
            assert_eq!(
                compare(&old, &new, details, io::sink(), io::sink()).unwrap(),
                4
            );
            assert_eq!(
                compare(&old, &old, details, io::sink(), io::sink()).unwrap(),
                0
            );
        }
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
