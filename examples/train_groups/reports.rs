//! Run the frozen scorer on an existing workspace. Never feed crate names,
//! file paths, strings or symbol names back into the feature extractor.
use super::graph::{Graph, Model, Nodes, owner};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
    fs,
    path::Path,
};

fn hex(value: &str) -> Result<u32, String> {
    u32::from_str_radix(value, 16).map_err(|e| format!("bad entry {value}: {e}"))
}
fn ids(value: &str) -> Result<BTreeSet<u32>, String> {
    if value.is_empty() {
        return Ok(BTreeSet::new());
    }
    value.split(',').map(hex).collect()
}

fn parse(index: &str, ownership: &str) -> Result<Nodes, String> {
    let mut nodes = Nodes::new();
    let mut rows = index.lines();
    if rows.next() != Some("entry\tsymbol\tcrate\tfile\tline\tcallees") {
        return Err("unexpected index header".into());
    }
    for row in rows {
        let fields: Vec<_> = row.split('\t').collect();
        let [entry, _, _, _, _, calls] = fields[..] else {
            return Err("bad index row".into());
        };
        let id = hex(entry)?;
        if nodes
            .insert(
                id,
                super::graph::Node {
                    calls: ids(calls)?,
                    ..Default::default()
                },
            )
            .is_some()
        {
            return Err("duplicate entry".into());
        }
    }
    let mut rows = ownership.lines();
    if rows.next()
        != Some(
            "address\tstatus\twriter_ids\tread_only_ids\twriter_crates\treader_crates\tunresolved_ids\texcluded_ids",
        )
    {
        return Err("unexpected ownership header".into());
    }
    for row in rows {
        let fields: Vec<_> = row.split('\t').collect();
        let [addr, status, writers, readers, _, _, unresolved, excluded] = fields[..] else {
            return Err("bad ownership row".into());
        };
        if status == "unknown" || !unresolved.is_empty() || !excluded.is_empty() {
            continue;
        }
        let address = hex(addr)?;
        for (list, write) in [(readers, false), (writers, true)] {
            for id in ids(list)? {
                let n = nodes.get_mut(&id).ok_or("unlisted address user")?;
                if n.data.insert(address, write).is_some() {
                    return Err("duplicate address user".into());
                }
            }
        }
    }
    Ok(nodes)
}

pub fn write(
    net: &Model,
    resolution: f32,
    power: usize,
    workspace: &Path,
    out: &Path,
) -> Result<(), String> {
    let read =
        |name: &str| fs::read_to_string(workspace.join(name)).map_err(|e| format!("{name}: {e}"));
    let nodes = parse(&read("index.tsv")?, &read("ownership.tsv")?)?;
    let graph = Graph::from(&nodes)?;
    let groups = graph.communities(&graph.scores(net), resolution, power);
    let mut members = BTreeMap::<_, Vec<_>>::new();
    for (&id, &g) in graph.ids.iter().zip(&groups) {
        members.entry(g).or_default().push(format!("{id:08x}"));
    }
    // Preserve the concrete call sites' endpoints. A group can call back
    // into an importer, so these rows are not proposed Cargo dependencies.
    let mut links = "caller_group\tcallee_group\tcaller\tcallee\n".to_string();
    for (i, (&caller, node)) in nodes.iter().enumerate() {
        for &callee in &node.calls {
            let Ok(j) = graph.ids.binary_search(&callee) else {
                continue;
            };
            if groups[i] != groups[j] {
                writeln!(
                    links,
                    "{:08x}\t{:08x}\t{caller:08x}\t{callee:08x}",
                    graph.ids[groups[i]], graph.ids[groups[j]]
                )
                .unwrap();
            }
        }
    }
    let mut table = "group\tsize\tmembers\n".to_string();
    for (g, list) in members {
        writeln!(
            table,
            "{:08x}\t{}\t{}",
            graph.ids[g],
            list.len(),
            list.join(",")
        )
        .unwrap();
    }
    let mut data = "address\tstatus\tgroup\treader_groups\n".to_string();
    for (address, users) in &graph.users {
        let readers = users
            .iter()
            .filter(|(_, w)| !*w)
            .map(|&(i, _)| format!("{:08x}", graph.ids[groups[i]]))
            .collect::<BTreeSet<_>>();
        let (status, id) = match owner(users, &groups) {
            Some(g) => ("candidate", format!("{:08x}", graph.ids[g])),
            None if users.iter().any(|u| u.1) => ("conflict", String::new()),
            None => ("read_only", String::new()),
        };
        writeln!(
            data,
            "{address:08x}\t{status}\t{id}\t{}",
            readers.into_iter().collect::<Vec<_>>().join(",")
        )
        .unwrap();
    }
    fs::create_dir(out).map_err(|e| e.to_string())?;
    for (name, body) in [
        ("groups.tsv", table),
        ("owners.tsv", data),
        ("links.tsv", links),
    ] {
        fs::write(out.join(name), body).map_err(|e| e.to_string())?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn incomplete_addresses_and_existing_names_are_ignored() {
        let index = "entry\tsymbol\tcrate\tfile\tline\tcallees\n01\tfoo\tfoo\tfoo\t3\t02,02\n02\tbar\tbar\tbar\t4\t\n";
        let data = "address\tstatus\twriter_ids\tread_only_ids\twriter_crates\treader_crates\tunresolved_ids\texcluded_ids\n10\tunknown\t01\t03\tfoo\t\t03\t\n20\tone_writer_crate\t01\t02\tfoo\tbar\t\t\n";
        let build = |i: &str| Graph::from(&parse(i, data).unwrap()).unwrap();
        let g = build(index);
        assert_eq!(g.users.len(), 1);
        assert_eq!(g.users[&32], [(0, true), (1, false)]);
        assert_eq!(g.edges.len(), 1);
        assert_eq!(g.edges[0].x, build(&index.replace("foo", "bar")).edges[0].x);
    }
}
