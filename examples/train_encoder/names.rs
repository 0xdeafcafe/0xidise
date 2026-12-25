//! Write fixed-width training rows for the name model in `trainer/`.
//! Labels are words from open-source C function names. Inputs come from the
//! stripped image only: strings, facts and instructions, and the neighbours'.
use super::{data, facts, stripped};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::Write,
    path::Path,
};

/// Slots by position, so a position also says what kind of token it holds.
/// Own words, callee words, caller words, own facts, callee facts, code.
pub const SLOTS: [usize; 6] = [24, 12, 16, 24, 12, 104];
const LENGTH: usize = 192;
const LIMIT: usize = 640;

struct Row {
    project: usize,
    optimised: bool,
    tokens: [u16; LENGTH],
    words: Vec<String>,
}

pub fn words(name: &str) -> Vec<String> {
    let chars: Vec<char> = name.chars().collect();
    let mut out = vec![String::new()];
    for (i, &c) in chars.iter().enumerate() {
        let before = i.checked_sub(1).map(|j| chars[j]);
        let after = chars.get(i + 1);
        let starts = c.is_ascii_uppercase()
            && (before.is_some_and(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
                || after.is_some_and(|a| a.is_ascii_lowercase()));
        if starts || !c.is_ascii_alphabetic() {
            out.push(String::new());
        }
        if c.is_ascii_alphabetic() {
            out.last_mut().unwrap().push(c.to_ascii_lowercase());
        }
    }
    out.retain(|w| w.len() >= 2);
    out
}

fn fill(tokens: &mut [u16; LENGTH], slot: usize, ids: impl Iterator<Item = u32>, base: u32) {
    let at: usize = SLOTS[..slot].iter().sum();
    let mut seen = BTreeSet::new();
    let ids = ids.filter(|id| slot == 5 || seen.insert(*id));
    for (t, id) in tokens[at..at + SLOTS[slot]].iter_mut().zip(ids) {
        *t = (base + id + 1) as u16;
    }
}

fn image(map: &Path, project: usize, out: &mut Vec<Row>) -> Result<(), String> {
    let bytes = fs::read(map.with_extension("elf")).map_err(|e| e.to_string())?;
    let strings = facts::Image::new(&bytes)?;
    let mut parts = BTreeMap::new();
    let input = stripped::read_with(&bytes, |address, code| {
        parts.insert(address, facts::parts(address, code, &strings));
    })?;
    let _ = data::VOCAB;
    let mut callers = BTreeMap::<u32, Vec<u32>>::new();
    for (&from, node) in &input.nodes {
        for &to in &node.calls {
            callers.entry(to).or_default().push(from);
        }
    }
    let optimised = map.to_string_lossy().ends_with(".2.map");
    for line in fs::read_to_string(map).map_err(|e| e.to_string())?.lines() {
        let Some((head, name)) = line.split_once(":(.text.") else {
            continue;
        };
        // `unlikely.` and `.cold` are compiler sections, not source names.
        let name = name.trim_end_matches(')');
        if name.contains('.') {
            continue;
        }
        let address = head.split_whitespace().next().unwrap_or("");
        let Ok(address) = u32::from_str_radix(address, 16) else {
            continue;
        };
        let Some(own) = parts.get(&address).filter(|p| p.code.len() >= 4) else {
            continue;
        };
        let near = |ids: Vec<u32>| ids.into_iter().filter(|&i| i != address);
        let callees: Vec<_> = near(input.nodes[&address].calls.iter().copied().collect())
            .filter_map(|i| parts.get(&i))
            .collect();
        let used: Vec<_> = near(callers.get(&address).cloned().unwrap_or_default())
            .filter_map(|i| parts.get(&i))
            .collect();
        let mut tokens = [0; LENGTH];
        let (w, f) = (facts::SEQUENCE_WORDS, facts::SEQUENCE_FACTS);
        let from = |parts: &[&facts::Parts]| -> Vec<u32> {
            parts
                .iter()
                .flat_map(|p| p.words.iter().take(6))
                .copied()
                .collect()
        };
        fill(&mut tokens, 0, own.words.iter().copied(), 0);
        fill(&mut tokens, 1, from(&callees).into_iter(), 0);
        fill(&mut tokens, 2, from(&used).into_iter(), 0);
        fill(&mut tokens, 3, own.facts.iter().copied(), w);
        let theirs = callees.iter().flat_map(|p| p.facts.iter().take(4)).copied();
        fill(&mut tokens, 4, theirs, w);
        // Keep the start and the end of a long body.
        let n = own.code.len();
        let tail = if n > SLOTS[5] {
            &own.code[n - 32..]
        } else {
            &[]
        };
        let first = &own.code[..n.min(SLOTS[5] - tail.len())];
        fill(&mut tokens, 5, first.iter().chain(tail).copied(), w + f);
        out.push(Row {
            project,
            optimised,
            tokens,
            words: words(name),
        });
    }
    Ok(())
}

/// `ROOT...` supply training and validation projects. A quarter of the last
/// root's projects are the test, which nothing else may use.
pub fn export(out: &Path, roots: &[&Path]) -> Result<(), String> {
    // A later export into the same directory keeps earlier splits and words, so
    // training can continue from a checkpoint without seeing a test project.
    let pinned: BTreeMap<String, u8> = fs::read_to_string(out.join("projects.tsv"))
        .unwrap_or_default()
        .lines()
        .filter_map(|l| l.split_once('\t'))
        .map(|(name, part)| (name.to_owned(), part.parse().unwrap()))
        .collect();
    let mut projects = BTreeMap::<String, usize>::new();
    let mut maps = vec![];
    for (r, root) in roots.iter().enumerate() {
        for entry in fs::read_dir(root).map_err(|e| e.to_string())? {
            let path = entry.map_err(|e| e.to_string())?.path();
            if path.extension().is_some_and(|e| e == "map") {
                maps.push((path, r + 1 == roots.len()));
            }
        }
    }
    maps.sort();
    let mut split = vec![];
    let mut rows = vec![];
    for (map, test) in &maps {
        let name = map.file_name().unwrap().to_string_lossy();
        let name = name.rsplitn(3, '.').last().unwrap().to_owned();
        let next = projects.len();
        let id = *projects.entry(name.clone()).or_insert(next);
        if id == next {
            let mix = (id as u32).wrapping_mul(0x9e37_79b9) >> 16;
            split.push(match (pinned.get(&name), mix % 12) {
                (Some(&part), _) => part,
                // Once pinned, everything new is for training.
                _ if !pinned.is_empty() => 0,
                (_, 0..3) if *test => 2,
                (_, 3) => 1,
                _ => 0,
            });
        }
        if let Err(e) = image(map, id, &mut rows) {
            eprintln!("skipped {}: {e}", map.display());
        }
    }
    // Copied code must not cross a split. Held-out rows claim a body first.
    rows.sort_by_key(|r: &Row| std::cmp::Reverse(split[r.project]));
    let mut seen = BTreeSet::new();
    rows.retain(|r| seen.insert(r.tokens[LENGTH - SLOTS[5]..].to_vec()));
    // A library prefix can't be read from code. Drop it from the label.
    let mut first = BTreeMap::<(usize, String), usize>::new();
    let mut sizes = BTreeMap::<usize, usize>::new();
    for r in &rows {
        *sizes.entry(r.project).or_default() += 1;
        if let Some(w) = r.words.first() {
            *first.entry((r.project, w.clone())).or_default() += 1;
        }
    }
    let mut spread = BTreeMap::<String, BTreeSet<usize>>::new();
    for r in &mut rows {
        if let Some(w) = r.words.first().cloned()
            && sizes[&r.project] >= 8
            && first[&(r.project, w)] * 4 >= sizes[&r.project]
        {
            r.words.remove(0);
        }
        if split[r.project] == 0 {
            for w in &r.words {
                spread.entry(w.clone()).or_default().insert(r.project);
            }
        }
    }
    let mut vocabulary: Vec<_> = spread
        .into_iter()
        .filter(|(w, p)| w.len() >= 3 && p.len() >= 10)
        .map(|(w, p)| (p.len(), w))
        .collect();
    vocabulary.sort_by(|a, b| b.cmp(a));
    vocabulary.truncate(LIMIT);
    if let Ok(text) = fs::read_to_string(out.join("words.txt")) {
        vocabulary = text.lines().map(|w| (0, w.to_owned())).collect();
    }
    let index: BTreeMap<_, _> = vocabulary
        .iter()
        .enumerate()
        .map(|(i, (_, w))| (w.as_str(), i as u16))
        .collect();
    let mut file = vec![];
    let mut counts = [0; 3];
    for r in &rows {
        let labels: BTreeSet<_> = r
            .words
            .iter()
            .filter_map(|w| index.get(w.as_str()))
            .collect();
        let part = split[r.project];
        // A name with no known word teaches nothing about the known ones.
        if labels.is_empty() && part == 0 {
            continue;
        }
        counts[usize::from(part)] += 1;
        file.extend([part, u8::from(r.optimised)]);
        file.extend(r.tokens.iter().flat_map(|t| t.to_le_bytes()));
        let mut six = [u16::MAX; 6];
        six.iter_mut().zip(&labels).for_each(|(s, l)| *s = **l);
        file.extend(six.iter().flat_map(|l| l.to_le_bytes()));
    }
    fs::create_dir_all(out).map_err(|e| e.to_string())?;
    let mut f = fs::File::create(out.join("rows.bin")).map_err(|e| e.to_string())?;
    f.write_all(&file).map_err(|e| e.to_string())?;
    let list: String = vocabulary.iter().map(|(_, w)| format!("{w}\n")).collect();
    fs::write(out.join("words.txt"), list).map_err(|e| e.to_string())?;
    let list: String = projects
        .iter()
        .map(|(name, &id)| format!("{name}\t{}\n", split[id]))
        .collect();
    fs::write(out.join("projects.tsv"), list).map_err(|e| e.to_string())?;
    println!(
        "projects={} train={} validation={} test={} words={}",
        projects.len(),
        counts[0],
        counts[1],
        counts[2],
        vocabulary.len()
    );
    Ok(())
}
