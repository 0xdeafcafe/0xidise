//! What stands between a whole program and its clean form: closed groups of
//! callers, one reason for each function, and what fixing one kind of reason
//! would give.
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

type Graph = BTreeMap<u32, BTreeSet<u32>>;

/// Facts about a program that [super::clean] finds on its way.
#[derive(Default)]
pub struct Survey {
    /// The functions to report on.
    pub wanted: BTreeSet<u32>,
    /// Direct calls and jumps from every known function to another.
    pub calls: Graph,
    /// Functions that something besides a known direct call may reach, and
    /// what says so.
    pub roots: BTreeMap<u32, &'static str>,
    /// Why a function has no clean form, whatever its callees are.
    pub own: BTreeMap<u32, String>,
    /// The part of the program each function belongs to.
    pub domains: BTreeMap<u32, String>,
}

/// Strongly connected components, callees first.
fn components(calls: &Graph, nodes: &BTreeSet<u32>) -> Vec<Vec<u32>> {
    let (mut index, mut low) = (BTreeMap::new(), BTreeMap::new());
    let (mut stack, mut open) = (Vec::new(), BTreeSet::new());
    let mut out = Vec::new();
    let next = |id: u32| -> Vec<u32> {
        let to = calls.get(&id).into_iter().flatten().copied();
        to.filter(|to| nodes.contains(to)).collect()
    };
    for &start in nodes {
        if index.contains_key(&start) {
            continue;
        }
        let mut work = vec![(start, next(start), 0)];
        index.insert(start, index.len());
        low.insert(start, index[&start]);
        stack.push(start);
        open.insert(start);
        while let Some((id, to, at)) = work.last_mut() {
            let id = *id;
            if let Some(&callee) = to.get(*at) {
                *at += 1;
                if !index.contains_key(&callee) {
                    index.insert(callee, index.len());
                    low.insert(callee, index[&callee]);
                    stack.push(callee);
                    open.insert(callee);
                    let all = next(callee);
                    work.push((callee, all, 0));
                } else if open.contains(&callee) {
                    let least = low[&id].min(index[&callee]);
                    low.insert(id, least);
                }
                continue;
            }
            work.pop();
            if let Some((parent, ..)) = work.last() {
                let least = low[parent].min(low[&id]);
                low.insert(*parent, least);
            }
            if low[&id] == index[&id] {
                let mut one = Vec::new();
                while let Some(member) = stack.pop() {
                    open.remove(&member);
                    one.push(member);
                    if member == id {
                        break;
                    }
                }
                one.sort_unstable();
                out.push(one);
            }
        }
    }
    out
}

/// A group of functions, and the ones among them that others call.
pub struct Group {
    pub members: BTreeSet<u32>,
    pub doors: BTreeSet<u32>,
}

/// The kind of a reason, without the names in it.
pub fn class(why: &str) -> &'static str {
    let address = || {
        let word = why.split("0x").nth(1).unwrap_or_default();
        let word = word.split(|c: char| !c.is_ascii_hexdigit()).next();
        u32::from_str_radix(word.unwrap_or_default(), 16).unwrap_or(0)
    };
    let has = |text: &str| why.contains(text);
    if has("its callers through a pointer are unknown") {
        if why.starts_with("returns st") {
            "possible x87 result through a pointer"
        } else if why.starts_with("returns xmm") {
            "possible XMM result through a pointer"
        } else {
            "possible integer register result through a pointer"
        }
    } else if has("calls through a pointer") || has("the function in") {
        "callback"
    } else if has("through the host") {
        "callee without a converted form"
    } else if has("also returns") || has("reads another register from") {
        "extra register results"
    } else if has("needs the machine") {
        "machine instruction"
    } else if has("reads or writes memory") {
        "vector memory access"
    } else if has("runs in its caller's frame") {
        "runs in its caller's frame"
    } else if has("follows the result of") {
        "pointer result of a refused callee"
    } else if has("no typed base in") {
        // A small number is an offset, not a place in the image.
        if (0x1_0000..0x1000_0000).contains(&address()) {
            "global without an owner row"
        } else {
            "pointer without a type"
        }
    } else if has("somewhere else each time") || has("steps through") || has("has moved") {
        "pointer that moves"
    } else if has("leads to a row") || has("passes a row") || has("one of several rows") {
        "row of elements"
    } else if has("as a number") {
        "address used as a number"
    } else if has("changes the pointer") || has("another owner") || has("leaves its buffer") {
        "stores a pointer"
    } else if has("no single field") || has("another width") || has("has no type") {
        "field layout"
    } else if has("has no table") || has("no size for") || has("reads inside the pointer") {
        "field layout"
    } else if has("several types") || has("could be any of") || has("only sometimes") {
        "pointer to one of several types"
    } else if has("Float32") || has("floating-point") {
        "floating point"
    } else if has("cannot follow") || has("without its other arm") || has("something else apart") {
        "form the binder does not follow"
    } else if has("returns an address") || has("returns a pointer") {
        "returns an address"
    } else if has("result analysis") || has("link at") || has("differ from call") {
        "tool fault"
    } else if has("left undefined") || has("nobody set") {
        "undefined register"
    } else if has("uses the stack pointer") {
        if has("passes the address") {
            "local passed by address"
        } else if has("indexes its frame") {
            "array in the frame"
        } else if has("address of a local") {
            "address of a local kept or computed with"
        } else if has("shares its frame") {
            "callee reads the caller's frame"
        } else {
            "frame slot left in memory"
        }
    } else if has("adds two pointers") || has("shared reference") {
        "aliasing"
    } else {
        "other"
    }
}

const RENDER: &str = "render";
const SIM: &str = "sim";

impl Survey {
    /// Closed groups. A function that only one group calls belongs to it.
    pub fn groups(&self) -> Vec<Group> {
        let mut callers = Graph::new();
        for (&from, to) in &self.calls {
            for &to in to {
                callers.entry(to).or_default().insert(from);
            }
        }
        let none = BTreeSet::new();
        let callers = |id: &u32| callers.get(id).unwrap_or(&none);
        let mut home = BTreeMap::new();
        let mut groups: Vec<BTreeSet<u32>> = Vec::new();
        for one in components(&self.calls, &self.wanted) {
            home.extend(one.iter().map(|&id| (id, groups.len())));
            groups.push(one.into_iter().collect());
        }
        let root = |id: &u32| {
            self.roots.contains_key(id)
                || callers(id).is_empty()
                || callers(id).iter().any(|c| !self.wanted.contains(c))
        };
        loop {
            let mut changed = false;
            // Callers come last, so one round takes most chains in.
            for n in (0..groups.len()).rev() {
                if groups[n].is_empty() || groups[n].iter().any(root) {
                    continue;
                }
                let outside: BTreeSet<usize> = (groups[n].iter())
                    .flat_map(callers)
                    .map(|c| home[c])
                    .filter(|&g| g != n)
                    .collect();
                if let [one] = outside.into_iter().collect::<Vec<_>>()[..] {
                    let all = std::mem::take(&mut groups[n]);
                    home.extend(all.iter().map(|&id| (id, one)));
                    groups[one].extend(all);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let mut out: Vec<_> = (groups.into_iter().enumerate())
            .filter(|(_, members)| !members.is_empty())
            .map(|(n, members)| {
                let away = |c: &u32| home.get(c) != Some(&n);
                let doors = members.iter().copied();
                let doors = doors.filter(|id| root(id) || callers(id).iter().any(away));
                Group {
                    doors: doors.collect(),
                    members,
                }
            })
            .collect();
        out.sort_by_key(|g| g.members.first().copied());
        out
    }

    /// Where a group belongs, and whether it or what it calls lies on both
    /// sides of the line between drawing and simulating.
    pub fn domain(&self, g: &Group) -> (&str, bool) {
        let of = |ids: &BTreeSet<u32>| {
            let mut out = BTreeMap::<&str, usize>::new();
            for name in ids.iter().filter_map(|id| self.domains.get(id)) {
                *out.entry(name.as_str()).or_default() += 1;
            }
            out
        };
        let both = |of: &BTreeMap<&str, usize>| of.contains_key(RENDER) && of.contains_key(SIM);
        let own = of(&g.members);
        let mut near = g.members.clone();
        near.extend((g.members.iter()).flat_map(|id| self.calls.get(id).into_iter().flatten()));
        let home = if both(&own) {
            "both"
        } else if let Some(side) = [RENDER, SIM].into_iter().find(|s| own.contains_key(s)) {
            side
        } else {
            let most = own.iter().max_by_key(|(_, n)| **n);
            most.map_or("unknown", |(name, _)| *name)
        };
        (home, both(&of(&near)))
    }

    fn class_of(&self, id: u32) -> Option<&'static str> {
        self.own.get(&id).map(|why| class(why))
    }

    /// The functions with a clean form if these classes were fixed.
    fn accepted(&self, fixed: &BTreeSet<&str>) -> BTreeSet<u32> {
        let good = |id: &u32| self.class_of(*id).is_none_or(|c| fixed.contains(c));
        let mut out: BTreeSet<u32> = self.calls.keys().copied().filter(good).collect();
        let mut callers = Graph::new();
        for (&from, to) in &self.calls {
            for &to in to {
                callers.entry(to).or_default().insert(from);
            }
        }
        let bad = self.calls.keys().filter(|id| !out.contains(id));
        let mut work: Vec<u32> = bad.copied().collect();
        while let Some(id) = work.pop() {
            for &from in callers.get(&id).into_iter().flatten() {
                if out.remove(&from) {
                    work.push(from);
                }
            }
        }
        out
    }

    /// The files of the report: name, text.
    pub fn report(&self, names: &BTreeMap<u32, String>) -> Vec<(String, String)> {
        let groups = self.groups();
        let mut home = BTreeMap::new();
        let mut listed = String::from("group\tentry\trole\tsize\tdoors\tdomain\tmixed\tevidence\n");
        for g in &groups {
            let label = format!("g{:08x}", g.members.first().unwrap());
            let (domain, mixed) = self.domain(g);
            let mixed = u8::from(mixed);
            for &id in &g.members {
                let door = g.doors.contains(&id);
                let role = if door { "door" } else { "private" };
                let why = match self.roots.get(&id) {
                    Some(why) => why,
                    None if door => "called from another group or by nothing known",
                    None => "",
                };
                let (size, doors) = (g.members.len(), g.doors.len());
                _ = writeln!(
                    listed,
                    "{label}\t{id:08x}\t{role}\t{size}\t{doors}\t{domain}\t{mixed}\t{why}"
                );
                home.insert(id, label.clone());
            }
        }
        let now = self.accepted(&BTreeSet::new());
        let mut first = String::from("entry\tgroup\tstatus\tclass\treason\tblocking_callee\n");
        for &id in &self.wanted {
            let group = &home[&id];
            _ = match (self.own.get(&id), now.contains(&id)) {
                (Some(why), _) => {
                    let why = why.replace(['\t', '\n'], " ");
                    let why: String = why.chars().take(200).collect();
                    writeln!(
                        first,
                        "{id:08x}\t{group}\trefused\t{}\t{why}\t",
                        class(&why)
                    )
                }
                (None, true) => writeln!(first, "{id:08x}\t{group}\taccepted\t\t\t"),
                (None, false) => {
                    // Follow refused callees to one with a reason of its own.
                    let (mut at, mut seen) = (id, BTreeSet::from([id]));
                    while !self.own.contains_key(&at) {
                        let to = self.calls[&at].iter().find(|to| {
                            self.calls.contains_key(to) && !now.contains(to) && !seen.contains(to)
                        });
                        let Some(&to) = to else { break };
                        seen.insert(to);
                        at = to;
                    }
                    let why = self.own.get(&at).map_or("", String::as_str);
                    let class = self.class_of(at).unwrap_or("cycle");
                    writeln!(
                        first,
                        "{id:08x}\t{group}\tcallee refused\t{class}\t{}\t{at:08x}",
                        class_text(why)
                    )
                }
            };
        }
        let count = |all: &BTreeSet<u32>| {
            let functions = self.wanted.intersection(all).count();
            let whole = |g: &&Group| g.members.is_subset(all);
            (functions, groups.iter().filter(whole).count())
        };
        let classes: BTreeSet<&'static str> = self
            .own
            .keys()
            .filter_map(|&id| self.class_of(id))
            .collect();
        let base = count(&now);
        let mut table = String::from(
            "class\tfunctions_with_it_first\tgroups_with_it\tfunctions_clean_if_fixed\tgroups_clean_if_fixed\n",
        );
        _ = writeln!(table, "(none fixed)\t\t\t{}\t{}", base.0, base.1);
        let mut rows = Vec::new();
        for &class in &classes {
            let with = |id: &u32| self.class_of(*id) == Some(class);
            let holders = self.wanted.iter().filter(|id| with(id)).count();
            let touched = groups.iter().filter(|g| g.members.iter().any(with)).count();
            let all = count(&self.accepted(&BTreeSet::from([class])));
            rows.push((all.1, all.0, holders, touched, class));
        }
        rows.sort_unstable_by(|a, b| b.cmp(a));
        for (whole, functions, holders, touched, class) in rows {
            _ = writeln!(table, "{class}\t{holders}\t{touched}\t{functions}\t{whole}");
        }
        // The best next class each time, given those before it.
        let mut order = String::from("step\tclass\tfunctions_clean\tgroups_clean\n");
        let mut fixed = BTreeSet::new();
        for step in 1..=classes.len() {
            let left = classes.iter().filter(|c| !fixed.contains(*c));
            let best = left.map(|&class| {
                let mut with = fixed.clone();
                with.insert(class);
                let (functions, whole) = count(&self.accepted(&with));
                (whole, functions, class)
            });
            let Some((whole, functions, class)) = best.max() else {
                break;
            };
            fixed.insert(class);
            _ = writeln!(order, "{step}\t{class}\t{functions}\t{whole}");
        }
        let mut sizes = BTreeMap::<usize, usize>::new();
        for g in &groups {
            *sizes.entry(g.members.len()).or_default() += 1;
        }
        let mut histogram = String::from("size\tgroups\n");
        for (size, n) in sizes {
            _ = writeln!(histogram, "{size}\t{n}");
        }
        // Least left to do first, then the smallest.
        let mut cheap: Vec<_> = (groups.iter())
            .map(|g| {
                let mut reach = g.members.clone();
                let mut work: Vec<u32> = g.members.iter().copied().collect();
                while let Some(id) = work.pop() {
                    for &to in self.calls.get(&id).into_iter().flatten() {
                        if reach.insert(to) {
                            work.push(to);
                        }
                    }
                }
                let left = reach.iter().filter(|id| self.own.contains_key(id));
                let kinds: BTreeSet<_> = left.clone().filter_map(|&id| self.class_of(id)).collect();
                (left.count(), g.doors.len(), g.members.len(), kinds, g)
            })
            .collect();
        cheap.sort_by_key(|c| (c.0, c.1, c.2, c.4.members.first().copied()));
        let mut cheapest =
            String::from("group\tdoor\tname\tsize\tdoors\trefused_in_reach\tclasses_left\n");
        for (left, doors, size, kinds, g) in cheap {
            let door = g.doors.first().or(g.members.first()).unwrap();
            let name = names.get(door).map_or("", String::as_str);
            let kinds: Vec<_> = kinds.into_iter().collect();
            let (label, kinds) = (&home[door], kinds.join(", "));
            _ = writeln!(
                cheapest,
                "{label}\t{door:08x}\t{name}\t{size}\t{doors}\t{left}\t{kinds}"
            );
        }
        [
            ("closed-groups-derived.tsv", listed),
            ("group-sizes.tsv", histogram),
            ("clean-first-reason.tsv", first),
            ("reason-classes.tsv", table),
            ("rule-order.tsv", order),
            ("cheapest-groups.tsv", cheapest),
        ]
        .map(|(name, text)| (name.to_owned(), text))
        .into()
    }
}

fn class_text(why: &str) -> String {
    let why = why.replace(['\t', '\n'], " ");
    why.chars().take(200).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn survey() -> Survey {
        // 1 calls 2 and 3, which call 4. 5 and 6 call each other, 1 calls 5.
        // 7 is known by its address and only 1 calls it. 9 is not wanted.
        let calls = [
            (1, vec![2, 3, 5, 7]),
            (2, vec![4]),
            (3, vec![4]),
            (4, vec![]),
            (5, vec![6]),
            (6, vec![5]),
            (7, vec![9]),
            (8, vec![7]),
            (9, vec![]),
        ];
        Survey {
            wanted: (1..=8).collect(),
            calls: calls.map(|(id, to)| (id, to.into_iter().collect())).into(),
            roots: [(7, "address")].into(),
            own: [
                (4, "calls through a pointer".to_owned()),
                (9, "needs the machine: Halt".to_owned()),
            ]
            .into(),
            domains: [(2, "render"), (3, "shared"), (7, "sim")]
                .map(|(id, name)| (id, name.to_owned()))
                .into(),
        }
    }

    #[test]
    fn a_group_that_calls_into_the_other_half_is_mixed() {
        let s = survey();
        let all: Vec<_> = s.groups().iter().map(|g| s.domain(g)).collect();
        assert_eq!(all, [("render", true), ("sim", false), ("unknown", false)]);
    }

    #[test]
    fn what_only_one_group_calls_is_private_to_it() {
        let groups = survey().groups();
        let all: Vec<Vec<u32>> = (groups.iter())
            .map(|g| g.members.iter().copied().collect())
            .collect();
        assert_eq!(all, [vec![1, 2, 3, 4, 5, 6], vec![7], vec![8]]);
        assert_eq!(groups[0].doors, [1].into());
        assert_eq!(groups[1].doors, [7].into());
    }

    #[test]
    fn a_fixed_class_frees_the_callers_too() {
        let s = survey();
        assert_eq!(s.accepted(&BTreeSet::new()), [5, 6].into());
        let one = s.accepted(&["callback"].into());
        assert_eq!(one, [2, 3, 4, 5, 6].into());
        let both = s.accepted(&["callback", "machine instruction"].into());
        assert_eq!(both, (1..=9).collect());
    }
}
