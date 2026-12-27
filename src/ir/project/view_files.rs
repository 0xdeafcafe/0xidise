//! Put guest views beside their consumers in the parallel views/ tree.
//! Only the file changes. Cross-file references still go through views/mod.rs.
use super::{BTreeMap, BTreeSet, RecoveredStruct, Unit, full};
use crate::ir::validate::valid_name;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Family<'a> {
    Named(&'a str),
    Part(u32),
    Shared,
}

// Mirror the function writer's page heads for anonymous, unreserved functions.
// Count every function, including ones that do not access a view.
fn consumers<'a>(unit: &'a Unit<'_>) -> BTreeMap<u32, Family<'a>> {
    let (mut head, mut count, mut bytes) = (0, 0, 0);
    let mut families = BTreeMap::new();
    for (&id, f) in &unit.functions {
        let name = f
            .symbol
            .split_once("::")
            .map(|(module, _)| module)
            .or_else(|| unit.sections.get(&id).map(String::as_str));
        let family = if let Some(name) = name.filter(|s| s.len() <= 96 && valid_name(s)) {
            Family::Named(name)
        } else if let Some(&page) = unit.pages.get(&id) {
            Family::Part(page)
        } else {
            if count == 0 || full(count, bytes + f.source.len()) {
                head = id;
                count = 0;
                bytes = 0;
            }
            count += 1;
            bytes += f.source.len();
            Family::Part(head)
        };
        families.insert(id, family);
    }
    families
}

fn owner<'a>(view: &RecoveredStruct, families: &BTreeMap<u32, Family<'a>>) -> Family<'a> {
    let mut users = view
        .functions
        .iter()
        .filter_map(|id| families.get(id).copied());
    let Some(first) = users.next() else {
        return Family::Shared;
    };
    if users.all(|f| f == first) {
        first
    } else {
        Family::Shared
    }
}

fn unique(taken: &mut BTreeSet<String>, stem: &str, next: &mut usize) -> String {
    loop {
        let name = if *next == 1 {
            stem.to_owned()
        } else {
            format!("{stem}_{next}")
        };
        *next += 1;
        if taken.insert(name.clone()) {
            return name;
        }
    }
}

pub(super) fn pages<'a>(unit: &Unit<'a>) -> Vec<(String, Vec<&'a RecoveredStruct>)> {
    let families = consumers(unit);
    let mut groups = BTreeMap::<_, Vec<_>>::new();
    for &view in &unit.views {
        groups.entry(owner(view, &families)).or_default().push(view);
    }

    // Reserve real module names first. A family "items_2" must not collide
    // with an overflow page of "items", nor "shared" with cross-family views.
    let mut taken = BTreeSet::new();
    let groups = groups
        .into_iter()
        .map(|(family, views)| {
            let stem = match family {
                Family::Named(name) => name.to_owned(),
                Family::Part(head) => format!("part_{head:08x}"),
                Family::Shared => "shared".into(),
            };
            (unique(&mut taken, &stem, &mut 1), views)
        })
        .collect::<Vec<_>>();

    let mut pages = Vec::new();
    for (stem, mut views) in groups {
        views.sort_by_key(|&v| (v.functions.first().copied(), v.name.as_str()));
        let mut name = stem.clone();
        let mut suffix = 2;
        let mut page = Vec::new();
        let mut bytes = 0;
        for view in views {
            // Keep a single oversized impl intact.
            if !page.is_empty() && full(page.len(), bytes + view.source.len()) {
                pages.push((name, page));
                name = unique(&mut taken, &stem, &mut suffix);
                page = Vec::new();
                bytes = 0;
            }
            bytes += view.source.len();
            page.push(view);
        }
        pages.push((name, page));
    }
    pages
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{Block, Function, RustFunction};

    fn function(symbol: &str) -> RustFunction {
        let mut f = Function {
            inputs: vec![],
            body: Block::returning(0u32.into()),
        }
        .compile()
        .unwrap();
        f.symbol = symbol.into();
        f
    }

    fn view(name: &str, ids: &[u32]) -> RecoveredStruct {
        RecoveredStruct {
            name: name.into(),
            functions: ids.to_vec(),
            inference: None,
            fields: vec![],
            source: String::new(),
        }
    }

    #[test]
    fn follows_modules_sections_and_reserved_pages_without_duplicating_shared_views() {
        let named = function("geometry::distance");
        let other = function("sub");
        let views = [
            view("Bounds", &[1]),
            view("Position", &[2, 3]),
            view("Surface", &[1, 2]),
            view("Buffer", &[4]),
        ];
        let unit = Unit {
            functions: BTreeMap::from([(1, &named), (2, &other), (3, &other), (4, &other)]),
            views: views.iter().rev().collect(),
            shared_views: BTreeMap::new(),
            types: BTreeMap::new(),
            sections: BTreeMap::from([
                (1, "ignored".into()),
                (2, "points".into()),
                (3, "points".into()),
            ]),
            pages: BTreeMap::from([(3, 5), (4, 6)]),
            part: None,
        };
        let pages = pages(&unit);
        let map: BTreeMap<_, _> = pages
            .iter()
            .map(|(page, items)| {
                assert_eq!(items.len(), 1);
                (page.as_str(), items[0].name.as_str())
            })
            .collect();
        assert_eq!(
            map,
            BTreeMap::from([
                ("geometry", "Bounds"),
                ("points", "Position"),
                ("shared", "Surface"),
                ("part_00000006", "Buffer")
            ])
        );
    }

    #[test]
    fn reserves_real_names_and_bounds_pages_by_count_and_bytes() {
        let items = function("items::get");
        let second = function("items_2::get");
        let mut views = (0..34)
            .map(|id| view(&format!("Row{id:02}"), &[1]))
            .collect::<Vec<_>>();
        views[33].source = "a".repeat(48 * 1024);
        views.push(view("Other", &[2]));
        let unit = Unit {
            functions: BTreeMap::from([(1, &items), (2, &second)]),
            views: views.iter().rev().collect(),
            ..Default::default()
        };
        let pages = pages(&unit);
        let sizes: Vec<_> = pages
            .iter()
            .map(|(p, views)| (p.as_str(), views.len()))
            .collect();
        assert_eq!(
            sizes,
            [
                ("items", 32),
                ("items_3", 1),
                ("items_4", 1),
                ("items_2", 1)
            ]
        );
        assert_eq!(pages[0].1[0].name, "Row00");
        assert_eq!(pages[3].1[0].name, "Other");
    }

    #[test]
    fn anonymous_pages_count_functions_without_views_and_reject_bad_stems() {
        let f = function("sub");
        let v = view("V", &[34]);
        let unit = Unit {
            functions: (1..=34).map(|id| (id, &f)).collect(),
            views: vec![&v],
            sections: BTreeMap::from([(34, "../mod".into())]),
            ..Default::default()
        };
        assert_eq!(pages(&unit)[0].0, "part_00000021");
    }
}
