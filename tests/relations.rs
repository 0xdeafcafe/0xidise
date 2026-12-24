mod common;
use oxidise::ir::{
    Binary, Block, Cast, Exit, Function, GuestHandle, LinkedGraph, Linker, MEMORY_SOURCE, Op,
    StringIndex, Symbols,
    Type::{U8, U16, U32},
    Value::Slot,
};
use std::collections::BTreeMap;

fn callbacks(
    change: impl Fn(&mut StringIndex, &mut BTreeMap<u32, Function>, &mut Symbols),
) -> LinkedGraph {
    let mut index = StringIndex::default();
    let mut symbols = Symbols::default();
    let mut defs = BTreeMap::new();
    for (anchor, topic) in [(0x100u32, "engine"), (0x200, "pump"), (0x300, "valve")] {
        let text = anchor + 0x10000;
        symbols.strings.insert(text, topic.to_owned());
        symbols.modules.insert(anchor, topic.to_owned());
        symbols.modules.insert(anchor + 1, topic.to_owned());
        index.callback_table_at(0x8000 + anchor, &[anchor, anchor + 1]);
        index.global_access(anchor + 1, 0x1234, false);
        index.reference(anchor, topic);
        defs.insert(
            anchor,
            Function {
                inputs: vec![],
                body: Block::returning(text.into()),
            },
        );
        let mut ops = vec![];
        let mut next = 5;
        for lane in 0..4 {
            ops.push(Op::Binary(Binary::Add, Slot(0), (4 * lane as u32).into()));
            let address = Slot(next);
            next += 1;
            let ty = [U32, U16, U8, U32][lane];
            ops.push(Op::Load { address, ty });
            let mut value = Slot(next);
            next += 1;
            if ty == U16 {
                ops.push(Op::Cast(Cast::SignExtend, value, U32));
                value = Slot(next);
                next += 1;
            } else if ty == U8 {
                // A dead register update must not hide the live byte store.
                ops.push(Op::Cast(Cast::ZeroExtend, value, U32));
                next += 1;
            }
            ops.push(Op::Store {
                address: Slot(1 + lane),
                value,
            });
        }
        let inputs = ["source", "d0", "d1", "d2", "d3"]
            .into_iter()
            .map(|name| (name.to_string(), U32))
            .collect();
        defs.insert(
            anchor + 1,
            Function {
                inputs,
                body: Block {
                    ops,
                    exit: Exit::Return(Slot(1)),
                },
            },
        );
    }
    change(&mut index, &mut defs, &mut symbols);
    Linker::default()
        .with_structural_recovery(&index)
        .with_symbols(symbols)
        .link_named(defs.keys().copied(), |id| {
            Ok(Some((defs[&id].clone(), None)))
        })
        .unwrap()
}

#[test]
fn matching_views_preserve_overlaps_and_fault_prefixes() {
    let graph = callbacks(|_, _, _| {});
    let source = graph.source();
    assert_eq!(graph.relations.len(), 3, "{source}");
    assert!(
        graph
            .relations
            .iter()
            .all(|e| e.displacement == Some(4) && e.globals == 1)
    );
    assert_eq!(source.matches("fn copy_fields_to").count(), 1, "{source}");
    assert_eq!(source.matches(".copy_fields_to(").count(), 3);
    let driver = r#"
#[derive(Debug,Clone,PartialEq)]
struct Ram{words:[u32;5],trace:Vec<(u32,u8,Option<u32>)>,stop:usize}
impl Memory for Ram{
    type Error=usize;
    fn read(&mut self,a:u32,w:u8)->Result<u32,usize>{
        self.trace.push((a,w,None));
        if self.trace.len()==self.stop{return Err(self.stop)}
        Ok(self.words[a as usize/4] & (u32::MAX >> (32-w*8)))
    }
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),usize>{
        self.trace.push((a,w,Some(v)));
        if self.trace.len()==self.stop{return Err(self.stop)}
        let mask = u32::MAX >> (32-w*8);
        let word=&mut self.words[a as usize/4];
        *word=(*word & !mask) | v;
        Ok(())
    }
}
fn reference(m:&mut Ram,d:[u32;4])->Result<u32,usize>{
    for (i,dst) in d.into_iter().enumerate(){
        let value=m.read(i as u32*4,[4,2,1,4][i])?;
        let word=if i==1 {value as i16 as u32} else {value};
        m.write(dst,[4,4,1,4][i],word)?;
    }
    Ok(d[0])
}
fn main(){
    for stop in 1..=9 {
        for d in [[4,8,12,16],[0,0,0,0],[12,8,4,0]]{
            let mut a=Ram{words:[0x9876_dead,0xdead_beef,0x1234_5678,12,13],trace:vec![],stop};
            let mut b=a.clone();
            assert_eq!(pump::copy_fields(0,d[0],d[1],d[2],d[3],&mut a),reference(&mut b,d));
            assert_eq!(a,b);
        }
    }
}
"#;
    common::compile_and_run(
        "structural-projection",
        &format!("{MEMORY_SOURCE}\n{source}\n{driver}"),
    );
}

#[test]
fn weak_or_ambiguous_relationships_abstain() {
    let graph = callbacks(|index, _, _| {
        for id in [0x101, 0x201, 0x301] {
            index.global_access(id, 0x1234, true);
        }
    });
    assert!(graph.relations.is_empty());
    let graph = callbacks(|index, _, _| {
        index.callback_table_at(0x9000, &[0x101]);
        index.exclude_from_grouping(0x201);
    });
    assert!(graph.relations.is_empty());
}

#[test]
fn sharing_a_type_does_not_justify_moving_effects() {
    let graph = callbacks(|_, defs, _| {
        defs.get_mut(&0x201)
            .unwrap()
            .body
            .ops
            .insert(2, Op::StoreFence);
    });
    assert_eq!(graph.relations.len(), 3);
    assert!(!graph.source().contains("copy_fields_to"));
    assert!(graph.source().contains("store_fence()"));
}

#[test]
fn partial_copies_do_not_name_the_entire_function() {
    let graph = callbacks(|_, defs, _| {
        defs.get_mut(&0x201).unwrap().body.ops.push(Op::StoreFence);
    });
    let f = &graph.functions[&0x201];
    assert!(f.source.contains(".copy_fields_to("));
    assert_eq!(f.symbol, "pump::sub_00000201");
}

#[test]
fn copies_keep_their_module_when_names_collide() {
    let graph = callbacks(|_, _, symbols| {
        for id in [0x100, 0x101] {
            symbols.modules.insert(id, "pump".into());
        }
    });
    let a = &graph.functions[&0x101].symbol;
    let b = &graph.functions[&0x201].symbol;
    assert_ne!(a, b);
    assert!(a.starts_with("pump::copy_fields"));
    assert!(b.starts_with("pump::copy_fields"));
}

#[test]
fn inconsistent_access_order_cannot_merge() {
    let graph = callbacks(|_, defs, _| {
        let ops = &mut defs.get_mut(&0x301).unwrap().body.ops;
        for op in ops {
            if let Op::Binary(Binary::Add, Slot(0), v) = op {
                if *v == 0u32.into() {
                    *v = 12u32.into();
                } else if *v == 12u32.into() {
                    *v = 0u32.into();
                }
            }
        }
    });
    assert!(
        graph
            .relations
            .iter()
            .all(|edge| edge.left != 0x301 && edge.right != 0x301)
    );
    assert!(!graph.relations.is_empty());
}

#[test]
fn handle_preserves_high_bits_and_wrapping() {
    for raw in [0, 1, 0x1234_5678, 0xffff_ffff] {
        let handle = GuestHandle::<0xffff, 0x10002>::from_raw(raw);
        assert_eq!(handle.raw(), raw);
        assert_eq!(handle.byte_offset(), (raw & 0xffff).wrapping_mul(0x10002));
    }
}

#[test]
fn compiled_index_preserves_wrapping_addresses_and_read_errors() {
    let f = Function {
        inputs: vec![("raw".into(), U32), ("base".into(), U32)],
        body: Block {
            ops: vec![
                Op::Binary(Binary::And, Slot(0), 0xffffu32.into()),
                Op::Binary(Binary::Mul, Slot(2), 0x10002u32.into()),
                Op::Binary(Binary::Add, Slot(1), Slot(3)),
                Op::Load {
                    address: Slot(4),
                    ty: U32,
                },
            ],
            exit: Exit::Return(Slot(5)),
        },
    };
    let mut symbols = Symbols::default();
    symbols
        .functions
        .insert(1, ("pool".into(), "lookup".into()));
    let link = |l: Linker| {
        l.with_symbols(symbols.clone())
            .link_named([1], |_| Ok(Some((f.clone(), None))))
            .unwrap()
    };
    assert!(!link(Linker::default()).source().contains("GuestHandle"));
    let source = link(Linker::default().with_structural_recovery(&StringIndex::default())).source();
    assert!(
        source.contains("(raw & 0xffff).wrapping_mul(65538)"),
        "{source}"
    );
    let driver = r#"
fn main(){
    for raw in [0u32,1,0x1234_5678,0xffff_ffff] {
        for base in [0u32,0xffff_ffff,0xabcd_0000] {
            let expected=base.wrapping_add((raw&0xffff).wrapping_mul(0x10002));
            for value in [Err(7u32),Ok(0xaaaa_5555)] {
                let mut reads=vec![];
                let result=pool::lookup(raw,base,|a,w|{reads.push((a,w));value});
                assert_eq!(reads,[(expected,4)]);
                assert_eq!(result,value);
            }
        }
    }
}
"#;
    common::compile_and_run("structural-index", &format!("{source}\n{driver}"));
}

#[test]
fn cleared_record_uses_one_destination_and_a_scoped_name() {
    let graph = callbacks(|_, defs, _| {
        for id in [0x101, 0x201, 0x301] {
            let f = defs.get_mut(&id).unwrap();
            // The three independent inputs become offsets on d0. Keep slot
            // numbers stable by defining those three addresses at entry.
            f.inputs.truncate(2);
            let mut prefix = vec![];
            for offset in [4u32, 8, 12] {
                prefix.push(Op::Binary(Binary::Add, Slot(1), offset.into()));
            }
            for address in [1, 2, 3, 4, 1, 2, 3, 4] {
                prefix.push(Op::Store {
                    address: Slot(address),
                    value: 0u32.into(),
                });
            }
            f.body.ops.splice(..0, prefix);
        }
    });
    let f = &graph.functions[&0x201];
    assert_eq!(f.symbol, "pump::write_record", "{}", f.source);
    assert!(f.source.contains("for _ in 0..2"));
    assert!(
        f.source.contains(".copy_fields_to(memory, d0)?;"),
        "{}",
        f.source
    );
    assert!(!graph.source().contains("destinations: ["));
}
