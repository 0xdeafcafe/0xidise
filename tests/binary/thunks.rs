use super::*;

const HOST: &str = "[analysis]\nbridge_calls=true";

#[test]
fn forwarding_jump_reads_the_live_slot_after_pushing_the_continuation() {
    // push 42; call 1020; ret. The slot aliases the saved continuation.
    let code = [0x6a, 42, 0xe8, 25, 0, 0, 0, 0xc3];
    let stub = [0xff, 0x25, 0xf8, 0x0f, 0, 0];
    assert!(profiled("", &code, &stub).skipped.contains_key(&0x1000));
    let t = profiled(HOST, &code, &stub);
    assert_eq!(t.indirect_sites.get(&(0x1000, 0x1002)), Some(&4));
    // The forwarder itself also exports, as a tail transfer to the host.
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let test = r#"
struct Bus { step:usize, stop:usize, saved:u32 }
impl Bus {
    fn record(&mut self)->Result<(),usize>{
        self.step+=1;
        if self.stop==self.step { Err(self.step) } else { Ok(()) }
    }
}
impl Memory for Bus {
    type Error=usize;
    fn read(&mut self,a:u32,w:u8)->Result<u32,usize>{
        assert_eq!((self.step,a,w),(2,0xff8,4));
        self.record()?;
        Ok(self.saved)
    }
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),usize>{
        assert_eq!((a,w,x),if self.step==0 {(0xffc,4,42)}else{(0xff8,4,0x1007)});
        self.record()?;
        self.saved=x;
        Ok(())
    }
}
impl Host for Bus {
    fn dispatch(&mut self,_:Transfer,_:u32,_:&[u32])->Result<u32,usize>{unreachable!()}
}
impl WordHost for Bus {
    fn dispatch_words<const N:usize>(&mut self,target:u32,args:&[u32])->Result<[u32;N],usize>{
        assert_eq!(self.step,3);
        assert_eq!(target,0x1007);
        assert_eq!(args,[1,2,3,4,0xff8,6,7,8,0x1007,4,0,0x1002]);
        self.record()?;
        Ok([10,20,30,40,60,70,80].as_slice().try_into().unwrap())
    }
}
fn main(){
    for stop in 1..=5 {
        let mut bus=Bus{step:0,stop,saved:0};
        let got=ROOT(1,2,3,4,0x1000,6,7,8,&mut bus);
        assert_eq!(got,if stop<5{Err(stop)}else{Ok(10)});
        assert_eq!(bus.step,stop.min(4));
    }
}"#;
    common::compile_and_run(
        "forwarding_jump",
        &(t.source() + &test.replace("ROOT", &t.graph.functions[&0x1000].symbol)),
    );
}

#[test]
fn forwarding_is_limited_to_checked_indirect_calls() {
    let code = [0xe8, 27, 0, 0, 0, 0xc3];
    for stub in [
        &[0xff, 0x24, 0x24][..],
        &[0x8b, 1, 0xff, 0x60, 8],
        &[0xff, 0xe0],
    ] {
        let t = profiled(HOST, &code, stub);
        assert_eq!(t.indirect_sites.get(&(0x1000, 0x1000)), Some(&0));
    }
    for stub in [
        &[0x64, 0xff, 0x20][..],
        &[0xff, 0x24, 0x85, 0, 0, 0, 0],
        &[0x8b, 0x21, 0xff, 0x24, 0x24],
        &[0xf0, 0xff, 0x20],
    ] {
        assert!(profiled(HOST, &code, stub).skipped.contains_key(&0x1000));
    }
}

#[test]
fn depth_limit_only_bridges_the_edge_that_exceeds_it() {
    // Root calls a wrapper that consumes 4 bytes and calls a leaf.
    let mut image = caller(
        &[0x6a, 7, 0xe8, 25, 0, 0, 0, 0xc3],
        &[0xe8, 27, 0, 0, 0, 0xc2, 4, 0],
    );
    image[0x140..0x146].copy_from_slice(&[0xb8, 4, 0, 0, 0, 0xc3]);
    let translate = |bridge| {
        let config = format!("[analysis]\nmax_call_depth=1\nbridge_calls={bridge}");
        let profile = oxidise::binary::Profile::from_toml(&config).unwrap();
        oxidise::binary::translate_with_profile(&image, &profile).unwrap()
    };
    assert_eq!(translate(false).skipped[&0x1000], "call depth limit");
    let t = translate(true);
    assert!(t.graph.functions[&0x1000].calls_word_host);
    assert!(!t.graph.functions[&0x1020].calls_word_host);
    assert!(!t.graph.functions[&0x1040].calls_word_host);
    assert!(
        t.bridge_report()
            .contains("00001000\t00001020\t4\tcall depth limit")
    );
}

#[test]
fn forwarding_argument_write_back_stays_observable() {
    let code = [0x6a, 5, 0xe8, 25, 0, 0, 0, 0xc3];
    let mut stub = [0x8b, 0x44, 0x24, 4, 0x89, 0x44, 0x24, 4, 0xff, 0x60, 28];
    let t = profiled(HOST, &code, &stub);
    assert_eq!(t.indirect_sites.get(&(0x1000, 0x1002)), Some(&4));
    // Count actual translated stores, excluding the adapter's default methods.
    // Two belong to the caller, one to its inlined stub and one to the stub.
    let source = t.graph.source();
    assert_eq!(source.matches(".write(").count(), 4);
    stub[7] = 0; // A store to the continuation cannot be ignored.
    assert!(profiled(HOST, &code, &stub).skipped.contains_key(&0x1000));
}

#[test]
fn adjusted_receiver_reaches_a_replaceable_host_binding() {
    // push 42; call thunk; ret
    let caller = [0x6a, 42, 0xe8, 25, 0, 0, 0, 0xc3];
    // mov ecx,[esp+4]; add ecx,8; mov [esp+4],ecx; jmp [0x2000]
    let stub = [
        0x8b, 0x4c, 0x24, 4, 0x83, 0xc1, 8, 0x89, 0x4c, 0x24, 4, 0xff, 0x25, 0, 0x20, 0, 0,
    ];
    let t = profiled(HOST, &caller, &stub);
    let entry = &t.graph.functions[&0x1000];
    assert!(entry.calls_word_host);
    assert_eq!(t.indirect_sites[&(0x1000, 0x1002)], 4);
    let check = r#"
#[derive(Default)]
struct Ram {
    words:std::collections::BTreeMap<u32,u32>,
    events: Vec<(char,u32)>,
    fail:usize
}
impl Memory for Ram {
    type Error=usize;
    fn read(&mut self,a:u32,w:u8)->Result<u32,usize>{
        assert_eq!(w,4);
        self.events.push(('r',a));
        if self.events.len()==self.fail {return Err(self.fail)}
        Ok(self.words[&a])
    }
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),usize>{
        assert_eq!(w,4);
        self.events.push(('w',a));
        if self.events.len()==self.fail {return Err(self.fail)}
        self.words.insert(a,v); Ok(())
    }
}
fn run(h:&mut Hooks<Ram,Vec<u8>>)->Result<u32,HookError<usize>> {
    ROOT(1,3,4,0x1000,6,7,8,h)
}
fn main(){
    let mut h=Hooks::with_log(Ram::default(),Vec::new());
    h.memory.words.insert(0x2000,0x4455);
    let Err(HookError::MissingGuest(call))=run(&mut h) else {panic!()};
    assert_eq!((call.target,call.site,call.return_address,call.cleanup_bytes),(0x4455,Some(0x1002),0x1007,4));
    assert_eq!(call.registers.ecx,50);
    assert!(String::from_utf8_lossy(&h.log).contains("missing guest 0x00004455"));
    h.reload_fallbacks("guest 0x4455 4 12").unwrap();
    assert!(h.reload_fallbacks("import unlisted 2").is_err());
    assert_eq!(run(&mut h),Ok(12));
    h.bind_guest(0x4455,0,|_,_|panic!());
    assert_eq!(run(&mut h),Err(HookError::CleanupMismatch{target:0x4455,expected:4,actual:0}));
    h.reload_fallbacks("").unwrap();
    h.fallback_guest(0x4455,4,99);
    assert_eq!(run(&mut h),Ok(99));
    assert!(String::from_utf8_lossy(&h.log).contains("fallback guest"));
    h.bind_guest(0x4455,4,|ram,call|{
        let v=call.argument(ram,0)?;
        assert_eq!(v,50);
        ram.write(0x48,4,v)?;
        Ok(call.returning(v+1))
    });
    let expected=[('w',0xffc),('w',0xff8),('r',0xffc),('w',0xffc),('r',0x2000),('r',0xffc),('w',0x48),('r',0xff8)];
    for n in 1..=9 {
        h.memory.events.clear();
        h.memory.fail=n;
        assert_eq!(run(&mut h),if n==9{Ok(51)}else{Err(HookError::Host(n))});
        assert_eq!(h.memory.events,expected[..n.min(8)]);
    }
    h.memory.fail=0;
    h.bind_guest(0x4455,4,|ram,call|{
        ram.write(call.esp,4,7)?;
        Ok(call.returning(0))
    });
    assert_eq!(run(&mut h),Err(HookError::Target(TargetError{expected:0x1007,actual:7})));
    h.unbind_guest(0x4455);
    assert!(matches!(run(&mut h),Err(HookError::MissingGuest(_))));
    h.bind_guest(0x4455,4,|_,_|Err(55));
    assert_eq!(run(&mut h),Err(HookError::Host(55)));
    h.memory.words.insert(0x2000,0x6666);
    assert!(matches!(run(&mut h),Err(HookError::MissingGuest(c)) if c.target==0x6666));
    let args=[1,2,3,4,100,6,7,8,9,4,32];
    h.bind_guest(0x4455,4,|_,call|Ok(GuestRegisters{ebp:0,..call.registers}));
    assert!(matches!(h.dispatch_words::<7>(0x4455,&args),Err(HookError::PreservedRegister{..})));
    assert!(matches!(h.dispatch_words::<1>(0x4455,&args),Err(HookError::InvalidCall(_))));
    assert!(matches!(h.dispatch_words::<7>(0x4455,&args[..9]),Err(HookError::InvalidCall(_))));
}
"#.replace("ROOT",&entry.symbol);
    common::compile_and_run("guest-hooks", &(t.source_with_hooks() + &check));
}
