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
    assert!(t.skipped.contains_key(&0x1020));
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
    let source = t.source();
    assert_eq!(source.matches(".write(").count(), 3);
    stub[7] = 0; // A store to the continuation cannot be ignored.
    assert!(profiled(HOST, &code, &stub).skipped.contains_key(&0x1000));
}
