//! Generate freestanding i386 code from synthetic, independently split C
//! families. The label is the public C signature, never an instruction scan.
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::io::{self, Write};
use std::path::Path;
use std::process::{Command, Stdio};

type Family = (&'static str, &'static str);

// Templates use $X/$Y/$Z for independent scalar expressions, $K and $N for
// array stride and trip count. Only the family owns its outer expression.
const TRAIN: &[Family] = &[
    ("affine", "T r=$X*$Y+$Z;"),
    ("ratio", "T r=($X-$Y)/($Z+c);"),
    ("cross", "T r=($X*d-$Y*b)*$Z;"),
    ("quadratic", "T r=(($X*b+$Y)*b+$Z)*a;"),
    ("difference", "T r=($X-$Y)*($X+$Y);"),
    ("shift", "T r=$X+((T)s)*$Y-$Z;"),
    ("exchange", "T r=$X; if (s&$K) r=$Y-r; else r=r/$Z;"),
    ("minimum", "T x=$X,y=$Y; T r=x<y?x:y;"),
    (
        "piece",
        "T r=$X; if (r<b) r+=a; else if (r>c) r=$Y; else r*=$Z;",
    ),
    ("select", "T r=($X<$Y)?$Z:d;"),
    ("scatter", "T r=$X; p[$K]=r; r+=$Y; p[$N+9]=$Z;"),
    ("sequence", "T r=$X; for(int i=0;i<$N;i++) r+=p[i*$K]*b;"),
    ("reverse", "T r=$X; for(int i=$N;i>0;i--) r=(r+p[i])*a;"),
    (
        "threshold",
        "T r=$X; for(int i=0;i<n;i++) if (p[i]>c) r-=p[i]*$Y;",
    ),
    (
        "search",
        "T r=$X; for(int i=0;i<n;i++) {if(p[i*$K]>b) break; r+=a;}",
    ),
    (
        "maxscan",
        "T r=$X; for(int i=0;i<n;i++) {T q=p[i+$K]; if(q>r) r=q;}",
    ),
    ("running", "T r=$X; for(int i=0;i<n;i++){r*=$Y; p[i+$K]=r;}"),
    ("unroll", "T r=$X; for(int i=0;i<$N;i++){r+=p[i]; r*=$Z;}"),
    ("convert", "T r=(T)(s&$K)*$X+(T)(n|$N)*$Y;"),
    (
        "roundtrip",
        "volatile F t=$X; volatile D u=$Y; T r=(T)t*((T)u+$Z);",
    ),
];
const VALID: &[Family] = &[
    (
        "feedback",
        "T r=$X,q=$Y; for(int i=0;i<n;i++){T old=r; r=q+old*p[i+$K];q=old;}",
    ),
    ("three_way", "T r; if(s<0)r=$X;else if(s==0)r=$Y;else r=$Z;"),
    ("norm", "T x=$X,y=$Y,z=$Z; T r=x*x+y*y+z*z;"),
    ("strided", "T r=$X; for(int i=0;i<n;i+=$K) r=($Z+r)/p[i];"),
    (
        "split_sum",
        "T r=$X,q=$Y;for(int i=0;i<n;i++)if(i&1)r+=p[i];else q+=p[i]; r-=q;",
    ),
];
// Matrix, geometry, interpolation and stencil shapes only occur here.
const TEST: &[Family] = &[
    (
        "matrix",
        "T r=$X;for(int i=0;i<$N;i++)for(int j=0;j<$K;j++)r+=p[i*$K+j]*p[32+j];",
    ),
    (
        "triangle",
        "T r=$X;for(int i=0;i<$N;i++)for(int j=0;j<=i;j++)r+=p[i*$N+j];",
    ),
    ("lerp", "T x=$X,y=$Y;T r=x+($Z)*(y-x);"),
    ("area", "T x=$X,y=$Y,z=$Z; T r=(x-a)*(y-c)-(z-c)*(d-a);"),
    (
        "stencil",
        "T r=$X;for(int i=1;i<n;i++)r+=a*p[i-1]+b*p[i]+c*p[i+1];",
    ),
    ("bilinear", "T u=$X,v=$Y; T r=(a+(b-a)*u)*(c+(d-c)*v);"),
];

fn source(families: &[Family]) -> (String, Vec<(&'static str, usize)>) {
    let mut c = String::from("typedef float F; typedef double D;\n");
    let mut ids = Vec::new();
    for &(name, body) in families {
        for i in 0..96 {
            let ty = if i % 2 == 0 { "F" } else { "D" };
            let arg = |seed: usize| {
                let k = (i * 17 + seed * 7) % 29;
                let v = ["a", "b", "c", "d"][(i + seed) % 4];
                match (i / (1 + seed) + seed) % 6 {
                    0 => format!("p[{k}]"),
                    1 => format!("({v}*p[{k}])"),
                    2 => format!("({v}+p[{k}])"),
                    3 => format!("({v}-p[{k}])"),
                    4 => format!("((T)s+p[{k}])"),
                    _ => format!("(p[{k}]/({v}+c))"),
                }
            };
            let code = body
                .replace("$X", &arg(0))
                .replace("$Y", &arg(1))
                .replace("$Z", &arg(2))
                .replace("$K", &(1 + i % 5).to_string())
                .replace("$N", &(3 + i % 8).to_string());
            let (ret, finish, label) = match (i / 2) % 5 {
                3 => ("int", "return r>a;", 0),
                4 => ("void", "p[0]=r;", 0),
                _ => (ty, "return r;", 1),
            };
            writeln!(&mut c,"{ret} f{}({ty} *p,{ty} a,{ty} b,{ty} c,{ty} d,int s,int n){{typedef {ty} T; {code} {finish}}}",ids.len()).unwrap();
            ids.push((name, label));
        }
    }
    (c, ids)
}

fn compile(c: &str, opt: &str) -> io::Result<Vec<u8>> {
    let clang = std::env::var_os("CLANG").unwrap_or_else(|| "clang".into());
    let mut child = Command::new(clang)
        .args([
            "-target",
            "i386-unknown-none-elf",
            "-ffreestanding",
            "-mfpmath=387",
            "-mno-sse",
            "-mno-sse2",
            "-mno-mmx",
            "-fno-pic",
            "-fno-stack-protector",
            "-ffunction-sections",
            "-x",
            "c",
            "-std=c11",
            "-c",
            "-",
            "-o",
            "-",
        ])
        .arg(format!("-{opt}"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    child.stdin.take().unwrap().write_all(c.as_bytes())?;
    let out = child.wait_with_output()?;
    if !out.status.success() {
        return Err(io::Error::other(format!("clang -{opt} failed")));
    }
    Ok(out.stdout)
}

// Read only our compiler's ELF32 ET_REL output. STT_FUNC sizes exclude
// alignment padding. Skip all sections with relocations, including literal
// pool references, so each byte string can stand on its own.
fn functions(obj: &[u8]) -> Option<BTreeMap<usize, &[u8]>> {
    fn u16at(b: &[u8], p: usize) -> Option<usize> {
        Some(u16::from_le_bytes(b.get(p..p + 2)?.try_into().ok()?) as usize)
    }
    fn u32at(b: &[u8], p: usize) -> Option<usize> {
        Some(u32::from_le_bytes(b.get(p..p + 4)?.try_into().ok()?) as usize)
    }
    if obj.get(..6)? != b"\x7fELF\x01\x01" || u16at(obj, 16)? != 1 || u16at(obj, 18)? != 3 {
        return None;
    }
    let offset = u32at(obj, 32)?;
    let stride = u16at(obj, 46)?;
    let count = u16at(obj, 48)?;
    let section = |i: usize| {
        if i >= count {
            return None;
        }
        let start = offset + i * stride;
        obj.get(start..start + stride)
    };
    let data = |i: usize| {
        let s = section(i)?;
        let p = u32at(s, 16)?;
        obj.get(p..p + u32at(s, 20)?)
    };
    let mut excluded = BTreeSet::new();
    let mut symtab = None;
    for i in 0..count {
        let s = section(i)?;
        match u32at(s, 4)? {
            2 => symtab = Some(i),
            4 | 9 => {
                excluded.insert(u32at(s, 28)?);
            }
            _ => {}
        }
    }
    let table = symtab?;
    let strings = data(u32at(section(table)?, 24)?)?;
    let mut result = BTreeMap::new();
    for sym in data(table)?.as_chunks::<16>().0 {
        if sym[12] & 15 != 2 {
            continue;
        }
        let idx = u16at(sym, 14)?;
        if idx == 0 || excluded.contains(&idx) {
            continue;
        }
        let name = strings.get(u32at(sym, 0)?..)?;
        let name = std::str::from_utf8(&name[..name.iter().position(|&b| b == 0)?]).ok()?;
        let id = name.strip_prefix('f')?.parse().ok()?;
        let p = u32at(sym, 4)?;
        let bytes = data(idx)?.get(p..p + u32at(sym, 8)?)?;
        if bytes.is_empty() || result.insert(id, bytes).is_some() {
            return None;
        }
    }
    Some(result)
}

pub fn generate(dir: &Path) -> io::Result<()> {
    fs::create_dir_all(dir)?;
    let mut seen = BTreeSet::new();
    // Keep an identical encoding in the most isolated split only.
    for (split, families) in [("test", TEST), ("valid", VALID), ("train", TRAIN)] {
        let (c, ids) = source(families);
        let mut rows = String::new();
        for opt in ["O0", "O1", "O2", "O3", "Os"] {
            let obj = compile(&c, opt)?;
            let symbols =
                functions(&obj).ok_or_else(|| io::Error::other("expected an i386 ELF object"))?;
            for (id, bytes) in symbols {
                if !seen.insert(bytes.to_vec()) {
                    continue;
                }
                let (name, label) = ids[id];
                write!(&mut rows, "{name}\t{label}\t").unwrap();
                for b in bytes {
                    write!(&mut rows, "{b:02x}").unwrap();
                }
                writeln!(&mut rows, "\t{opt}").unwrap();
            }
        }
        if rows.is_empty() {
            return Err(io::Error::other("empty compiler split"));
        }
        fs::write(dir.join(format!("{split}.tsv")), rows)?;
    }
    Ok(())
}
