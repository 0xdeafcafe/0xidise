//! Accesses to the guest's own objects become fields of owned types.

/// One field of a storage global, at its address in the image.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Global {
    pub address: u32,
    pub bytes: u32,
    pub owner: String,
    pub field: String,
    pub kind: String,
    /// Size and number of elements for an array.
    pub array: Option<(u32, u32)>,
    pub rust_type: String,
}

/// Columns `address bytes owner field kind stride count rust_type source`.
pub fn globals(text: &str) -> Result<Vec<Global>, String> {
    let mut out: Vec<Global> = Vec::new();
    for (n, line) in text.lines().enumerate().skip(1) {
        let bad = |why: &str| format!("globals.tsv line {}: {why}", n + 1);
        let f: Vec<_> = line.split('\t').collect();
        let [address, bytes, owner, field, kind, stride, count, rust, ..] = f[..] else {
            return Err(bad("too few columns"));
        };
        let number = |s: &str| s.parse::<u32>().map_err(|_| bad("not a number"));
        let array = match (stride, count) {
            ("", "") => None,
            (s, c) => Some((number(s)?, number(c)?)),
        };
        let g = Global {
            address: u32::from_str_radix(address, 16).map_err(|_| bad("not an address"))?,
            bytes: number(bytes)?,
            owner: owner.into(),
            field: field.into(),
            kind: kind.into(),
            array,
            rust_type: rust.into(),
        };
        if array.is_some_and(|(s, c)| s == 0 || u64::from(s) * u64::from(c) != g.bytes.into()) {
            return Err(bad("stride and count do not give its size"));
        }
        let end = |g: &Global| u64::from(g.address) + u64::from(g.bytes);
        if out
            .iter()
            .any(|o| u64::from(o.address) < end(&g) && u64::from(g.address) < end(o))
        {
            return Err(bad("overlaps another row"));
        }
        out.push(g);
    }
    Ok(out)
}

impl super::Binding {
    /// `owners.tsv`, `fields.tsv`, `globals.tsv` and `methods.tsv` in `dir`.
    pub fn load(dir: &std::path::Path) -> Result<Self, String> {
        let read = |name: &str| {
            let path = dir.join(name);
            std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))
        };
        let optional = |name: &str| match dir.join(name).exists() {
            true => read(name),
            false => Ok(String::new()),
        };
        Ok(Self {
            owners: crate::owners::Table::load(dir)?,
            globals: globals(&read("globals.tsv")?)?,
            methods: super::methods::from_tsv(&read("methods.tsv")?)?,
            inputs: inputs("params.tsv", &optional("params.tsv")?)?,
            names: inputs("names.tsv", &optional("names.tsv")?)?,
            variants: {
                let mut out = std::collections::BTreeMap::<String, Vec<String>>::new();
                for (union, variant, _) in rows(&optional("variants.tsv")?) {
                    out.entry(union.into()).or_default().push(variant.into());
                }
                out
            },
        })
    }
}

/// Columns `entry input`, then a type or name.
fn inputs(
    file: &str,
    text: &str,
) -> Result<std::collections::BTreeMap<(u32, String), String>, String> {
    let mut out = std::collections::BTreeMap::new();
    for (entry, input, value) in rows(text) {
        let entry = u32::from_str_radix(entry, 16)
            .map_err(|_| format!("{file}: {entry} is not an entry"))?;
        out.insert((entry, input.to_owned()), value.to_owned());
    }
    Ok(out)
}

/// The first three columns below the header.
fn rows(text: &str) -> impl Iterator<Item = (&str, &str, &str)> {
    text.lines().skip(1).map(|line| {
        let mut f = line.split('\t');
        let mut next = || f.next().unwrap_or_default();
        (next(), next(), next())
    })
}
