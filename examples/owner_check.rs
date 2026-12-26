//! Check owner tables without an export: owner_check DIR SIGNATURES
use oxidise::{owners, signatures};
fn main() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let dir = args.next().ok_or("usage: owner_check DIR SIGNATURES")?;
    let file = args.next().ok_or("usage: owner_check DIR SIGNATURES")?;
    let mut table = owners::Table::load(dir.as_ref())?;
    let text = std::fs::read_to_string(&file).map_err(|e| format!("{file}: {e}"))?;
    let mut symbols = signatures::Table::from_tsv(&text)?;
    table.register(&mut symbols)?;
    let fields: usize = table.types.values().map(|t| t.fields.len()).sum();
    println!("{} types, {fields} fields", table.types.len());
    Ok(())
}
