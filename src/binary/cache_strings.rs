//! Restore the shared strings used by lifted IR and its reports.
use serde::{Deserialize, Deserializer};
use std::collections::{BTreeMap, HashSet};
use std::sync::{LazyLock, Mutex};

pub(super) fn intern(value: String) -> &'static str {
    static STRINGS: LazyLock<Mutex<HashSet<&'static str>>> = LazyLock::new(Mutex::default);
    let mut strings = STRINGS.lock().unwrap();
    if let Some(&known) = strings.get(value.as_str()) {
        return known;
    }
    let value: &'static str = Box::leak(value.into_boxed_str());
    strings.insert(value);
    value
}

pub(super) fn map<'de, D, K>(de: D) -> Result<BTreeMap<K, &'static str>, D::Error>
where
    D: Deserializer<'de>,
    K: Ord + Deserialize<'de>,
{
    let values = BTreeMap::<K, String>::deserialize(de)?;
    Ok(values
        .into_iter()
        .map(|(key, value)| (key, intern(value)))
        .collect())
}

pub(super) fn lists<'de, D, K>(de: D) -> Result<BTreeMap<K, Vec<&'static str>>, D::Error>
where
    D: Deserializer<'de>,
    K: Ord + Deserialize<'de>,
{
    let values = BTreeMap::<K, Vec<String>>::deserialize(de)?;
    Ok(values
        .into_iter()
        .map(|(key, values)| (key, values.into_iter().map(intern).collect()))
        .collect())
}
