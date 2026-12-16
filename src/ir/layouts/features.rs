//! Evidence for a proposed record owner. Addresses, names and the original
//! binary never enter the classifier. Offsets and widths are checked upstream.
pub type Model = crate::mlp::Mlp<16, 2, 16>;

#[derive(Clone, Copy, Debug, Default)]
pub struct Facts {
    pub rows: usize,
    pub callbacks: usize,
    pub repeated_columns: usize,
    pub fields: usize,
    pub writes: usize,
    pub returned: bool,
    pub shared: bool,
    pub reflection: bool,
    pub matches: usize,
}

impl Facts {
    pub fn input(&self) -> [f32; 16] {
        let count = |n: usize, cap| n.min(cap) as f32 / cap as f32;
        let coverage = |n: usize, total: usize| n as f32 / total.max(1) as f32;
        [
            count(self.rows, 3),
            count(self.callbacks, 2),
            f32::from(self.callbacks != 0),
            count(self.repeated_columns, 2),
            f32::from(self.repeated_columns != 0),
            count(self.fields, 3),
            count(self.writes, 2),
            f32::from(self.returned),
            f32::from(self.shared),
            f32::from(self.reflection),
            count(self.matches, 3),
            // Preserve a one-field disagreement even in a very large table.
            f32::from(self.matches == self.rows),
            f32::from(self.matches == self.fields),
            coverage(self.matches, self.rows),
            coverage(self.matches, self.fields),
            coverage(self.writes, self.fields),
        ]
    }
}
