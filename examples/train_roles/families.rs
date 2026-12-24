use crate::features::Feature::{self, *};
pub fn families() -> &'static [&'static [&'static [Feature]]] {
    &[
        &[
            &[],
            &[Compared],
            &[Increment],
            &[Decrement],
            &[StoredBack],
            &[Scaled],
            &[Aligned],
            &[SparseMask],
            &[MaskTest],
            &[MaskAddress],
            &[Passed, Forwarded],
            &[Indexed],
            &[Compared, ZeroTest],
        ],
        &[
            &[Deref],
            &[Displaced],
            &[Deref, Displaced],
            &[Aligned, MaskAddress],
            &[Displaced, Increment],
            &[Displaced, Decrement],
        ],
        &[&[Scaled, Indexed]],
        &[
            &[BitTest],
            &[SparseMask, MaskTest],
            &[SparseMask, BitChange, StoredBack],
            &[BitChange],
            &[BitTest, BitChange],
            &[BitChange, StoredBack],
        ],
        &[&[Compared, Alternatives]],
        &[
            &[Increment, StoredBack],
            &[Decrement, StoredBack],
            &[Increment, Decrement, StoredBack],
        ],
        &[&[ShiftAmount]],
        &[&[UpperBound]],
        &[&[IndirectCall]],
    ]
}
