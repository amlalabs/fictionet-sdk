//! Sizes of memory computed from counts a caller chooses.

/// `a * b`, or `usize::MAX` past it.
// Written without `usize::saturating_mul`, which Aeneas leaves as an axiom.
#[doc(hidden)]
#[must_use]
pub const fn sat_mul_usize(a: usize, b: usize) -> usize {
    if (a == 0) | (b == 0) {
        0
    } else if a > usize::MAX / b {
        usize::MAX
    } else {
        a * b
    }
}
