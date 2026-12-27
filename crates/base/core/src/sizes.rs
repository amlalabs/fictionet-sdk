//! Sizes of memory computed from counts a caller chooses.

/// Overflow-safe saturating multiplication of two `usize` values, written
/// without `usize::saturating_mul` so Aeneas translates it with zero axioms.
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
