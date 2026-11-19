//! Reference definitions of the lane operations.

/// An array of `N` byte lanes.
#[derive(Clone, Copy)]
pub struct Bytes<const N: usize>(pub [u8; N]);

/// Broadcasts `byte` to every lane.
#[inline]
#[must_use]
pub const fn splat<const N: usize>(byte: u8) -> Bytes<N> {
    Bytes([byte; N])
}

macro_rules! byte_operation {
    ($doc:literal, $name:ident, |$left:ident, $right:ident| $operation:expr) => {
        #[doc = $doc]
        #[inline]
        #[must_use]
        pub const fn $name<const N: usize>(left: Bytes<N>, right: Bytes<N>) -> Bytes<N> {
            let mut out = [0; N];
            let mut lane = 0;
            while lane < N {
                let $left = left.0[lane];
                let $right = right.0[lane];
                out[lane] = $operation;
                lane += 1;
            }
            Bytes(out)
        }
    };
}

byte_operation!("Adds corresponding lanes, wrapping at 256.", add, |a, b| a
    .wrapping_add(b));
byte_operation!(
    "Subtracts corresponding lanes, wrapping at 256.",
    sub,
    |a, b| a.wrapping_sub(b)
);
byte_operation!(
    "Subtracts corresponding lanes, saturating at zero.",
    subs,
    |a, b| a.saturating_sub(b)
);
byte_operation!(
    "Computes the bitwise AND of corresponding lanes.",
    and,
    |a, b| a & b
);
byte_operation!(
    "Computes the bitwise OR of corresponding lanes.",
    or,
    |a, b| a | b
);
byte_operation!(
    "Returns 255 for equal lanes and zero for unequal lanes.",
    eq,
    |a, b| if a == b { 255 } else { 0 }
);
byte_operation!(
    "Returns 255 where the left lane is smaller and zero elsewhere.",
    lt,
    |a, b| if a < b { 255 } else { 0 }
);

/// Looks up the low four bits of each index within its 16-lane table block.
///
/// # Panics
///
/// Panics if `N` is not a multiple of 16.
#[inline]
#[must_use]
pub const fn shuffle<const N: usize>(table: Bytes<N>, index: Bytes<N>) -> Bytes<N> {
    assert!(N.is_multiple_of(16));
    let mut out = [0; N];
    let mut lane = 0;
    while lane < N {
        out[lane] = table.0[lane / 16 * 16 + (index.0[lane] & 15) as usize];
        lane += 1;
    }
    Bytes(out)
}

/// Packs the top bit of lane `i` into bit `i`.
///
/// # Panics
///
/// Panics if `N` is greater than 64.
#[inline]
#[must_use]
pub const fn mask<const N: usize>(value: Bytes<N>) -> u64 {
    assert!(N <= 64);
    let mut bits = 0;
    let mut lane = 0;
    while lane < N {
        bits += ((value.0[lane] >> 7) as u64) << lane;
        lane += 1;
    }
    bits
}

macro_rules! word_shift {
    ($doc:literal, $name:ident, $shift:tt) => {
        #[doc = $doc]
        ///
        /// A shift of 32 bits or more returns zero in each lane.
        ///
        /// # Panics
        ///
        /// Panics if `N` is not a multiple of four.
        #[inline]
        #[must_use]
        pub const fn $name<const K: u32, const N: usize>(value: Bytes<N>) -> Bytes<N> {
            assert!(N.is_multiple_of(4));
            let mut out = [0; N];
            if K >= 32 {
                return Bytes(out);
            }
            let mut lane = 0;
            while lane < N {
                let word = u32::from_le_bytes([
                    value.0[lane],
                    value.0[lane + 1],
                    value.0[lane + 2],
                    value.0[lane + 3],
                ]);
                let [a, b, c, d] = (word $shift K).to_le_bytes();
                out[lane] = a;
                out[lane + 1] = b;
                out[lane + 2] = c;
                out[lane + 3] = d;
                lane += 4;
            }
            Bytes(out)
        }
    };
}

word_shift!("Shifts each little-endian 32-bit word left by `K`.", shl32, <<);
word_shift!("Shifts each little-endian 32-bit word right by `K`.", shr32, >>);

/// Loads `N` bytes at `at` if the full range is inside `bytes`.
#[inline]
#[must_use]
pub fn load<const N: usize>(bytes: &[u8], at: usize) -> Option<Bytes<N>> {
    if at > bytes.len() {
        return None;
    }
    if N > bytes.len() - at {
        return None;
    }
    let mut out = [0; N];
    out.copy_from_slice(&bytes[at..at + N]);
    Some(Bytes(out))
}

/// Stores `N` bytes at `at` if the full range is inside `bytes`.
///
/// Returns `Some(())` on success. On failure, the slice is unchanged.
#[inline]
#[must_use]
pub fn store<const N: usize>(bytes: &mut [u8], at: usize, value: Bytes<N>) -> Option<()> {
    if at > bytes.len() {
        return None;
    }
    if N > bytes.len() - at {
        return None;
    }
    bytes[at..at + N].copy_from_slice(&value.0);
    Some(())
}

/// Returns the index of the lowest set bit.
///
/// # Panics
///
/// Panics if `bits` is zero.
#[inline]
#[must_use]
pub const fn lowest(bits: u64) -> u32 {
    assert!(bits != 0);
    63 - (bits & bits.wrapping_neg()).leading_zeros()
}
