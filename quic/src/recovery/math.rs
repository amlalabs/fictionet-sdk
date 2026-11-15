//! Whole-number arithmetic that cannot overflow or divide by zero.

use fictionet_core::Time;

/// One second, in nanoseconds.
pub(crate) const SECOND: u64 = 1_000_000_000;

/// `wide` as a `u64`, or the greatest `u64` when it does not fit.
pub(crate) fn narrow(wide: u128) -> u64 {
    u64::try_from(wide).unwrap_or(u64::MAX)
}

/// `a * b / c`, rounded down, without overflow in the product. The
/// greatest `u64` when the result does not fit or `c` is zero.
pub(crate) fn mul_div(a: u64, b: u64, c: u64) -> u64 {
    (u128::from(a) * u128::from(b))
        .checked_div(u128::from(c))
        .map_or(u64::MAX, narrow)
}

/// The time `nanos` after `time`, or the last moment there is.
pub(crate) fn after(time: Time, nanos: u64) -> Time {
    Time(time.0.saturating_add(nanos))
}

/// The nanoseconds from `earlier` to `later`, or zero when `later` is not
/// later.
pub(crate) fn since(later: Time, earlier: Time) -> u64 {
    later.0.saturating_sub(earlier.0)
}

/// The cube root of `cube`, rounded down.
pub(crate) fn cbrt(cube: u128) -> u64 {
    // The root of a 128-bit number has at most 43 bits. Set each bit,
    // highest first, and keep it when the cube still fits under `cube`.
    let mut root: u64 = 0;
    let mut bit: u64 = 1 << 42;
    while bit != 0 {
        let with = u128::from(root | bit);
        let fits = with
            .checked_mul(with)
            .and_then(|square| square.checked_mul(with))
            .is_some_and(|cubed| cubed <= cube);
        if fits {
            root |= bit;
        }
        bit >>= 1;
    }
    root
}

#[cfg(kani)]
mod proofs {
    use super::*;

    /// `mul_div` is the quotient rounded down whenever it gives less than
    /// the greatest `u64`, and the greatest `u64` when the divisor is
    /// zero.
    #[kani::proof]
    fn mul_div_rounds_down() {
        let (a, b, c): (u64, u64, u64) = (kani::any(), kani::any(), kani::any());
        let quotient = mul_div(a, b, c);
        let product = u128::from(a) * u128::from(b);
        if c == 0 {
            assert!(quotient == u64::MAX);
        } else if quotient != u64::MAX {
            let low = u128::from(quotient) * u128::from(c);
            assert!(low <= product && product - low < u128::from(c));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// True when `root` is the cube root of `cube`, rounded down.
    fn is_root(root: u64, cube: u128) -> bool {
        let root = u128::from(root);
        let next = root + 1;
        let above = next
            .checked_mul(next)
            .and_then(|square| square.checked_mul(next))
            .is_none_or(|above| above > cube);
        root * root * root <= cube && above
    }

    #[test]
    fn cbrt_rounds_down() {
        for cube in 0..10_000u128 {
            assert!(is_root(cbrt(cube), cube), "{cube}");
        }
        // Around every cube of a spread of roots, up to the largest root
        // a u128 has.
        let mut root: u128 = 1;
        while root < 6_981_463_658_331 {
            let cube = root * root * root;
            for near in [cube - 1, cube, cube + 1] {
                assert!(is_root(cbrt(near), near), "{near}");
            }
            root = root * 3 / 2 + 1;
        }
        for cube in [u128::MAX, u128::MAX - 1, u128::from(u64::MAX), 1 << 127] {
            assert!(is_root(cbrt(cube), cube), "{cube}");
        }
        // A spread of values of every size.
        let mut state: u128 = 0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c835;
        for round in 0..100_000u32 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let cube = state >> (round % 128);
            assert!(is_root(cbrt(cube), cube), "{cube}");
        }
    }

    #[test]
    fn mul_div_stops_at_the_greatest() {
        assert_eq!(mul_div(u64::MAX, u64::MAX, 1), u64::MAX);
        assert_eq!(mul_div(u64::MAX, 2, 0), u64::MAX);
        assert_eq!(mul_div(u64::MAX, 3, 3), u64::MAX);
        assert_eq!(mul_div(u64::MAX, 3, 6), u64::MAX / 2);
    }
}
