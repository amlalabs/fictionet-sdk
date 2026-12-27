//! Compile-time selection for the sixteen-lane instruction bodies.

use crate::plain::Bytes;

// One feature name guards the call and annotates the called function. In an
// instruction body, rustc checks the features of every value-only intrinsic.
#[cfg(any(
    test,
    all(
        not(fictionet_model),
        target_endian = "little",
        any(target_arch = "x86_64", target_arch = "aarch64")
    )
))]
macro_rules! target_instructions {
    (
        $architecture:literal;
        $(
            fn $name:ident $(<const $count:ident : $count_ty:ty>)?($($arg:ident: $arg_ty:ty),+) -> $result:ty
            => [ $feature:literal, $test:ident ] $body:block
        )+
    ) => {
        $(
            #[cfg(all(
                not(fictionet_model),
                target_arch = $architecture,
                target_endian = "little",
                target_feature = $feature
            ))]
            #[inline]
            pub(super) fn $name $(<const $count : $count_ty>)?($($arg: $arg_ty),+) -> $result {
                #[target_feature(enable = $feature)]
                #[inline]
                fn instruction $(<const $count : $count_ty>)?($($arg: $arg_ty),+) -> $result $body

                #[allow(unsafe_code, reason = "the build enables the named instruction feature")]
                // SAFETY: the enclosing cfg requires the same feature named in
                // the target_feature attribute. Arguments and results are values.
                unsafe { instruction $(::<$count>)?($($arg),+) }
            }

            #[cfg(all(
                not(fictionet_model),
                target_arch = $architecture,
                target_endian = "little",
                not(target_feature = $feature)
            ))]
            #[inline]
            pub(super) const fn $name $(<const $count : $count_ty>)?($($arg: $arg_ty),+) -> $result {
                crate::plain::$name $(::<$count, 16>)?($($arg),+)
            }
        )+

        #[cfg(all(
            not(fictionet_model),
            target_arch = $architecture,
            target_endian = "little"
        ))]
        pub(super) const FAST: bool = cfg!(all($(target_feature = $feature),+));

        #[cfg(test)]
        pub(super) const INSTRUCTIONS: &[(&str, &str, &str, &str)] = &[
            $((stringify!($name), $architecture, $feature, stringify!($test))),+
        ];
    };
}

#[cfg(any(test, all(not(fictionet_model), target_arch = "x86_64")))]
mod x86;

#[cfg(any(
    test,
    all(
        not(fictionet_model),
        target_arch = "aarch64",
        target_endian = "little"
    )
))]
mod arm;

#[cfg(all(not(fictionet_model), target_arch = "x86_64"))]
use x86 as selected;

#[cfg(all(
    not(fictionet_model),
    target_arch = "aarch64",
    target_endian = "little"
))]
use arm as selected;

#[cfg(any(
    fictionet_model,
    not(any(
        target_arch = "x86_64",
        all(target_arch = "aarch64", target_endian = "little")
    ))
))]
mod selected {
    pub(super) use crate::plain::{mask, shuffle};
    pub(super) const FAST: bool = cfg!(fictionet_model);
}

/// Whether the kernels use sixteen-lane blocks on this build.
///
/// Aeneas uses the block path with the plain operations, so it translates the
/// same kernel code as an instruction-enabled build.
pub const FAST: bool = selected::FAST;

/// Look up a byte from `table` using the low four bits of each corresponding
/// lane in `index`.
#[must_use]
#[inline]
#[allow(
    clippy::missing_const_for_fn,
    reason = "the instruction-backed body is not const"
)]
pub fn shuffle(table: Bytes<16>, index: Bytes<16>) -> Bytes<16> {
    selected::shuffle(table, index)
}

/// Collect the top bit of lane `i` into bit `i` of the result.
#[must_use]
#[inline]
#[allow(
    clippy::missing_const_for_fn,
    reason = "the instruction-backed body is not const"
)]
pub fn mask(value: Bytes<16>) -> u64 {
    selected::mask(value)
}

/// Adds corresponding lanes in a sixteen-byte block, wrapping at 256.
#[must_use]
#[inline]
#[allow(
    clippy::missing_const_for_fn,
    reason = "the instruction-backed body is not const"
)]
pub fn add_16(left: Bytes<16>, right: Bytes<16>) -> Bytes<16> {
    #[cfg(all(
        not(fictionet_model),
        any(
            target_arch = "x86_64",
            all(target_arch = "aarch64", target_endian = "little")
        )
    ))]
    {
        selected::add(left, right)
    }
    #[cfg(not(all(
        not(fictionet_model),
        any(
            target_arch = "x86_64",
            all(target_arch = "aarch64", target_endian = "little")
        )
    )))]
    {
        crate::plain::add(left, right)
    }
}

/// Subtracts corresponding lanes in a sixteen-byte block, wrapping at 256.
#[must_use]
#[inline]
#[allow(
    clippy::missing_const_for_fn,
    reason = "the instruction-backed body is not const"
)]
pub fn sub_16(left: Bytes<16>, right: Bytes<16>) -> Bytes<16> {
    #[cfg(all(
        not(fictionet_model),
        any(
            target_arch = "x86_64",
            all(target_arch = "aarch64", target_endian = "little")
        )
    ))]
    {
        selected::sub(left, right)
    }
    #[cfg(not(all(
        not(fictionet_model),
        any(
            target_arch = "x86_64",
            all(target_arch = "aarch64", target_endian = "little")
        )
    )))]
    {
        crate::plain::sub(left, right)
    }
}

/// Subtracts corresponding lanes in a sixteen-byte block, saturating at zero.
#[must_use]
#[inline]
#[allow(
    clippy::missing_const_for_fn,
    reason = "the instruction-backed body is not const"
)]
pub fn subs_16(left: Bytes<16>, right: Bytes<16>) -> Bytes<16> {
    #[cfg(all(
        not(fictionet_model),
        any(
            target_arch = "x86_64",
            all(target_arch = "aarch64", target_endian = "little")
        )
    ))]
    {
        selected::subs(left, right)
    }
    #[cfg(not(all(
        not(fictionet_model),
        any(
            target_arch = "x86_64",
            all(target_arch = "aarch64", target_endian = "little")
        )
    )))]
    {
        crate::plain::subs(left, right)
    }
}

/// Computes the bitwise AND of corresponding lanes in a sixteen-byte block.
#[must_use]
#[inline]
#[allow(
    clippy::missing_const_for_fn,
    reason = "the instruction-backed body is not const"
)]
pub fn and_16(left: Bytes<16>, right: Bytes<16>) -> Bytes<16> {
    #[cfg(all(
        not(fictionet_model),
        any(
            target_arch = "x86_64",
            all(target_arch = "aarch64", target_endian = "little")
        )
    ))]
    {
        selected::and(left, right)
    }
    #[cfg(not(all(
        not(fictionet_model),
        any(
            target_arch = "x86_64",
            all(target_arch = "aarch64", target_endian = "little")
        )
    )))]
    {
        crate::plain::and(left, right)
    }
}

/// Returns 255 for equal lanes and zero for unequal lanes in a sixteen-byte block.
#[must_use]
#[inline]
#[allow(
    clippy::missing_const_for_fn,
    reason = "the instruction-backed body is not const"
)]
pub fn eq_16(left: Bytes<16>, right: Bytes<16>) -> Bytes<16> {
    #[cfg(all(
        not(fictionet_model),
        any(
            target_arch = "x86_64",
            all(target_arch = "aarch64", target_endian = "little")
        )
    ))]
    {
        selected::eq(left, right)
    }
    #[cfg(not(all(
        not(fictionet_model),
        any(
            target_arch = "x86_64",
            all(target_arch = "aarch64", target_endian = "little")
        )
    )))]
    {
        crate::plain::eq(left, right)
    }
}

/// Returns 255 where the left lane is smaller and zero elsewhere in a sixteen-byte block.
#[must_use]
#[inline]
#[allow(
    clippy::missing_const_for_fn,
    reason = "the instruction-backed body is not const"
)]
pub fn lt_16(left: Bytes<16>, right: Bytes<16>) -> Bytes<16> {
    #[cfg(all(
        not(fictionet_model),
        any(
            target_arch = "x86_64",
            all(target_arch = "aarch64", target_endian = "little")
        )
    ))]
    {
        selected::lt(left, right)
    }
    #[cfg(not(all(
        not(fictionet_model),
        any(
            target_arch = "x86_64",
            all(target_arch = "aarch64", target_endian = "little")
        )
    )))]
    {
        crate::plain::lt(left, right)
    }
}

/// Computes the bitwise OR of corresponding lanes in a sixteen-byte block.
#[must_use]
#[inline]
#[allow(
    clippy::missing_const_for_fn,
    reason = "the instruction-backed body is not const"
)]
pub fn or_16(left: Bytes<16>, right: Bytes<16>) -> Bytes<16> {
    #[cfg(all(
        not(fictionet_model),
        any(
            target_arch = "x86_64",
            all(target_arch = "aarch64", target_endian = "little")
        )
    ))]
    {
        selected::or(left, right)
    }
    #[cfg(not(all(
        not(fictionet_model),
        any(
            target_arch = "x86_64",
            all(target_arch = "aarch64", target_endian = "little")
        )
    )))]
    {
        crate::plain::or(left, right)
    }
}

/// Shift each little-endian 32-bit word left by `K` in a sixteen-byte block.
///
/// A shift of 32 bits or more clears every word.
#[must_use]
#[inline]
#[allow(
    clippy::missing_const_for_fn,
    reason = "the instruction-backed body is not const"
)]
pub fn shl32_16<const K: u32>(value: Bytes<16>) -> Bytes<16> {
    #[cfg(all(
        not(fictionet_model),
        any(
            target_arch = "x86_64",
            all(target_arch = "aarch64", target_endian = "little")
        )
    ))]
    {
        selected::shl32::<K>(value)
    }
    #[cfg(not(all(
        not(fictionet_model),
        any(
            target_arch = "x86_64",
            all(target_arch = "aarch64", target_endian = "little")
        )
    )))]
    {
        crate::plain::shl32::<K, 16>(value)
    }
}

/// Shift each little-endian 32-bit word right by `K` in a sixteen-byte block.
///
/// A shift of 32 bits or more clears every word.
#[must_use]
#[inline]
#[allow(
    clippy::missing_const_for_fn,
    reason = "the instruction-backed body is not const"
)]
pub fn shr32_16<const K: u32>(value: Bytes<16>) -> Bytes<16> {
    #[cfg(all(
        not(fictionet_model),
        any(
            target_arch = "x86_64",
            all(target_arch = "aarch64", target_endian = "little")
        )
    ))]
    {
        selected::shr32::<K>(value)
    }
    #[cfg(not(all(
        not(fictionet_model),
        any(
            target_arch = "x86_64",
            all(target_arch = "aarch64", target_endian = "little")
        )
    )))]
    {
        crate::plain::shr32::<K, 16>(value)
    }
}

#[cfg(all(
    not(fictionet_model),
    any(
        all(target_arch = "x86_64", target_feature = "sse2"),
        all(
            target_arch = "aarch64",
            target_endian = "little",
            target_feature = "neon"
        )
    )
))]
#[cfg_attr(not(feature = "small"), inline(always))]
#[allow(
    clippy::inline_always,
    reason = "keeps byte lanes in a single vector register across the instruction boundary"
)]
const fn halves(value: Bytes<16>) -> (u64, u64) {
    let bytes = value.0;
    (
        u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ]),
        u64::from_le_bytes([
            bytes[8], bytes[9], bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15],
        ]),
    )
}

#[cfg(all(
    not(fictionet_model),
    any(
        all(target_arch = "x86_64", target_feature = "sse2"),
        all(
            target_arch = "aarch64",
            target_endian = "little",
            target_feature = "neon"
        )
    )
))]
#[inline]
const fn joined(low: u64, high: u64) -> Bytes<16> {
    let mut bytes = [0; 16];
    let (lower, upper) = bytes.split_at_mut(8);
    lower.copy_from_slice(&low.to_le_bytes());
    upper.copy_from_slice(&high.to_le_bytes());
    Bytes(bytes)
}

#[cfg(test)]
mod tests {
    extern crate std;

    use self::std::vec::Vec;
    use super::{arm, x86};

    #[test]
    fn trusted_instructions_match_declarations() {
        let trusted = include_str!("../TRUSTED.md");
        let tests = include_str!("../tests/instructions.rs");
        let mut documented: Vec<_> = trusted
            .split_once("## Path choices")
            .expect("path choices follow the instruction table")
            .0
            .lines()
            .filter(|line| line.starts_with("| `"))
            .map(|line| {
                let mut cells = line.split('|').skip(1).map(str::trim);
                let mut cell = || {
                    cells
                        .next()
                        .expect("instruction table cell")
                        .trim_matches('`')
                };
                (cell(), cell(), cell(), cell())
            })
            .collect();
        let mut declared: Vec<_> = x86::INSTRUCTIONS
            .iter()
            .chain(arm::INSTRUCTIONS)
            .copied()
            .collect();
        documented.sort_unstable();
        declared.sort_unstable();
        assert_eq!(documented, declared);
        for (operation, target, _, test) in declared {
            let definition = std::format!("#[test]\nfn {test}(");
            assert!(
                tests.contains(&definition),
                "missing {test} for {target} {operation}"
            );
        }
    }
}
