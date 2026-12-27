//! `AArch64` byte instructions.

#[cfg(all(
    not(fictionet_model),
    target_arch = "aarch64",
    target_endian = "little"
))]
use crate::plain::Bytes;

#[cfg(all(
    not(fictionet_model),
    target_arch = "aarch64",
    target_endian = "little",
    target_feature = "neon"
))]
use core::arch::aarch64::{
    uint8x16_t, vaddq_u8, vaddv_u8, vandq_u8, vceqq_u8, vcgtq_u8, vcombine_s8, vcombine_u8,
    vcreate_s8, vcreate_u8, vdupq_n_s32, vdupq_n_u8, vget_high_u8, vget_low_u8, vgetq_lane_u64,
    vorrq_u8, vqsubq_u8, vqtbl1q_u8, vreinterpretq_u8_u32, vreinterpretq_u32_u8,
    vreinterpretq_u64_u8, vshlq_u8, vshlq_u32, vshrq_n_u8, vsubq_u8,
};

#[cfg(all(
    not(fictionet_model),
    target_arch = "aarch64",
    target_endian = "little",
    target_feature = "neon"
))]
#[target_feature(enable = "neon")]
#[inline]
fn to_register(value: Bytes<16>) -> uint8x16_t {
    let (low, high) = super::halves(value);
    vcombine_u8(vcreate_u8(low), vcreate_u8(high))
}

#[cfg(all(
    not(fictionet_model),
    target_arch = "aarch64",
    target_endian = "little",
    target_feature = "neon"
))]
#[target_feature(enable = "neon")]
#[inline]
fn from_register(value: uint8x16_t) -> Bytes<16> {
    let words = vreinterpretq_u64_u8(value);
    super::joined(vgetq_lane_u64::<0>(words), vgetq_lane_u64::<1>(words))
}

/// Shifts each little-endian word by `amount` bits: left when positive and
/// right when negative. The caller keeps `amount` within -31 to 31.
#[cfg(all(
    not(fictionet_model),
    target_arch = "aarch64",
    target_endian = "little",
    target_feature = "neon"
))]
#[target_feature(enable = "neon")]
#[inline]
fn word_shift(value: Bytes<16>, amount: i32) -> Bytes<16> {
    let words = vreinterpretq_u32_u8(to_register(value));
    from_register(vreinterpretq_u8_u32(vshlq_u32(words, vdupq_n_s32(amount))))
}

target_instructions! {
    "aarch64";

    fn shuffle(table: Bytes<16>, index: Bytes<16>) -> Bytes<16>
    => ["neon", shuffle_matches_plain] {
        let low_nibbles = vandq_u8(to_register(index), vdupq_n_u8(15));
        let result = vreinterpretq_u64_u8(vqtbl1q_u8(to_register(table), low_nibbles));
        super::joined(vgetq_lane_u64::<0>(result), vgetq_lane_u64::<1>(result))
    }

    fn mask(value: Bytes<16>) -> u64
    => ["neon", mask_matches_plain] {
        const SHIFTS: u64 = 0x0706_0504_0302_0100;
        let shift = vcombine_s8(vcreate_s8(SHIFTS), vcreate_s8(SHIFTS));
        let weighted = vshlq_u8(vshrq_n_u8::<7>(to_register(value)), shift);
        let low = u64::from(vaddv_u8(vget_low_u8(weighted)));
        let high = u64::from(vaddv_u8(vget_high_u8(weighted)));
        low | (high << 8)
    }

    fn add(left: Bytes<16>, right: Bytes<16>) -> Bytes<16>
    => ["neon", add_matches_plain] {
        from_register(vaddq_u8(to_register(left), to_register(right)))
    }

    fn sub(left: Bytes<16>, right: Bytes<16>) -> Bytes<16>
    => ["neon", sub_matches_plain] {
        from_register(vsubq_u8(to_register(left), to_register(right)))
    }

    fn subs(left: Bytes<16>, right: Bytes<16>) -> Bytes<16>
    => ["neon", subs_matches_plain] {
        from_register(vqsubq_u8(to_register(left), to_register(right)))
    }

    fn and(left: Bytes<16>, right: Bytes<16>) -> Bytes<16>
    => ["neon", and_matches_plain] {
        from_register(vandq_u8(to_register(left), to_register(right)))
    }

    fn eq(left: Bytes<16>, right: Bytes<16>) -> Bytes<16>
    => ["neon", eq_matches_plain] {
        from_register(vceqq_u8(to_register(left), to_register(right)))
    }

    fn lt(left: Bytes<16>, right: Bytes<16>) -> Bytes<16>
    => ["neon", lt_matches_plain] {
        // CMHI compares unsigned lanes; swapped operands implement less-than.
        from_register(vcgtq_u8(to_register(right), to_register(left)))
    }

    fn or(left: Bytes<16>, right: Bytes<16>) -> Bytes<16>
    => ["neon", or_matches_plain] {
        from_register(vorrq_u8(to_register(left), to_register(right)))
    }

    fn shl32<const K: u32>(value: Bytes<16>) -> Bytes<16>
    => ["neon", shl32_matches_plain] {
        // USHL reads a signed shift count, so counts of 32 or more are handled here.
        if K >= 32 {
            return Bytes([0; 16]);
        }
        word_shift(value, K.cast_signed())
    }

    fn shr32<const K: u32>(value: Bytes<16>) -> Bytes<16>
    => ["neon", shr32_matches_plain] {
        // A negative USHL count shifts right. Counts of 32 or more are handled here.
        if K >= 32 {
            return Bytes([0; 16]);
        }
        word_shift(value, -K.cast_signed())
    }
}
