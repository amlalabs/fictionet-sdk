//! `AArch64` byte instructions.

#[cfg(all(
    not(fictionet_model),
    target_arch = "aarch64",
    target_endian = "little"
))]
use crate::Bytes;

#[cfg(all(
    not(fictionet_model),
    target_arch = "aarch64",
    target_endian = "little",
    target_feature = "neon"
))]
use core::arch::aarch64::{
    uint8x16_t, vaddv_u8, vandq_u8, vcombine_s8, vcombine_u8, vcreate_s8, vcreate_u8, vdupq_n_u8,
    vget_high_u8, vget_low_u8, vgetq_lane_u64, vqtbl1q_u8, vreinterpretq_u64_u8, vshlq_u8,
    vshrq_n_u8,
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
}
