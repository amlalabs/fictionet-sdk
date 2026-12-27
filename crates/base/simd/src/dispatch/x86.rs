//! x86-64 byte instructions.

#[cfg(all(not(fictionet_model), target_arch = "x86_64"))]
use crate::plain::Bytes;

#[cfg(all(not(fictionet_model), target_arch = "x86_64", target_feature = "sse2"))]
use core::arch::x86_64::{
    __m128i, _mm_add_epi8, _mm_and_si128, _mm_cmpeq_epi8, _mm_cmpgt_epi8, _mm_cvtsi64_si128,
    _mm_cvtsi128_si64, _mm_movemask_epi8, _mm_or_si128, _mm_set_epi64x, _mm_set1_epi8,
    _mm_sll_epi32, _mm_srl_epi32, _mm_sub_epi8, _mm_subs_epu8, _mm_unpackhi_epi64, _mm_xor_si128,
};

#[cfg(all(not(fictionet_model), target_arch = "x86_64", target_feature = "ssse3"))]
use core::arch::x86_64::_mm_shuffle_epi8;

#[cfg(all(not(fictionet_model), target_arch = "x86_64", target_feature = "sse2"))]
#[target_feature(enable = "sse2")]
#[inline]
fn to_register(value: Bytes<16>) -> __m128i {
    let (low, high) = super::halves(value);
    _mm_set_epi64x(high.cast_signed(), low.cast_signed())
}

#[cfg(all(not(fictionet_model), target_arch = "x86_64", target_feature = "sse2"))]
#[target_feature(enable = "sse2")]
#[inline]
fn from_register(value: __m128i) -> Bytes<16> {
    super::joined(
        _mm_cvtsi128_si64(value).cast_unsigned(),
        _mm_cvtsi128_si64(_mm_unpackhi_epi64(value, value)).cast_unsigned(),
    )
}

target_instructions! {
    "x86_64";

    fn shuffle(table: Bytes<16>, index: Bytes<16>) -> Bytes<16>
    => ["ssse3", shuffle_matches_plain] {
        let low_nibbles = _mm_and_si128(to_register(index), _mm_set1_epi8(15));
        let result = _mm_shuffle_epi8(to_register(table), low_nibbles);
        from_register(result)
    }

    fn mask(value: Bytes<16>) -> u64
    => ["sse2", mask_matches_plain] {
        u64::from(_mm_movemask_epi8(to_register(value)).cast_unsigned())
    }

    fn add(left: Bytes<16>, right: Bytes<16>) -> Bytes<16>
    => ["sse2", add_matches_plain] {
        from_register(_mm_add_epi8(to_register(left), to_register(right)))
    }

    fn sub(left: Bytes<16>, right: Bytes<16>) -> Bytes<16>
    => ["sse2", sub_matches_plain] {
        from_register(_mm_sub_epi8(to_register(left), to_register(right)))
    }

    fn subs(left: Bytes<16>, right: Bytes<16>) -> Bytes<16>
    => ["sse2", subs_matches_plain] {
        from_register(_mm_subs_epu8(to_register(left), to_register(right)))
    }

    fn and(left: Bytes<16>, right: Bytes<16>) -> Bytes<16>
    => ["sse2", and_matches_plain] {
        from_register(_mm_and_si128(to_register(left), to_register(right)))
    }

    fn eq(left: Bytes<16>, right: Bytes<16>) -> Bytes<16>
    => ["sse2", eq_matches_plain] {
        from_register(_mm_cmpeq_epi8(to_register(left), to_register(right)))
    }

    fn lt(left: Bytes<16>, right: Bytes<16>) -> Bytes<16>
    => ["sse2", lt_matches_plain] {
        // Flipping each sign bit maps unsigned order to signed order.
        // PCMPGTB compares the swapped operands to implement less-than.
        let sign = _mm_set1_epi8(i8::MIN);
        let left = _mm_xor_si128(to_register(left), sign);
        let right = _mm_xor_si128(to_register(right), sign);
        from_register(_mm_cmpgt_epi8(right, left))
    }

    fn or(left: Bytes<16>, right: Bytes<16>) -> Bytes<16>
    => ["sse2", or_matches_plain] {
        from_register(_mm_or_si128(to_register(left), to_register(right)))
    }

    fn shl32<const K: u32>(value: Bytes<16>) -> Bytes<16>
    => ["sse2", shl32_matches_plain] {
        let count = _mm_cvtsi64_si128(i64::from(K));
        from_register(_mm_sll_epi32(to_register(value), count))
    }

    fn shr32<const K: u32>(value: Bytes<16>) -> Bytes<16>
    => ["sse2", shr32_matches_plain] {
        let count = _mm_cvtsi64_si128(i64::from(K));
        from_register(_mm_srl_epi32(to_register(value), count))
    }
}
