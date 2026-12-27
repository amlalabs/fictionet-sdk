//! The selected instruction bodies agree with their scalar definitions.

use fictionet_simd::{
    add_16, and_16, eq_16, lt_16, mask, or_16,
    plain::{self, Bytes},
    shl32_16, shr32_16, shuffle, sub_16, subs_16,
};
use std::hint::black_box;

const RANDOM_VECTORS: usize = 1_000_000;

struct SplitMix64(u64);

impl SplitMix64 {
    const fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mixed = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        mixed ^ (mixed >> 31)
    }

    const fn vector(&mut self) -> Bytes<16> {
        let mut bytes = [0; 16];
        let (lower, upper) = bytes.split_at_mut(8);
        lower.copy_from_slice(&self.next().to_le_bytes());
        upper.copy_from_slice(&self.next().to_le_bytes());
        Bytes(bytes)
    }
}

fn check_shuffle(table: Bytes<16>, index: Bytes<16>) {
    let actual = shuffle(black_box(table), black_box(index));
    assert_eq!(actual.0, plain::shuffle(table, index).0);
}

#[test]
fn shuffle_matches_plain() {
    let identity = Bytes([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]);
    let complement = Bytes(identity.0.map(|byte| !byte));
    let mut random = SplitMix64(1);

    for lane in 0..16 {
        for byte in u8::MIN..=u8::MAX {
            let mut index = random.vector();
            index.0[lane] = byte;
            check_shuffle(identity, index);
            check_shuffle(complement, index);
            check_shuffle(random.vector(), index);
        }
    }
    for _ in 0..RANDOM_VECTORS {
        check_shuffle(random.vector(), random.vector());
    }
}

fn check_mask(values: Bytes<16>) {
    assert_eq!(mask(black_box(values)), plain::mask(values));
}

#[test]
fn mask_matches_plain() {
    let mut random = SplitMix64(2);
    for lane in 0..16 {
        for byte in u8::MIN..=u8::MAX {
            let mut values = random.vector();
            values.0[lane] = byte;
            check_mask(values);
        }
    }
    for mask_bits in u16::MIN..=u16::MAX {
        let mut values = random.vector();
        for (lane, byte) in values.0.iter_mut().enumerate() {
            let top_bit = if mask_bits & (1 << lane) == 0 {
                0
            } else {
                0x80
            };
            *byte = (*byte & 0x7f) | top_bit;
        }
        check_mask(values);
        assert_eq!(mask(black_box(values)), u64::from(mask_bits));
    }
    for _ in 0..RANDOM_VECTORS {
        check_mask(random.vector());
    }
}

fn check_add(left: Bytes<16>, right: Bytes<16>) {
    assert_eq!(
        add_16(black_box(left), black_box(right)).0,
        plain::add(left, right).0
    );
}

#[test]
fn add_matches_plain() {
    let mut random = SplitMix64(6);
    for lane in 0..16 {
        for first in u8::MIN..=u8::MAX {
            for second in u8::MIN..=u8::MAX {
                let mut left = random.vector();
                let mut right = random.vector();
                left.0[lane] = first;
                right.0[lane] = second;
                check_add(left, right);
            }
        }
    }
    for _ in 0..RANDOM_VECTORS {
        check_add(random.vector(), random.vector());
    }
}

fn check_sub(left: Bytes<16>, right: Bytes<16>) {
    assert_eq!(
        sub_16(black_box(left), black_box(right)).0,
        plain::sub(left, right).0
    );
}

#[test]
fn sub_matches_plain() {
    let mut random = SplitMix64(7);
    for lane in 0..16 {
        for first in u8::MIN..=u8::MAX {
            for second in u8::MIN..=u8::MAX {
                let mut left = random.vector();
                let mut right = random.vector();
                left.0[lane] = first;
                right.0[lane] = second;
                check_sub(left, right);
            }
        }
    }
    for _ in 0..RANDOM_VECTORS {
        check_sub(random.vector(), random.vector());
    }
}

fn check_subs(left: Bytes<16>, right: Bytes<16>) {
    assert_eq!(
        subs_16(black_box(left), black_box(right)).0,
        plain::subs(left, right).0
    );
}

#[test]
fn subs_matches_plain() {
    let mut random = SplitMix64(8);
    for lane in 0..16 {
        for first in u8::MIN..=u8::MAX {
            for second in u8::MIN..=u8::MAX {
                let mut left = random.vector();
                let mut right = random.vector();
                left.0[lane] = first;
                right.0[lane] = second;
                check_subs(left, right);
            }
        }
    }
    for _ in 0..RANDOM_VECTORS {
        check_subs(random.vector(), random.vector());
    }
}

fn check_and(left: Bytes<16>, right: Bytes<16>) {
    assert_eq!(
        and_16(black_box(left), black_box(right)).0,
        plain::and(left, right).0
    );
}

#[test]
fn and_matches_plain() {
    let mut random = SplitMix64(9);
    for lane in 0..16 {
        for first in u8::MIN..=u8::MAX {
            for second in u8::MIN..=u8::MAX {
                let mut left = random.vector();
                let mut right = random.vector();
                left.0[lane] = first;
                right.0[lane] = second;
                check_and(left, right);
            }
        }
    }
    for _ in 0..RANDOM_VECTORS {
        check_and(random.vector(), random.vector());
    }
}

fn check_eq(left: Bytes<16>, right: Bytes<16>) {
    assert_eq!(
        eq_16(black_box(left), black_box(right)).0,
        plain::eq(left, right).0
    );
}

#[test]
fn eq_matches_plain() {
    let mut random = SplitMix64(10);
    for lane in 0..16 {
        for first in u8::MIN..=u8::MAX {
            for second in u8::MIN..=u8::MAX {
                let mut left = random.vector();
                let mut right = random.vector();
                left.0[lane] = first;
                right.0[lane] = second;
                check_eq(left, right);
            }
        }
    }
    for _ in 0..RANDOM_VECTORS {
        check_eq(random.vector(), random.vector());
    }
}

fn check_lt(left: Bytes<16>, right: Bytes<16>) {
    assert_eq!(
        lt_16(black_box(left), black_box(right)).0,
        plain::lt(left, right).0
    );
}

#[test]
fn lt_matches_plain() {
    let mut random = SplitMix64(11);
    for lane in 0..16 {
        for first in u8::MIN..=u8::MAX {
            for second in u8::MIN..=u8::MAX {
                let mut left = random.vector();
                let mut right = random.vector();
                left.0[lane] = first;
                right.0[lane] = second;
                check_lt(left, right);
            }
        }
    }
    for _ in 0..RANDOM_VECTORS {
        check_lt(random.vector(), random.vector());
    }
}

fn check_or(left: Bytes<16>, right: Bytes<16>) {
    assert_eq!(
        or_16(black_box(left), black_box(right)).0,
        plain::or(left, right).0
    );
}

#[test]
fn or_matches_plain() {
    let mut random = SplitMix64(5);
    for lane in 0..16 {
        for first in u8::MIN..=u8::MAX {
            for second in u8::MIN..=u8::MAX {
                let mut left = random.vector();
                let mut right = random.vector();
                left.0[lane] = first;
                right.0[lane] = second;
                check_or(left, right);
            }
        }
    }
    for _ in 0..RANDOM_VECTORS {
        check_or(random.vector(), random.vector());
    }
}

fn check_word_shift(
    selected: impl Fn(Bytes<16>) -> Bytes<16>,
    reference: impl Fn(Bytes<16>) -> Bytes<16>,
) {
    let mut random = SplitMix64(3);
    for position in 0..4 {
        for bit in 0..32 {
            let mut value = random.vector();
            let offset = position * 4;
            value.0[offset..offset + 4].copy_from_slice(&(1_u32 << bit).to_le_bytes());
            assert_eq!(selected(black_box(value)).0, reference(value).0);
        }
    }
    for _ in 0..RANDOM_VECTORS {
        let value = random.vector();
        assert_eq!(selected(black_box(value)).0, reference(value).0);
    }
}

fn check_all_words(
    selected: impl Fn(Bytes<16>) -> Bytes<16>,
    reference: impl Fn(Bytes<16>) -> Bytes<16>,
) {
    let mut random = SplitMix64(4);
    for position in 0..4 {
        let mut value = random.vector();
        let offset = position * 4;
        for word in u32::MIN..=u32::MAX {
            value.0[offset..offset + 4].copy_from_slice(&word.to_le_bytes());
            assert_eq!(selected(black_box(value)).0, reference(value).0);
        }
    }
}

macro_rules! for_each_shift_count {
    ($check:ident, $selected:ident, $reference:ident, $($count:expr),+ $(,)?) => {
        $($check($selected::<{ $count }>, plain::$reference::<{ $count }, 16>);)+
    };
}

#[test]
fn shl32_matches_plain() {
    for_each_shift_count!(
        check_word_shift,
        shl32_16,
        shl32,
        0,
        4,
        6,
        10,
        12,
        18,
        24,
        31,
        32,
        33,
        u32::MAX
    );
}

#[test]
fn shr32_matches_plain() {
    for_each_shift_count!(
        check_word_shift,
        shr32_16,
        shr32,
        0,
        4,
        8,
        10,
        16,
        18,
        24,
        31,
        32,
        33,
        u32::MAX
    );
}

#[test]
#[ignore = "exhausts every 32-bit word in each word position for the codec's hardware shift counts"]
fn shifts_match_plain_for_every_word() {
    for_each_shift_count!(check_all_words, shl32_16, shl32, 10, 24);
    for_each_shift_count!(check_all_words, shr32_16, shr32, 4, 18);
}

#[test]
#[ignore = "exhausts every 32-bit word in each position for the decoder's hardware shift counts"]
fn decode_shifts_match_plain_for_every_word() {
    for_each_shift_count!(check_all_words, shl32_16, shl32, 6, 12);
    for_each_shift_count!(check_all_words, shr32_16, shr32, 8, 16);
}
