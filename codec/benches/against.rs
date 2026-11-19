//! The Internet checksum (RFC 1071) of `checksum::internet` against the
//! fastest implementations we know of, on the same messages: 20, 40, 64, 576,
//! 1460, 9000 and 65536 octets, each starting at an address that is a
//! multiple of 64 (`aligned`) and one octet after it (`odd`).
//!
//! - `linux_x86`: Linux's `csum_partial` for x86-64
//!   (`arch/x86/lib/csum-partial_64.c`, master on 2026-11-18): two
//!   independent chains of `adc` over 40 octets each, then 40, 32, 16 and 8
//!   octets, then the last 1 to 7 octets as one zero-padded word. The
//!   kernel writes its `adc` chains in assembly; this port writes them with
//!   `_addcarry_u64`, which compiles to the same `add`/`adc` chain. The
//!   kernel reads the tail with `load_unaligned_zeropad`; this port copies
//!   it into a zeroed word. x86-64 only.
//! - `linux_arm64`: Linux's `do_csum` for arm64 (`arch/arm64/lib/csum.c`,
//!   the same date): 64 octets a loop as four 128-bit numbers, each folded
//!   with its halves swapped, then 16 and 8 octets with `accumulate`. The
//!   kernel rounds the start down to 8 octets and masks the bytes before
//!   and after the buffer; a safe port cannot read outside the slice, so
//!   it starts at the slice and zero-pads the last word instead.
//! - `dpdk`: DPDK's `rte_raw_cksum` (`lib/net/rte_cksum.h`, main on
//!   2026-11-18): native-order 16-bit words added into a 32-bit sum, a
//!   loop compilers vectorize. 65535 octets is the most it can take
//!   without the sum wrapping, which these sizes stay under.
//! - `smoltcp`: `smoltcp::wire::ip::checksum::data` from smoltcp 0.14.0:
//!   two native-order 16-bit words per 4 octets into a 32-bit sum. Ported
//!   with `wrapping_add` for `+=`, which is what a release build without
//!   overflow checks compiles; this workspace builds with them on.
//! - `fuchsia`: the `internet-checksum` crate 0.2.1 (Fuchsia's), which adds
//!   128-bit words with a carry on x86-64 and 64-bit words elsewhere, and
//!   16-bit words below 64 octets. Used as published, built without
//!   overflow checks as its users build it (the workspace's
//!   `profile.bench.package` entry).
//!
//! Every call's result is checked against a plain sum of 16-bit words.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_codec::checksum::internet;
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
}

const SIZES: [usize; 7] = [20, 40, 64, 576, 1460, 9000, 65536];

/// A buffer holding a message of `size` octets that starts `skew` octets
/// after a multiple of 64, and where in it the message starts.
fn message(size: usize, skew: usize) -> (Vec<u8>, usize) {
    let mut buffer = vec![0u8; size + 128];
    let start = (64 - buffer.as_ptr() as usize % 64) % 64 + skew;
    for (i, byte) in buffer[start..start + size].iter_mut().enumerate() {
        *byte = (i.wrapping_mul(151) ^ (i >> 8)).to_le_bytes()[0];
    }
    (buffer, start)
}

/// RFC 1071 section 1, one 16-bit word at a time.
fn reference(bytes: &[u8]) -> u16 {
    let mut sum = 0u64;
    for pair in bytes.chunks(2) {
        let high = u64::from(pair[0]) << 8;
        let low = pair.get(1).map_or(0, |&low| u64::from(low));
        sum += high | low;
    }
    while sum >> 16 != 0 {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !u16::try_from(sum).expect("every carry folded in")
}

/// Times `checksum` on a message of `size` octets starting `skew` octets
/// after a multiple of 64.
fn measure(
    bencher: Bencher<'_, '_>,
    name: &str,
    size: usize,
    skew: usize,
    checksum: fn(&[u8]) -> u16,
) {
    let (buffer, start) = message(size, skew);
    let bytes = &buffer[start..start + size];
    let expected = reference(bytes);
    let mut wrong = 0u64;
    Bench::new(bencher)
        .case(format!("{name} {size}"))
        .bytes(size)
        .run(|| {
            if checksum(black_box(bytes)) != expected {
                wrong += 1;
            }
        });
    assert_eq!(wrong, 0, "every checksum matched the reference");
}

/// An aligned and an odd-start benchmark of one implementation.
macro_rules! candidate {
    ($aligned:ident, $odd:ident, $checksum:expr) => {
        #[divan::bench(args = SIZES)]
        fn $aligned(bencher: Bencher<'_, '_>, size: usize) {
            measure(bencher, stringify!($aligned), size, 0, $checksum);
        }

        #[divan::bench(args = SIZES)]
        fn $odd(bencher: Bencher<'_, '_>, size: usize) {
            measure(bencher, stringify!($odd), size, 1, $checksum);
        }
    };
}

candidate!(fictionet_aligned, fictionet_odd, internet);
#[cfg(target_arch = "x86_64")]
candidate!(linux_x86_aligned, linux_x86_odd, linux_x86::checksum);
candidate!(linux_arm64_aligned, linux_arm64_odd, linux_arm64::checksum);
candidate!(dpdk_aligned, dpdk_odd, dpdk::checksum);
candidate!(smoltcp_aligned, smoltcp_odd, smoltcp::checksum);
candidate!(fuchsia_aligned, fuchsia_odd, fuchsia::checksum);

/// Linux's 32-bit partial sums, folded to 16 bits and complemented as
/// `csum_fold` does, read in network order.
const fn linux_fold(sum: u32) -> u16 {
    let mut folded = (sum & 0xffff) + (sum >> 16);
    folded = (folded & 0xffff) + (folded >> 16);
    let [low, high, _, _] = folded.to_le_bytes();
    u16::from_be_bytes((!u16::from_le_bytes([low, high])).to_ne_bytes())
}

/// The native-order 64-bit word of eight octets.
fn word(bytes: &[u8]) -> u64 {
    u64::from_ne_bytes(bytes[..8].try_into().unwrap())
}

#[cfg(target_arch = "x86_64")]
mod linux_x86 {
    use super::{linux_fold, word};
    use core::arch::x86_64::_addcarry_u64;

    /// `update_csum_40b`: five words in one `adc` chain, the carry added
    /// back at the end.
    #[inline]
    fn update_40(sum: u64, m: &[u8]) -> u64 {
        let mut out = 0u64;
        let mut carry = _addcarry_u64(0, sum, word(&m[0..]), &mut out);
        carry = _addcarry_u64(carry, out, word(&m[8..]), &mut out);
        carry = _addcarry_u64(carry, out, word(&m[16..]), &mut out);
        carry = _addcarry_u64(carry, out, word(&m[24..]), &mut out);
        carry = _addcarry_u64(carry, out, word(&m[32..]), &mut out);
        _addcarry_u64(carry, out, 0, &mut out);
        out
    }

    /// `count` words in one `adc` chain from `sum`.
    #[inline]
    fn update(sum: u64, m: &[u8], count: usize) -> u64 {
        let mut out = sum;
        let mut carry = 0u8;
        for i in 0..count {
            carry = _addcarry_u64(carry, out, word(&m[8 * i..]), &mut out);
        }
        _addcarry_u64(carry, out, 0, &mut out);
        out
    }

    /// `csum_finalize_sum`.
    #[inline]
    const fn finalize(sum: u64) -> u32 {
        (sum.wrapping_add(sum.rotate_right(32)) >> 32) as u32
    }

    /// `csum_partial(buff, len, 0)`.
    #[inline(never)]
    pub fn csum_partial(mut buff: &[u8]) -> u32 {
        let mut temp64 = 0u64;
        if buff.len() >= 80 {
            let mut temp64_2 = 0u64;
            while buff.len() >= 80 {
                temp64 = update_40(temp64, buff);
                temp64_2 = update_40(temp64_2, &buff[40..]);
                buff = &buff[80..];
            }
            temp64 = update(temp64, &temp64_2.to_ne_bytes(), 1);
        }
        if buff.len() >= 40 {
            temp64 = update_40(temp64, buff);
            buff = &buff[40..];
            if buff.is_empty() {
                return finalize(temp64);
            }
        }
        if buff.len() & 32 != 0 {
            temp64 = update(temp64, buff, 4);
            buff = &buff[32..];
        }
        if buff.len() & 16 != 0 {
            temp64 = update(temp64, buff, 2);
            buff = &buff[16..];
        }
        if buff.len() & 8 != 0 {
            temp64 = update(temp64, buff, 1);
            buff = &buff[8..];
        }
        if buff.len() & 7 != 0 {
            let mut trail = [0u8; 8];
            trail[..buff.len()].copy_from_slice(buff);
            temp64 = update(temp64, &trail, 1);
        }
        finalize(temp64)
    }

    pub fn checksum(bytes: &[u8]) -> u16 {
        linux_fold(csum_partial(bytes))
    }
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "a line-for-line port of C, whose integer casts truncate"
)]
mod linux_arm64 {
    use super::{linux_fold, word};

    /// `accumulate`: a 64-bit add with its carry added back.
    #[inline]
    fn accumulate(sum: u64, data: u64) -> u64 {
        let tmp = u128::from(sum) + u128::from(data);
        (tmp + (tmp >> 64)) as u64
    }

    /// The 128-bit number of sixteen native-order octets.
    #[inline]
    fn wide(bytes: &[u8]) -> u128 {
        u128::from_ne_bytes(bytes[..16].try_into().unwrap())
    }

    /// One of `do_csum`'s 128-bit folds: the number plus itself with its
    /// halves swapped.
    #[inline]
    const fn swap_add(x: u128) -> u128 {
        x.wrapping_add(x.rotate_left(64))
    }

    /// `do_csum(buff, len)` from an address that is a multiple of 8.
    #[inline(never)]
    pub fn do_csum(buff: &[u8]) -> u32 {
        if buff.is_empty() {
            return 0;
        }
        let mut sum64 = 0u64;
        let mut at = 0usize;
        // The body: 64 octets a loop while more than 64 are left.
        while buff.len() - at > 64 {
            let mut tmp1 = wide(&buff[at..]);
            let mut tmp2 = wide(&buff[at + 16..]);
            let mut tmp3 = wide(&buff[at + 32..]);
            let mut tmp4 = wide(&buff[at + 48..]);
            at += 64;
            tmp1 = swap_add(tmp1);
            tmp2 = swap_add(tmp2);
            tmp3 = swap_add(tmp3);
            tmp4 = swap_add(tmp4);
            tmp1 = ((tmp1 >> 64) << 64) | (tmp2 >> 64);
            tmp1 = swap_add(tmp1);
            tmp3 = ((tmp3 >> 64) << 64) | (tmp4 >> 64);
            tmp3 = swap_add(tmp3);
            tmp1 = ((tmp1 >> 64) << 64) | (tmp3 >> 64);
            tmp1 = swap_add(tmp1);
            tmp1 = ((tmp1 >> 64) << 64) | u128::from(sum64);
            tmp1 = swap_add(tmp1);
            sum64 = (tmp1 >> 64) as u64;
        }
        // Then 16 and 8 octets, and the last 1 to 8 zero-padded.
        while buff.len() - at > 16 {
            let tmp = wide(&buff[at..]);
            at += 16;
            sum64 = accumulate(sum64, tmp as u64);
            sum64 = accumulate(sum64, (tmp >> 64) as u64);
        }
        if buff.len() - at > 8 {
            sum64 = accumulate(sum64, word(&buff[at..]));
            at += 8;
        }
        let mut last = [0u8; 8];
        last[..buff.len() - at].copy_from_slice(&buff[at..]);
        sum64 = accumulate(sum64, u64::from_ne_bytes(last));
        // The folding.
        sum64 = sum64.wrapping_add(sum64.rotate_right(32));
        let mut sum = (sum64 >> 32) as u32;
        sum = sum.wrapping_add(sum.rotate_right(16));
        sum >> 16
    }

    pub fn checksum(bytes: &[u8]) -> u16 {
        linux_fold(do_csum(bytes))
    }
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "a line-for-line port of C, whose integer casts truncate"
)]
mod dpdk {
    /// `__rte_raw_cksum(buf, len, 0)`.
    #[inline(never)]
    pub fn raw_cksum(buf: &[u8]) -> u32 {
        let mut sum = 0u32;
        let (pairs, left) = buf.as_chunks::<2>();
        for pair in pairs {
            sum = sum.wrapping_add(u32::from(u16::from_ne_bytes(*pair)));
        }
        if let [left] = left {
            sum = sum.wrapping_add(u32::from(u16::from_ne_bytes([*left, 0])));
        }
        sum
    }

    /// `__rte_raw_cksum_reduce`.
    const fn reduce(mut sum: u32) -> u16 {
        sum = ((sum & 0xffff_0000) >> 16) + (sum & 0xffff);
        sum = ((sum & 0xffff_0000) >> 16) + (sum & 0xffff);
        sum as u16
    }

    pub fn checksum(bytes: &[u8]) -> u16 {
        u16::from_be_bytes((!reduce(raw_cksum(bytes))).to_ne_bytes())
    }
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "a line-for-line port of C, whose integer casts truncate"
)]
mod smoltcp {
    const fn propagate_carries(word: u32) -> u16 {
        let sum = (word >> 16) + (word & 0xffff);
        ((sum >> 16) as u16) + (sum as u16)
    }

    /// `checksum::data`.
    #[inline(never)]
    pub fn data(data: &[u8]) -> u16 {
        let mut accum: u32 = 0;
        let (chunks, mut rem) = data.as_chunks::<4>();
        for chunk in chunks {
            let val_0 = u16::from_ne_bytes(chunk[..2].try_into().unwrap());
            let val_1 = u16::from_ne_bytes(chunk[2..4].try_into().unwrap());
            accum = accum.wrapping_add(u32::from(val_0));
            accum = accum.wrapping_add(u32::from(val_1));
        }
        if rem.len() >= 2 {
            let val = u16::from_ne_bytes(rem[..2].try_into().unwrap());
            accum = accum.wrapping_add(u32::from(val));
            rem = &rem[2..];
        }
        if let Some(&value) = rem.first() {
            accum = accum.wrapping_add(u32::from(u16::from_ne_bytes([value, 0])));
        }
        let collapsed = propagate_carries(accum);
        u16::to_be(collapsed)
    }

    pub fn checksum(bytes: &[u8]) -> u16 {
        !data(bytes)
    }
}

mod fuchsia {
    pub fn checksum(bytes: &[u8]) -> u16 {
        u16::from_be_bytes(internet_checksum::checksum(bytes))
    }
}
