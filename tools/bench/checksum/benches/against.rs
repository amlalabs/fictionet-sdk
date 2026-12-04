//! The Internet checksum (RFC 1071) of `checksum::internet` against the
//! fastest implementations we know of, on the same messages: 20, 40, 64, 576,
//! 1460, 9000 and 65536 octets, each starting at an address that is a
//! multiple of 64 (`aligned`) and one octet after it (`odd`).
//!
//! - `linux`: Linux v7.3.5's own C, `ip_compute_csum`.
//!   On x86-64 that is `csum_fold(csum_partial(buff, len, 0))` from
//!   `arch/x86/lib/csum-partial_64.c`: `adc` chains over 80, 40, 32, 16 and
//!   8 octets, the tail as one word. On arm64 it is `~do_csum(buff, len)`
//!   from `arch/arm64/lib/csum.c`: 64 octets a loop as four 128-bit numbers,
//!   each folded with its halves swapped, from the first octet's 8-byte word
//!   rounded down.
//! - `dpdk`: DPDK v26.07's own C, `rte_raw_cksum` from `lib/net/rte_cksum.h`,
//!   complemented as its users do.
//! - `linux_gcc`, `dpdk_gcc`: the same C compiled by GCC, both projects'
//!   default compiler on Linux, at the same flags (x86-64 Linux only).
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
//! The C rows run only when `FICTIONET_BENCH_CSRC` names the downloaded
//! sources (see build.rs). The C is compiled with clang, the kernel's at
//! -O2 and DPDK's at -O3, for the Rust's target. Every call's result is
//! checked against a plain sum of 16-bit words.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_checksum_bench::Padded;
use fictionet_codec::checksum::internet;
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
}

const SIZES: [usize; 7] = [20, 40, 64, 576, 1460, 9000, 65536];

/// A buffer holding a message of `size` octets that starts `skew` octets
/// after a multiple of 64, with at least 64 octets before it and 64 after,
/// and where in it the message starts.
fn message(size: usize, skew: usize) -> (Vec<u8>, usize) {
    let mut buffer = vec![0u8; size + 192];
    let start = 64 + (64 - buffer.as_ptr() as usize % 64) % 64 + skew;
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
    checksum: fn(Padded<'_>) -> u16,
) {
    let (buffer, start) = message(size, skew);
    let padded = Padded::new(&buffer, start, size).expect("64 octets on each side");
    let expected = reference(padded.bytes());
    let mut wrong = 0u64;
    Bench::new(bencher)
        .case(format!("{name} {size}"))
        .bytes(size)
        .run(|| {
            if checksum(black_box(padded)) != expected {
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

candidate!(fictionet_aligned, fictionet_odd, |m| internet(m.bytes()));
#[cfg(fictionet_bench_c)]
candidate!(linux_aligned, linux_odd, fictionet_checksum_bench::linux);
#[cfg(fictionet_bench_c)]
candidate!(dpdk_aligned, dpdk_odd, fictionet_checksum_bench::dpdk);
#[cfg(fictionet_bench_gcc)]
candidate!(
    linux_gcc_aligned,
    linux_gcc_odd,
    fictionet_checksum_bench::linux_gcc
);
#[cfg(fictionet_bench_gcc)]
candidate!(
    dpdk_gcc_aligned,
    dpdk_gcc_odd,
    fictionet_checksum_bench::dpdk_gcc
);
candidate!(smoltcp_aligned, smoltcp_odd, smoltcp::checksum);
candidate!(fuchsia_aligned, fuchsia_odd, fuchsia::checksum);

#[expect(
    clippy::cast_possible_truncation,
    reason = "a line-for-line port of smoltcp, whose integer casts truncate"
)]
mod smoltcp {
    use fictionet_checksum_bench::Padded;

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

    pub fn checksum(message: Padded<'_>) -> u16 {
        !data(message.bytes())
    }
}

mod fuchsia {
    use fictionet_checksum_bench::Padded;

    pub fn checksum(message: Padded<'_>) -> u16 {
        u16::from_be_bytes(internet_checksum::checksum(message.bytes()))
    }
}
