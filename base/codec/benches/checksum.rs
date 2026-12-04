//! The Internet checksum (RFC 1071) of messages from 1 octet to 64 KiB:
//! whole, as `internet` takes them, and cut in two at an odd octet, as
//! a stream gives them. One call is one message's checksum, checked
//! against a plain sum of 16-bit words.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_codec::SM;
use fictionet_codec::checksum::{Internet, internet};
use fictionet_codec::parse::{Borrowed, Bytewise};
use fictionet_core::{Piece, Time};
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
}

/// A message of `size` octets that is not all one value.
fn message(size: usize) -> Vec<u8> {
    (0..size)
        .map(|i| (i.wrapping_mul(151) ^ (i >> 8)).to_le_bytes()[0])
        .collect()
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
    !u16::try_from(sum).expect("the folded sum fits 16 bits")
}

const SIZES: [usize; 6] = [1, 20, 64, 1460, 16384, 65536];

/// A whole message.
#[divan::bench(args = SIZES)]
fn whole(bencher: Bencher<'_, '_>, size: usize) {
    let bytes = message(size);
    let expected = reference(&bytes);
    let mut wrong = 0u64;
    Bench::new(bencher)
        .steady_state()
        .case(size)
        .bytes(size)
        .run(|| {
            if internet(black_box(&bytes)) != expected {
                wrong += 1;
            }
        });
    assert_eq!(wrong, 0, "every checksum matched the reference");
}

/// A message in two pieces cut after its first octet, so the second run
/// starts with a byte pending.
#[divan::bench(args = SIZES)]
fn cut(bencher: Bencher<'_, '_>, size: usize) {
    let bytes = message(size);
    let expected = reference(&bytes);
    let (first, second) = bytes.split_at(1);
    let mut wrong = 0u64;
    Bench::new(bencher)
        .steady_state()
        .case(size)
        .bytes(size)
        .run(|| {
            let mut state = Internet::new();
            state.byte(black_box(first[0]));
            state.step(Time(0), &mut Piece::new(Borrowed(black_box(second))));
            if state.value() != expected {
                wrong += 1;
            }
        });
    assert_eq!(wrong, 0, "every checksum matched the reference");
}

/// A whole message checksummed using the shared SIMD layer.
#[divan::bench(args = SIZES)]
fn whole_simd(bencher: Bencher<'_, '_>, size: usize) {
    let bytes = message(size);
    let expected = reference(&bytes);
    let mut wrong = 0u64;
    Bench::new(bencher).case(size).bytes(size).run(|| {
        if fictionet_codec::checksum::internet_simd(black_box(&bytes)) != expected {
            wrong += 1;
        }
    });
    assert_eq!(wrong, 0, "every checksum matched the reference");
}
