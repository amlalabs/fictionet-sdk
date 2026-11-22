//! Prefix integers (RFC 7541 5.1): RFC values read and written whole and
//! one octet at a time, unusual inputs (fragments, padding, refusals with a
//! large unread suffix), streams of small integers, and 10 MB of the
//! integers HPACK and QPACK send. One call is one integer read or written,
//! or one whole stream.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_codec::{Emit, Fed, Parse};
use fictionet_codec::{SM, Source};
use fictionet_core::{Piece, Time};
use fictionet_proto_prefix_int::prefix_int::{Error, Integer, MAX_BYTES, PutInteger};
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
}

type Read = (Option<Result<u64, Error>>, usize, Result<(), Error>);

fn read(prefix: u8, max_value: u64, limit: usize, wire: &[u8], chunk: usize) -> Read {
    let mut parser = Integer::with_limits(prefix, max_value, limit);
    let mut used = 0;
    for part in wire.chunks(chunk) {
        let mut input = Piece::new(part);
        parser.step(Time(0), &mut input);
        used += part.len() - input.len();
        if let Some(value) = parser.next() {
            return (Some(value.map(|fed| fed.found())), used, parser.end());
        }
    }
    (None, used, parser.end())
}

fn write(prefix: u8, value: u64, chunk: usize, out: &mut [u8; MAX_BYTES]) -> usize {
    let mut encoder = PutInteger::new(prefix, 0, value).expect("valid flags");
    let mut used = 0;
    loop {
        let end = (used + chunk).min(out.len());
        let (n, done) = encoder.emit(&mut out[used..end]);
        used += n;
        if done {
            return used;
        }
        assert_ne!(n, 0, "encoder stalled with room");
    }
}

/// The valid integers: prefix width and value, by name.
fn valid(name: &str) -> (u8, u64) {
    match name {
        "zero prefix 5" => (5, 0),
        "RFC ten prefix 5" => (5, 10),
        "prefix boundary" => (5, 31),
        "RFC 1337 prefix 5" => (5, 1337),
        "RFC 42 prefix 8" => (8, 42),
        "HPACK index prefix 7" => (7, 257),
        "QPACK prefix 1" => (1, 1 << 20),
        "maximum value prefix 5" => (5, u64::MAX),
        "maximum value prefix 8" => (8, u64::MAX),
        _ => panic!("no integer {name}"),
    }
}

const VALID: [&str; 9] = [
    "zero prefix 5",
    "RFC ten prefix 5",
    "prefix boundary",
    "RFC 1337 prefix 5",
    "RFC 42 prefix 8",
    "HPACK index prefix 7",
    "QPACK prefix 1",
    "maximum value prefix 5",
    "maximum value prefix 8",
];

/// A valid integer's wire form, checked: its size, both chunkings read it
/// back, and both room sizes write the same octets.
fn valid_wire(prefix: u8, value: u64) -> ([u8; MAX_BYTES], usize) {
    let mut wire = [0; MAX_BYTES];
    let size = write(prefix, value, MAX_BYTES, &mut wire);
    assert_eq!(size, PutInteger::size(prefix, value));
    for chunk in [1, MAX_BYTES] {
        assert_eq!(
            read(prefix, u64::MAX, MAX_BYTES, &wire[..size], chunk),
            (Some(Ok(value)), size, Ok(())),
        );
        let mut emitted = [0; MAX_BYTES];
        assert_eq!(write(prefix, value, chunk, &mut emitted), size);
        assert_eq!(&emitted[..size], &wire[..size]);
    }
    (wire, size)
}

/// Reads a valid integer from pieces of `CHUNK` octets.
#[divan::bench(args = VALID, consts = [1, MAX_BYTES])]
fn read_valid<const CHUNK: usize>(bencher: Bencher, name: &str) {
    let (prefix, value) = valid(name);
    let (wire, size) = valid_wire(prefix, value);
    let expected = (Some(Ok(value)), size, Ok(()));
    let mut wrong = 0u64;
    Bench::new(bencher)
        .steady_state()
        .case(name)
        .bytes(size)
        .run(|| {
            if read(prefix, u64::MAX, MAX_BYTES, black_box(&wire[..size]), CHUNK) != expected {
                wrong += 1;
            }
        });
    assert_eq!(wrong, 0, "every read gave the value");
}

/// Writes a valid integer into room of `CHUNK` octets at a time.
#[divan::bench(args = VALID, consts = [1, MAX_BYTES])]
fn write_valid<const CHUNK: usize>(bencher: Bencher, name: &str) {
    let (prefix, value) = valid(name);
    let (wire, size) = valid_wire(prefix, value);
    let mut emitted = [0; MAX_BYTES];
    let mut wrong = 0u64;
    Bench::new(bencher)
        .steady_state()
        .case(name)
        .bytes(size)
        .run(|| {
            if write(prefix, black_box(value), CHUNK, black_box(&mut emitted)) != size {
                wrong += 1;
            }
        });
    assert_eq!(wrong, 0, "every write gave the whole integer");
    assert_eq!(&emitted[..size], &wire[..size]);
}

/// The encoded size of a valid integer.
#[divan::bench(args = VALID)]
fn encoded_size(bencher: Bencher, name: &str) {
    let (prefix, value) = valid(name);
    let (_, size) = valid_wire(prefix, value);
    let mut wrong = 0u64;
    Bench::new(bencher)
        .steady_state()
        .case(name)
        .bytes(size)
        .run(|| {
            if PutInteger::size(prefix, black_box(value)) != size {
                wrong += 1;
            }
        });
    assert_eq!(wrong, 0);
}

/// An unusual input: its wire, the value and octet limits, and what a read
/// gives.
fn unusual(name: &str) -> (Vec<u8>, u64, usize, Read) {
    let mut padding = vec![128; 1 << 20];
    padding[0] = 31;
    *padding.last_mut().expect("nonempty padding") = 0;
    match name {
        "empty" => (Vec::new(), u64::MAX, MAX_BYTES, (None, 0, Ok(()))),
        "truncated" => (
            vec![31, 128],
            u64::MAX,
            MAX_BYTES,
            (None, 2, Err(Error::Cut)),
        ),
        "value refusal" => (
            vec![31, 255, 0],
            31,
            MAX_BYTES,
            (Some(Err(Error::Overflow)), 2, Ok(())),
        ),
        "overflow" => (
            vec![255; 32],
            u64::MAX,
            MAX_BYTES,
            (Some(Err(Error::Overflow)), 11, Ok(())),
        ),
        "long legal zero padding" => {
            let length = padding.len();
            (padding, u64::MAX, length, (Some(Ok(31)), length, Ok(())))
        }
        "octet refusal with huge suffix" => (
            padding,
            u64::MAX,
            8,
            (Some(Err(Error::Overflow)), 8, Ok(())),
        ),
        "octet refusal without suffix" => (
            padding[..8].to_vec(),
            u64::MAX,
            8,
            (Some(Err(Error::Overflow)), 8, Ok(())),
        ),
        "small value with huge suffix" => {
            let mut trailing = vec![255; 1 << 20];
            trailing[0] = 10;
            (trailing, u64::MAX, MAX_BYTES, (Some(Ok(10)), 1, Ok(())))
        }
        _ => panic!("no input {name}"),
    }
}

const UNUSUAL: [&str; 8] = [
    "empty",
    "truncated",
    "value refusal",
    "overflow",
    "long legal zero padding",
    "octet refusal with huge suffix",
    "octet refusal without suffix",
    "small value with huge suffix",
];

fn read_unusual(bencher: Bencher, name: &str, octets: bool) {
    let (wire, max_value, limit, expected) = unusual(name);
    let chunk = if octets { 1 } else { wire.len().max(1) };
    assert_eq!(read(5, max_value, limit, &wire, chunk), expected, "{name}");
    let mut wrong = 0u64;
    Bench::new(bencher)
        .steady_state()
        .case(name)
        .bytes(wire.len())
        .run(|| {
            if read(5, max_value, limit, black_box(&wire), chunk) != expected {
                wrong += 1;
            }
        });
    assert_eq!(wrong, 0, "every read gave the same answer");
}

/// An unusual input, one octet a piece.
#[divan::bench(args = UNUSUAL)]
fn unusual_octets(bencher: Bencher, name: &str) {
    read_unusual(bencher, name, true);
}

/// An unusual input, whole.
#[divan::bench(args = UNUSUAL)]
fn unusual_whole(bencher: Bencher, name: &str) {
    read_unusual(bencher, name, false);
}

fn many(wire: &[u8], chunk: usize) -> (usize, u64) {
    let mut parser = Integer::new(5);
    let mut count = 0;
    let mut sum = 0;
    for part in wire.chunks(chunk) {
        let mut input = Piece::new(part);
        while !input.is_empty() {
            parser.step(Time(0), &mut input);
            let value = parser
                .next()
                .expect("complete integer")
                .expect("valid value");
            count += 1;
            sum += value.found();
            parser.reset();
        }
    }
    (count, sum)
}

/// 8192 one-octet integers back to back, from one piece or one octet a
/// piece. One call is the whole stream.
#[divan::bench(args = ["octets", "whole"])]
fn many_small(bencher: Bencher, pieces: &str) {
    let small: Vec<u8> = (0..30).cycle().take(8192).collect();
    let sum: u64 = small.iter().map(|&b| u64::from(b)).sum();
    let chunk = if pieces == "octets" { 1 } else { small.len() };
    assert_eq!(many(&small, chunk), (small.len(), sum));
    let mut wrong = 0u64;
    Bench::new(bencher)
        .steady_state()
        .case(pieces)
        .items(small.len())
        .run(|| {
            if many(black_box(&small), chunk) != (small.len(), sum) {
                wrong += 1;
            }
        });
    assert_eq!(wrong, 0, "every stream gave every integer");
}

/// A small xorshift generator, so the input is the same on every run.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

/// About 10 MB of integers with the sizes HPACK and QPACK send: mostly
/// small indexes and lengths that fit the prefix, some one- and two-group
/// values, and a few long ones. Gives the wire, each integer's prefix, and
/// the sum of the values.
fn mixed_wire() -> (Vec<u8>, Vec<u8>, u64) {
    const TARGET: usize = 10 * 1024 * 1024;
    let prefixes = [4u8, 5, 6, 7, 8];
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let mut wire = Vec::with_capacity(TARGET + MAX_BYTES);
    let mut sizes = Vec::new();
    let mut sum = 0u64;
    while wire.len() < TARGET {
        let pick = rng.next();
        let prefix = prefixes[(pick % 5) as usize];
        let value = match (pick >> 8) % 16 {
            0..=9 => (pick >> 16) % 14,
            10..=13 => (pick >> 16) % 300,
            14 => (pick >> 16) % 70_000,
            _ => pick >> 20,
        };
        let mut encoder = PutInteger::new(prefix, 0, value).expect("valid flags");
        let mut out = [0u8; MAX_BYTES];
        let (size, done) = encoder.emit(&mut out);
        assert!(done);
        wire.extend_from_slice(&out[..size]);
        sizes.push(prefix);
        sum = sum.wrapping_add(value);
    }
    (wire, sizes, sum)
}

/// Decodes the mixed stream, each integer with its own prefix; gives the
/// sum of the values, or `None` when one fails.
fn mixed(wire: &[u8], sizes: &[u8]) -> Option<u64> {
    let mut sum = 0u64;
    let mut input = Piece::new(wire);
    for &prefix in sizes {
        let mut parser = Integer::new(prefix);
        parser.step(Time(0), &mut input);
        match parser.next() {
            Some(Ok(Fed::Last(value))) => sum = sum.wrapping_add(value),
            _ => return None,
        }
        parser.reset();
    }
    Some(sum)
}

/// The whole 10 MB mixed stream, one call.
#[divan::bench]
fn mixed_stream(bencher: Bencher) {
    let (wire, sizes, sum) = mixed_wire();
    assert_eq!(mixed(&wire, &sizes), Some(sum));
    let mut wrong = 0u64;
    Bench::new(bencher)
        .steady_state()
        .bytes(wire.len())
        .run(|| {
            if mixed(black_box(&wire), &sizes) != Some(sum) {
                wrong += 1;
            }
        });
    assert_eq!(wrong, 0, "every stream gave every value");
}
