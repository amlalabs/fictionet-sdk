//! Decodes about 10 MB of prefix integers and prints the rate.
//!
//! The input mixes the sizes HPACK and QPACK send: mostly small indexes and
//! lengths that fit the prefix, some one- and two-group values, and a few
//! long ones. Run with `cargo run --release --example decode_speed`.

use fictionet_codec::Emit;
use fictionet_codec::parse::{Fed, Parse};
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_proto_prefix_int::prefix_int::{Integer, MAX_BYTES, PutInteger};
use std::time::Instant;

const TARGET: usize = 10 * 1024 * 1024;
const ROUNDS: usize = 5;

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

fn main() {
    let prefixes = [4u8, 5, 6, 7, 8];
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let mut wire = Vec::with_capacity(TARGET + MAX_BYTES);
    let mut sizes = Vec::new();
    while wire.len() < TARGET {
        let pick = rng.next();
        let prefix = prefixes[(pick % 5) as usize];
        let value = match (pick >> 8) % 16 {
            0..=9 => (pick >> 16) % 14,
            10..=13 => (pick >> 16) % 300,
            14 => (pick >> 16) % 70_000,
            _ => pick >> 20,
        };
        let Ok(mut encoder) = PutInteger::new(prefix, 0, value) else {
            return;
        };
        let mut out = [0u8; MAX_BYTES];
        let (size, _) = encoder.emit(&mut out);
        wire.extend_from_slice(&out[..size]);
        sizes.push(prefix);
    }
    let mut best = f64::MAX;
    let mut sum = 0u64;
    for _ in 0..ROUNDS {
        let start = Instant::now();
        let mut input = Piece::new(&wire[..]);
        for &prefix in &sizes {
            let mut parser = Integer::new(prefix);
            parser.step(Time(0), &mut input);
            match parser.next() {
                Some(Ok(Fed::Last(value))) => sum = sum.wrapping_add(value),
                _ => {
                    println!("decode failed");
                    return;
                }
            }
            parser.reset();
        }
        let took = start.elapsed().as_secs_f64();
        if took < best {
            best = took;
        }
    }
    let megabytes = wire.len() as f64 / 1e6;
    println!(
        "{} integers, {:.1} MB: best of {} {:.1} ms, {:.0} MB/s (checksum {})",
        sizes.len(),
        megabytes,
        ROUNDS,
        best * 1e3,
        megabytes / best,
        sum
    );
}
