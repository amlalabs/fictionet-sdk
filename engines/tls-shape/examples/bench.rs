//! Instruction-count workloads for the record and reassembly paths.
//!
//! `bench <workload> <iterations>` runs one workload. Measure it twice with
//! `perf stat -e instructions:u`, at R and 2R iterations, and divide the
//! difference by R: start-up and setup cancel out.
//!
//! Workloads:
//! - `seal-null-<n>`, `roundtrip-null-<n>`: one record of `n` content octets
//!   through `Traffic::seal`, or `seal` then `open`, with an AEAD that does
//!   nothing. This is the record layer's own cost: header, nonce, inner
//!   type and padding scan, limits and sequence numbers.
//! - `seal-mask-<n>`, `roundtrip-mask-<n>`: the same with the `Mask`
//!   stand-in, which is not a cipher; its per-octet loop only shows that a
//!   per-octet primitive dominates.
//! - `reassemble-<f>`: one 16384-octet handshake message delivered in
//!   fragments of `f` octets, with a hash that absorbs nothing.
//! - `whole-<k>`: one record holding `k` complete 100-octet messages.

use fictionet_engine_tls_shape::testing::Mask;
use fictionet_engine_tls_shape::*;
use std::hint::black_box;

/// Does nothing: isolates the record layer from the cipher.
struct Null;

impl Aead for Null {
    fn seal(&self, _: &[u8; NONCE], _: &mut [u8], _: usize) {}
    fn open(&self, _: &[u8; NONCE], _: &mut [u8], _: usize) -> bool {
        true
    }
}

/// Absorbs nothing: isolates reassembly from the hash.
struct NoHash;

impl TranscriptHash for NoHash {
    fn absorb(&mut self, bytes: &[u8]) {
        black_box(bytes.len());
    }
    fn digest(&self, _: &mut [u8; SECRET_BYTES]) -> usize {
        0
    }
}

struct Count(usize);

impl Handshake for Count {
    fn message(&mut self, _: u8, body: &[u8]) -> Result<(), u8> {
        self.0 += body.len();
        Ok(())
    }
}

fn keyed<A: Aead>(aead: A) -> Traffic<A> {
    Traffic::keyed(
        Epoch::Application(false),
        aead,
        [7; NONCE],
        Secret::empty(),
        u64::MAX,
    )
}

fn records<A: Aead>(
    writer: &mut Traffic<A>,
    reader: &mut Traffic<A>,
    n: usize,
    open: bool,
    r: u64,
) {
    let mut record = vec![1u8; RECORD_LIMIT];
    for _ in 0..r {
        let total = match writer.seal(23, black_box(&mut record), n, 0) {
            Ok(total) => total,
            Err(_) => panic!("seal"),
        };
        if open {
            match reader.open(black_box(&mut record), total) {
                Ok(opened) => {
                    black_box(opened.content);
                }
                Err(_) => panic!("open"),
            }
        }
    }
}

fn message(kind: u8, n: usize) -> Vec<u8> {
    let mut out = vec![kind, (n >> 16) as u8, (n >> 8) as u8, n as u8];
    out.extend((0..n).map(|i| (i % 251) as u8));
    out
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let workload = args[1].as_str();
    let r: u64 = args[2].parse().unwrap_or(1);
    let (name, size) = match workload.rsplit_once('-') {
        Some((name, size)) => (name, size.parse::<usize>().unwrap_or(0)),
        None => (workload, 0),
    };
    match name {
        "seal-null" => records(&mut keyed(Null), &mut keyed(Null), size, false, r),
        "roundtrip-null" => records(&mut keyed(Null), &mut keyed(Null), size, true, r),
        "seal-mask" => records(
            &mut keyed(Mask { key: [3; 16] }),
            &mut keyed(Mask { key: [3; 16] }),
            size,
            false,
            r,
        ),
        "roundtrip-mask" => records(
            &mut keyed(Mask { key: [3; 16] }),
            &mut keyed(Mask { key: [3; 16] }),
            size,
            true,
            r,
        ),
        "reassemble" => {
            let bytes = message(11, 16384);
            let mut reassembly = Reassembly::new(MESSAGE_LIMIT);
            let mut hash = NoHash;
            let mut count = Count(0);
            for _ in 0..r {
                let mut at = 0;
                while at < bytes.len() {
                    let end = (at + size).min(bytes.len());
                    if reassembly
                        .deliver(&mut hash, &mut count, black_box(&bytes), at, end)
                        .is_err()
                    {
                        panic!("reassembly");
                    }
                    at = end;
                }
            }
            black_box(count.0);
        }
        "whole" => {
            let mut record = Vec::new();
            for _ in 0..size {
                record.extend(message(8, 100));
            }
            let mut reassembly = Reassembly::new(MESSAGE_LIMIT);
            let mut hash = NoHash;
            let mut count = Count(0);
            for _ in 0..r {
                if reassembly
                    .deliver(&mut hash, &mut count, black_box(&record), 0, record.len())
                    .is_err()
                {
                    panic!("reassembly");
                }
            }
            black_box(count.0);
        }
        _ => panic!("unknown workload {workload}"),
    }
}
