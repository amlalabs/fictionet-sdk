//! What the QPACK decoder costs on the QPACK Offline Interop corpus
//! (qpackers/qifs, the files kept in `tests/data/qifs`), paired with the
//! fastest references on the same files.
//!
//! - `decode`: one connection's whole interop file: a fresh decoder that
//!   advertised the file's capacity and blocked streams, every encoder
//!   stream block applied and every field section decoded, in file order.
//!   Each call counts the lines and their octets; the counts are checked
//!   against the QIF before timing.
//! - `quiche`: quiche 0.30's decoder on the static-only files (capacity 0;
//!   quiche has no dynamic table), the same sections, the same counts.
//!
//! ls-qpack, the C decoder, runs the same files in a harness of its own
//! (outside this tree, built where the benchmark runs); the lane's
//! findings file has its counts beside these.

use std::hint::black_box;
use std::path::PathBuf;

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_proto_qpack::decoder::{Excess, Limits, Outcome};

#[path = "../tests/memory/mod.rs"]
mod memory;

fn main() {
    fictionet_bench_support::main();
}

const LIMITS: Limits = Limits {
    octets_max: 9,
    string_max: 1 << 20,
};

/// The files, by encoder and settings (`netbsd.out.<capacity>.<blocked>.<ack>`).
/// Each decodes in file order without a blocked section.
const FILES: [&str; 6] = [
    "ls-qpack/netbsd.out.0.0.0",
    "ls-qpack/netbsd.out.4096.0.0",
    "ls-qpack/netbsd.out.4096.100.0",
    "nghttp3/netbsd.out.4096.0.0",
    "f5/netbsd.out.4096.0.0",
    "proxygen/netbsd.out.4096.0.0",
];

/// One interop file: its blocks, and the settings its name gives.
struct File {
    blocks: Vec<(u64, Vec<u8>)>,
    capacity: usize,
    blocked: usize,
    size: usize,
}

fn file(name: &str) -> File {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/data/qifs/encoded/qpack-06")
        .join(name);
    let bytes = std::fs::read(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
    let mut blocks = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        let stream = u64::from_be_bytes(bytes[at..at + 8].try_into().unwrap());
        let length = u32::from_be_bytes(bytes[at + 8..at + 12].try_into().unwrap()) as usize;
        blocks.push((stream, bytes[at + 12..at + 12 + length].to_vec()));
        at += 12 + length;
    }
    let settings: Vec<&str> = name.split(".out.").nth(1).unwrap().split('.').collect();
    File {
        blocks,
        capacity: settings[0].parse().unwrap(),
        blocked: settings[1].parse().unwrap(),
        size: bytes.len(),
    }
}

/// The lines and octets of the QIF these files encode.
fn expected() -> (u64, u64) {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/data/qifs/qifs/netbsd.qif");
    let text = std::fs::read(&path).unwrap();
    let mut lines = 0;
    let mut octets = 0;
    for line in text.split(|&octet| octet == b'\n') {
        if line.is_empty() || line[0] == b'#' {
            continue;
        }
        lines += 1;
        octets += line.len() as u64 - 1;
    }
    (lines, octets)
}

/// The RFC 9204 decoder, which starts at capacity zero (section 3.2.3):
/// the corpus was encoded under a draft whose table started at the
/// maximum, so a Set Dynamic Table Capacity goes first, as an RFC encoder
/// sends it.
const fn set_capacity(capacity: usize) -> [u8; 3] {
    // 001 + 5-bit prefix: 31, then (capacity - 31) in two 7-bit groups.
    let rest = capacity - 31;
    [0x3f, (rest % 128) as u8 | 0x80, (rest / 128) as u8]
}

/// Decodes one file; gives the lines and their octets.
fn decode(file: &File, pending: &mut Vec<u8>, out: &mut memory::VecLines) -> (u64, u64) {
    let mut decoder =
        memory::decoder(file.capacity, file.blocked, 128, LIMITS, Excess::Reject).expect("decoder");
    if file.capacity > 0 {
        let set = set_capacity(file.capacity);
        assert_eq!(decoder.encoder_stream(&set), Ok(set.len()));
    }
    pending.clear();
    let mut lines = 0;
    let mut octets = 0;
    for (stream, data) in &file.blocks {
        if *stream == 0 {
            pending.extend_from_slice(data);
            let used = decoder.encoder_stream(pending).expect("encoder stream");
            pending.drain(..used);
            continue;
        }
        match decoder.decode_section(*stream, data, out) {
            Outcome::Decoded { .. } => {
                lines += out.len() as u64;
                for index in 0..out.len() {
                    octets += out.octets(index).len() as u64;
                }
            }
            other => panic!("stream {stream}: {other:?}"),
        }
    }
    (lines, octets)
}

#[divan::bench(args = FILES)]
fn ours(bencher: Bencher, name: &str) {
    let file = file(name);
    let mut pending = Vec::with_capacity(1 << 16);
    let mut out = memory::lines(1 << 16);
    let want = expected();
    assert_eq!(decode(&file, &mut pending, &mut out), want, "{name}");
    let mut sum = 0;
    let calls = Bench::new(bencher)
        .case(name)
        .bytes(file.size)
        .run(|| sum += decode(black_box(&file), &mut pending, &mut out).0);
    assert_eq!(sum, want.0 * calls);
}

/// quiche's decoder on a static-only file; gives the lines and octets.
fn quiche_decode(file: &File) -> (u64, u64) {
    let mut decoder = quiche::h3::qpack::Decoder::new();
    let mut lines = 0;
    let mut octets = 0;
    for (stream, data) in &file.blocks {
        assert_ne!(*stream, 0, "a static-only file has no encoder stream");
        let headers = decoder.decode(data, u64::MAX).expect("section");
        lines += headers.len() as u64;
        for header in &headers {
            use quiche::h3::NameValue;
            octets += (header.name().len() + header.value().len()) as u64;
        }
    }
    (lines, octets)
}

#[divan::bench(args = ["ls-qpack/netbsd.out.0.0.0"])]
fn quiche(bencher: Bencher, name: &str) {
    let file = file(name);
    let want = expected();
    assert_eq!(quiche_decode(&file), want, "{name}");
    let mut sum = 0;
    let calls = Bench::new(bencher)
        .case(name)
        .bytes(file.size)
        .run(|| sum += quiche_decode(black_box(&file)).0);
    assert_eq!(sum, want.0 * calls);
}
