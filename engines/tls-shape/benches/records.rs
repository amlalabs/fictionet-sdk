//! The record and reassembly paths. One call is one record sealed, or
//! sealed and opened; one handshake message reassembled from fragments; or
//! one record of whole messages.
//!
//! `null` is an AEAD that does nothing, so its rows are the record layer's
//! own cost: header, nonce, inner type and padding scan, limits and
//! sequence numbers. `mask` is the `testing::Mask` stand-in, which is not a
//! cipher; its per-octet loop only shows that a per-octet primitive
//! dominates. Reassembly runs with a hash that absorbs nothing.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_engine_tls_shape::testing::Mask;
use fictionet_engine_tls_shape::{
    Aead, Epoch, HEADER, Handshake, MESSAGE_LIMIT, NONCE, RECORD_LIMIT, Reassembly, SECRET_BYTES,
    Secret, TAG, Traffic, TranscriptHash,
};
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
}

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

/// Counts the body octets of the messages it is handed.
struct Count(usize);

impl Handshake for Count {
    fn message(&mut self, _: u8, body: &[u8]) -> Result<(), u8> {
        self.0 += body.len();
        Ok(())
    }
}

const fn keyed<A: Aead>(aead: A) -> Traffic<A> {
    Traffic::keyed(
        Epoch::Application(false),
        aead,
        [7; NONCE],
        Secret::empty(),
        u64::MAX,
    )
}

const fn mask() -> Mask {
    Mask { key: [3; 16] }
}

/// Records per call. The record layer's own work is a few dozen
/// instructions, as small as one call's overhead, so a call runs a loop of
/// records, as the earlier perf-stat measurements did, and the table gives
/// the count per record.
const RECORDS: usize = 64;

/// One call: `RECORDS` records of `size` content octets sealed, and each
/// opened when `OPEN`. Gives how many sealed to their full length and how
/// many opened whole. The state comes in as `&mut` arguments, which the
/// compiler knows do not alias, as in the loop the earlier measurements
/// ran; reached through a closure's captures, it would be reloaded around
/// every `black_box`.
fn batch<A: Aead, const OPEN: bool>(
    writer: &mut Traffic<A>,
    reader: &mut Traffic<A>,
    record: &mut [u8],
    size: usize,
) -> (u64, u64) {
    let (mut sealed, mut opened) = (0, 0);
    for _ in 0..RECORDS {
        let Ok(total) = writer.seal(23, black_box(&mut *record), size, 0) else {
            panic!("seal");
        };
        if total == HEADER + size + 1 + TAG {
            sealed += 1;
        }
        if OPEN {
            let Ok(found) = reader.open(black_box(&mut *record), total) else {
                panic!("open");
            };
            if black_box(found.content) == size {
                opened += 1;
            }
        }
    }
    (sealed, opened)
}

/// Seals records of `size` content octets, and opens each when `OPEN`.
fn records<A: Aead, const OPEN: bool>(
    bencher: Bencher<'_, '_>,
    name: &str,
    aead: (A, A),
    size: usize,
) {
    let (mut writer, mut reader) = (keyed(aead.0), keyed(aead.1));
    let mut record = vec![1u8; RECORD_LIMIT];
    let (mut sealed, mut opened) = (0u64, 0u64);
    let calls = Bench::new(bencher)
        .steady_state()
        .case(format!("{name} {size}"))
        .items(RECORDS)
        .run(|| {
            let (whole, read) = batch::<A, OPEN>(&mut writer, &mut reader, &mut record, size);
            sealed += whole;
            opened += read;
        });
    let records = calls * RECORDS as u64;
    assert_eq!(sealed, records, "every record has its full length");
    let expected = if OPEN { records } else { 0 };
    assert_eq!(opened, expected, "every record opened whole");
}

#[divan::bench(args = [0, 1460, 16384])]
fn seal_null(bencher: Bencher<'_, '_>, size: usize) {
    records::<_, false>(bencher, "seal null", (Null, Null), size);
}

#[divan::bench(args = [0, 1460, 16384])]
fn roundtrip_null(bencher: Bencher<'_, '_>, size: usize) {
    records::<_, true>(bencher, "roundtrip null", (Null, Null), size);
}

#[divan::bench(args = [0, 1460, 16384])]
fn seal_mask(bencher: Bencher<'_, '_>, size: usize) {
    records::<_, false>(bencher, "seal mask", (mask(), mask()), size);
}

#[divan::bench(args = [0, 1460, 16384])]
fn roundtrip_mask(bencher: Bencher<'_, '_>, size: usize) {
    records::<_, true>(bencher, "roundtrip mask", (mask(), mask()), size);
}

fn message(kind: u8, n: usize) -> Vec<u8> {
    let [top, high, middle, low] = u32::try_from(n)
        .expect("fixture body length fits in u32")
        .to_be_bytes();
    assert_eq!(top, 0, "fixture body length fits in the handshake header");
    let mut out = vec![kind, high, middle, low];
    out.extend((0_u8..251).cycle().take(n));
    out
}

/// One 16384-octet handshake message delivered in fragments of `fragment`
/// octets.
#[divan::bench(args = [1, 100, 1460, 16384])]
fn reassemble(bencher: Bencher<'_, '_>, fragment: usize) {
    let bytes = message(11, 16384);
    let mut reassembly = Reassembly::new(MESSAGE_LIMIT);
    let mut hash = NoHash;
    let mut count = Count(0);
    let calls = Bench::new(bencher)
        .case(fragment)
        .bytes(bytes.len())
        .run(|| {
            let mut at = 0;
            while at < bytes.len() {
                let end = (at + fragment).min(bytes.len());
                if reassembly
                    .deliver(&mut hash, &mut count, black_box(&bytes), at, end)
                    .is_err()
                {
                    panic!("reassembly");
                }
                at = end;
            }
        });
    assert_eq!(
        count.0 as u64,
        16384 * calls,
        "every message was handed over"
    );
}

/// One record holding `messages` whole 100-octet messages, handed over in
/// place.
#[divan::bench(args = [100])]
fn whole(bencher: Bencher<'_, '_>, messages: usize) {
    let mut record = Vec::new();
    for _ in 0..messages {
        record.extend(message(8, 100));
    }
    let mut reassembly = Reassembly::new(MESSAGE_LIMIT);
    let mut hash = NoHash;
    let mut count = Count(0);
    let calls = Bench::new(bencher)
        .steady_state()
        .case(messages)
        .items(messages)
        .run(|| {
            if reassembly
                .deliver(&mut hash, &mut count, black_box(&record), 0, record.len())
                .is_err()
            {
                panic!("reassembly");
            }
        });
    assert_eq!(count.0 as u64, 100 * messages as u64 * calls);
}
