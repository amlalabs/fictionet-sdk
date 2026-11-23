//! What reading HTTP/3 frames costs, paired with quiche 0.30's frame
//! reader on the same octets.
//!
//! Each call reads 64 frames from one buffer, one after another, and
//! gives a sum of what it read (identifiers, setting values, payload
//! lengths); the sums of both readers are checked equal before timing.
//!
//! - `control`: SETTINGS with four entries (one reserved), GOAWAY,
//!   `MAX_PUSH_ID` and `CANCEL_PUSH`, sixteen times;
//! - `headers`: HEADERS frames with 64-octet field sections;
//! - `data`: DATA frames of 1200 octets.
//!
//! quiche reads a frame's type and length on its stream and hands the
//! payload to `Frame::from_bytes`, which copies HEADERS and DATA payloads
//! into a `Vec`; its side here reads the two integers as its stream code
//! does and then calls `from_bytes`. Ours gives spans into the buffer.

use std::hint::black_box;

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_codec::Parse;
use fictionet_codec::{SM, Source};
use fictionet_core::{Piece, Time};
use fictionet_proto_http3::http3::{Frame, Payload, ReadFrame};

fn main() {
    fictionet_bench_support::main();
}

const FRAMES: usize = 64;

fn varint(value: u64, out: &mut Vec<u8>) {
    let (width, tag) = match value {
        0..0x40 => (1, 0x00),
        0x40..0x4000 => (2, 0x40),
        0x4000..0x4000_0000 => (4, 0x80),
        _ => (8, 0xc0),
    };
    let octets = value.to_be_bytes();
    let start = out.len();
    out.extend_from_slice(&octets[8 - width..]);
    out[start] |= tag;
}

fn frame(kind: u64, payload: &[u8], out: &mut Vec<u8>) {
    varint(kind, out);
    varint(payload.len() as u64, out);
    out.extend_from_slice(payload);
}

fn workload(name: &str) -> Vec<u8> {
    let mut out = Vec::new();
    match name {
        "control" => {
            for round in 0..FRAMES as u64 / 4 {
                let mut settings = Vec::new();
                for (id, value) in [(6, 16384), (1, 4096), (7, 100), (0x21 + 0x1f * round, 0)] {
                    varint(id, &mut settings);
                    varint(value, &mut settings);
                }
                frame(4, &settings, &mut out);
                for kind in [7, 0x0d, 3] {
                    let mut id = Vec::new();
                    varint(4 * round + 1000, &mut id);
                    frame(kind, &id, &mut out);
                }
            }
        }
        "headers" => {
            let section: Vec<u8> = (0..64u8).map(|octet| octet ^ 0x5a).collect();
            for _ in 0..FRAMES {
                frame(1, &section, &mut out);
            }
        }
        "data" => {
            let body = vec![0x61; 1200];
            for _ in 0..FRAMES {
                frame(0, &body, &mut out);
            }
        }
        _ => unreachable!(),
    }
    out
}

/// What a frame contributes to the sum: identifiers and values, or the
/// payload length.
fn worth(found: &Frame, wire: &[u8]) -> u64 {
    match found.payload {
        Payload::Data(span) | Payload::Headers(span) | Payload::Unknown(span) => span.len() as u64,
        Payload::CancelPush(id) | Payload::Goaway(id) | Payload::MaxPushId(id) => id.value,
        Payload::Settings(settings) => settings
            .entries
            .items(wire)
            .map(|entry| entry.id.value + entry.value.value)
            .sum(),
        Payload::PushPromise(promise) => promise.push_id.value,
        Payload::PriorityUpdateRequest(update) | Payload::PriorityUpdatePush(update) => {
            update.element.value
        }
    }
}

/// Reads every frame of `wire` with one reader, reset between frames.
fn ours_read(parser: &mut ReadFrame, wire: &[u8]) -> (u64, u64) {
    let mut at = 0;
    let mut frames = 0;
    let mut sum = 0;
    while at < wire.len() {
        parser.reset();
        let rest = &wire[at..];
        let mut piece = Piece::new(rest);
        parser.step(Time(0), &mut piece);
        let found = parser
            .next()
            .expect("a whole frame")
            .expect("a valid frame");
        let found = found.found();
        sum += worth(&found, rest);
        frames += 1;
        at += piece.start();
    }
    (frames, sum)
}

/// A QUIC variable-length integer at `at`, as quiche's stream code reads
/// one with `octets`.
fn get_varint(wire: &[u8], at: &mut usize) -> u64 {
    let first = wire[*at];
    let width = 1 << (first >> 6);
    let mut value = u64::from(first & 0x3f);
    for octet in &wire[*at + 1..*at + width] {
        value = value << 8 | u64::from(*octet);
    }
    *at += width;
    value
}

fn quiche_read(wire: &[u8]) -> (u64, u64) {
    use quiche::h3::frame::Frame as Quiche;
    let mut at = 0;
    let mut frames = 0;
    let mut sum = 0;
    while at < wire.len() {
        let kind = get_varint(wire, &mut at);
        let length = get_varint(wire, &mut at);
        let end = at + usize::try_from(length).expect("a length that fits");
        let found = Quiche::from_bytes(kind, length, &wire[at..end]).expect("a valid frame");
        sum += match found {
            Quiche::Data { payload } => payload.len() as u64,
            Quiche::Headers { header_block } => header_block.len() as u64,
            Quiche::CancelPush { push_id } | Quiche::MaxPushId { push_id } => push_id,
            Quiche::GoAway { id } => id,
            // `raw` holds every entry in wire order.
            Quiche::Settings { raw, .. } => raw
                .expect("entries")
                .iter()
                .map(|(id, value)| id + value)
                .sum(),
            other => panic!("{other:?}"),
        };
        frames += 1;
        at = end;
    }
    (frames, sum)
}

const WORKLOADS: [&str; 3] = ["control", "headers", "data"];

#[divan::bench(args = WORKLOADS)]
fn ours(bencher: Bencher<'_, '_>, name: &str) {
    let wire = workload(name);
    let mut parser = Frame::parser();
    let want = quiche_read(&wire);
    assert_eq!(ours_read(&mut parser, &wire), want, "{name}");
    assert_eq!(want.0, FRAMES as u64);
    let mut sum = 0;
    let calls = Bench::new(bencher)
        .case(name)
        .items(FRAMES)
        .bytes(wire.len())
        .run(|| sum += ours_read(&mut parser, black_box(&wire)).1);
    assert_eq!(sum, want.1 * calls);
}

#[divan::bench(args = WORKLOADS)]
fn quiche(bencher: Bencher<'_, '_>, name: &str) {
    let wire = workload(name);
    let want = quiche_read(&wire);
    let mut sum = 0;
    let calls = Bench::new(bencher)
        .case(name)
        .items(FRAMES)
        .bytes(wire.len())
        .run(|| sum += quiche_read(black_box(&wire)).1);
    assert_eq!(sum, want.1 * calls);
}
