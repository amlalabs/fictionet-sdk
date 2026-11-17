//! Decoding DHCP messages and option areas: this crate, the crate as it was
//! before the rewrite (`baseline/dhcp.rs`, unchanged), and dhcproto, on the
//! same bytes. Thread CPU time; build with fat LTO and one codegen unit.

use dhcproto::{Decodable, Decoder};
use fictionet_codec::Layout;
use fictionet_codec::parse::{Borrowed, Bytewise, pull};
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_proto_dhcp::dhcp::{self, Area, Stop};
use std::hint::black_box;

#[allow(dead_code)]
#[path = "baseline/dhcp.rs"]
mod baseline;

fn cpu_ns() -> u64 {
    std::fs::read_to_string("/proc/thread-self/schedstat")
        .expect("thread CPU accounting")
        .split_whitespace()
        .next()
        .expect("scheduled CPU time")
        .parse()
        .expect("nanoseconds")
}

fn measure<T>(name: &str, bytes: usize, iterations: usize, mut call: impl FnMut() -> T) -> f64 {
    for _ in 0..1000 {
        black_box(call());
    }
    // The scheduler's account advances in ticks: measure at least 200 ms.
    let mut iterations = iterations;
    loop {
        let start = cpu_ns();
        for _ in 0..iterations {
            black_box(call());
        }
        let elapsed = cpu_ns() - start;
        if elapsed >= 200_000_000 {
            let per_call = elapsed as f64 / iterations as f64;
            println!("{name}: {bytes} bytes, {iterations} calls, {per_call:.3} CPU ns/call");
            return per_call;
        }
        iterations *= 2;
    }
}

fn baseline_read(bytes: &[u8]) -> baseline::Message {
    let mut parser = baseline::Message::parser();
    parser.step(Time(0), &mut Piece::new(bytes));
    fictionet_codec::Parse::end(&mut parser).expect("complete message");
    parser
        .next()
        .expect("message")
        .expect("valid input")
        .found()
}

fn fixture(options: &[u8], length: usize) -> Vec<u8> {
    let mut bytes = vec![0; 240];
    bytes[..4].copy_from_slice(&[1, 1, 6, 0]);
    bytes[4..8].copy_from_slice(&0x12345678u32.to_be_bytes());
    bytes[10] = 128;
    bytes[28..34].copy_from_slice(&[2, 0, 0, 0, 0, 1]);
    bytes[236..240].copy_from_slice(&[99, 130, 83, 99]);
    bytes.extend_from_slice(options);
    bytes.resize(length.max(bytes.len()), 0);
    bytes
}

/// The three codecs on one input, interleaved over five rounds; the least
/// time of each, since load on the machine only adds time.
fn compare<A, B, C>(
    name: &str,
    bytes: usize,
    iterations: usize,
    mut new: impl FnMut() -> A,
    mut before: impl FnMut() -> B,
    mut reference: impl FnMut() -> C,
) {
    let mut best = [f64::MAX; 3];
    for _ in 0..5 {
        best[0] = best[0].min(measure(
            &format!("{name}/fictionet"),
            bytes,
            iterations,
            &mut new,
        ));
        best[1] = best[1].min(measure(
            &format!("{name}/before"),
            bytes,
            iterations,
            &mut before,
        ));
        best[2] = best[2].min(measure(
            &format!("{name}/dhcproto"),
            bytes,
            iterations,
            &mut reference,
        ));
    }
    println!(
        "| {name} | {bytes} | {:.1} | {:.1} | {:.1} |",
        best[0], best[1], best[2]
    );
}

fn message_cost(name: &str, bytes: &[u8]) {
    let ours = dhcp::decode(bytes).expect("valid input");
    let old = baseline_read(bytes);
    let theirs = dhcproto::v4::Message::decode(&mut Decoder::new(bytes)).expect("reference input");
    assert_eq!(ours.header.xid, theirs.xid());
    assert_eq!(old.xid, theirs.xid());
    let iterations = if bytes.len() > 4096 { 10_000 } else { 200_000 };
    compare(
        name,
        bytes.len(),
        iterations,
        || dhcp::decode(black_box(bytes)),
        || baseline_read(black_box(bytes)),
        || dhcproto::v4::Message::decode(&mut Decoder::new(black_box(bytes))),
    );
}

fn scan(bytes: &[u8]) -> Area {
    let mut area = Area::START;
    let mut piece = Piece::new(Borrowed(bytes));
    let _ = pull(&mut area, Time(0), &mut piece);
    area
}

/// One option of `length` value octets: this crate scans it as an option
/// area ending in 'end'; the old crate and dhcproto read the option alone.
fn option_cost(length: u8) {
    let mut bytes = vec![224, length];
    bytes.extend((0..length).map(|n| n ^ 0x5a));
    bytes.push(255);
    assert_eq!(scan(&bytes).stop(), Stop::Ended);
    assert!(scan(&bytes).full());
    compare(
        &format!("option-{length}"),
        bytes.len(),
        1_000_000,
        || scan(black_box(&bytes)),
        || {
            let mut parser = baseline::OptionFragment::parser();
            parser.step(
                Time(0),
                &mut Piece::new(black_box(&bytes[..bytes.len() - 1])),
            );
            parser.next()
        },
        || dhcproto::v4::DhcpOption::decode(&mut Decoder::new(black_box(&bytes))),
    );
}

fn main() {
    println!("Linux thread CPU ns; build with fat LTO and one codegen unit");
    let discover = [
        53, 1, 1, 61, 7, 1, 2, 0, 0, 0, 0, 1, 55, 4, 1, 3, 6, 15, 57, 2, 5, 220, 255,
    ];
    message_cost("discover", &fixture(&discover, 300));
    message_cost("tiny", &fixture(&[53, 1, 1, 255], 244));
    message_cost("huge-padding", &fixture(&discover, 65_507));
    let mut small = vec![53, 1, 1];
    for code in 224..255 {
        small.extend([code, 1, 42]);
    }
    small.push(255);
    message_cost("many-small-options", &fixture(&small, 0));
    let mut opaque = vec![53, 1, 1];
    for code in 224..255 {
        opaque.extend([code, 255]);
        opaque.extend([42; 255]);
    }
    opaque.push(255);
    message_cost("large-opaque-options", &fixture(&opaque, 0));
    let mut fragments = vec![53, 1, 1];
    for _ in 0..1000 {
        fragments.extend([224, 1, 42]);
    }
    fragments.push(255);
    message_cost("split-option", &fixture(&fragments, 0));
    let mut maximum_opaque = vec![53, 1, 1];
    for _ in 0..253 {
        maximum_opaque.extend([224, 255]);
        maximum_opaque.extend([42; 255]);
    }
    maximum_opaque.extend([224, 240]);
    maximum_opaque.extend([42; 240]);
    maximum_opaque.push(255);
    message_cost("maximum-opaque", &fixture(&maximum_opaque, 65_507));
    let mut maximum_fragments = vec![53, 1, 1];
    for _ in 0..21_754 {
        maximum_fragments.extend([224, 1, 42]);
    }
    maximum_fragments.push(255);
    message_cost(
        "maximum-fragmentation",
        &fixture(&maximum_fragments, 65_507),
    );
    let mut empty_fragments = vec![53, 1, 1];
    for _ in 0..32_631 {
        empty_fragments.extend([224, 0]);
    }
    empty_fragments.push(255);
    message_cost(
        "maximum-empty-fragments",
        &fixture(&empty_fragments, 65_507),
    );
    let mut pads = vec![53, 1, 1];
    pads.resize(65_266, 0);
    pads.push(255);
    message_cost("maximum-pads-before-end", &fixture(&pads, 65_507));
    for length in [0, 4, 64, 255] {
        option_cost(length);
    }
}
