//! Decoding DHCP messages and option areas: this crate, the crate as it was
//! before the rewrite (`baseline/dhcp.rs`), and dhcproto, on the
//! same bytes. One call is one message, or one option.

use dhcproto::{Decodable, Decoder};
use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_codec::Layout;
use fictionet_codec::parse::{Borrowed, Bytewise, pull};
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_proto_dhcp::dhcp::{self, Area, Stop};
use std::hint::black_box;

#[allow(dead_code)]
#[path = "baseline/dhcp.rs"]
mod baseline;

fn main() {
    fictionet_bench_support::main();
}

/// The message cases: a DISCOVER, the smallest message, a DISCOVER padded
/// to the largest UDP payload, many small options, large opaque options, a
/// long option split in a thousand fragments, and the largest messages
/// made of opaque options, fragments, empty fragments or pads.
const MESSAGES: &[&str] = &[
    "discover",
    "tiny",
    "huge-padding",
    "many-small-options",
    "large-opaque-options",
    "split-option",
    "maximum-opaque",
    "maximum-fragmentation",
    "maximum-empty-fragments",
    "maximum-pads-before-end",
];

/// Option value lengths.
const OPTIONS: &[u8] = &[0, 4, 64, 255];

fn fixture(options: &[u8], length: usize) -> Vec<u8> {
    let mut bytes = vec![0; 240];
    bytes[..4].copy_from_slice(&[1, 1, 6, 0]);
    bytes[4..8].copy_from_slice(&0x1234_5678u32.to_be_bytes());
    bytes[10] = 128;
    bytes[28..34].copy_from_slice(&[2, 0, 0, 0, 0, 1]);
    bytes[236..240].copy_from_slice(&[99, 130, 83, 99]);
    bytes.extend_from_slice(options);
    bytes.resize(length.max(bytes.len()), 0);
    bytes
}

/// The message named `case`, checked once: all three codecs read it and
/// agree on its transaction ID.
fn message(case: &str) -> Vec<u8> {
    let discover = [
        53, 1, 1, 61, 7, 1, 2, 0, 0, 0, 0, 1, 55, 4, 1, 3, 6, 15, 57, 2, 5, 220, 255,
    ];
    let mut options = vec![53, 1, 1];
    let bytes = match case {
        "discover" => fixture(&discover, 300),
        "tiny" => fixture(&[53, 1, 1, 255], 244),
        "huge-padding" => fixture(&discover, 65_507),
        "many-small-options" => {
            for code in 224..255 {
                options.extend([code, 1, 42]);
            }
            options.push(255);
            fixture(&options, 0)
        }
        "large-opaque-options" => {
            for code in 224..255 {
                options.extend([code, 255]);
                options.extend([42; 255]);
            }
            options.push(255);
            fixture(&options, 0)
        }
        "split-option" => {
            for _ in 0..1000 {
                options.extend([224, 1, 42]);
            }
            options.push(255);
            fixture(&options, 0)
        }
        "maximum-opaque" => {
            for _ in 0..253 {
                options.extend([224, 255]);
                options.extend([42; 255]);
            }
            options.extend([224, 240]);
            options.extend([42; 240]);
            options.push(255);
            fixture(&options, 65_507)
        }
        "maximum-fragmentation" => {
            for _ in 0..21_754 {
                options.extend([224, 1, 42]);
            }
            options.push(255);
            fixture(&options, 65_507)
        }
        "maximum-empty-fragments" => {
            for _ in 0..32_631 {
                options.extend([224, 0]);
            }
            options.push(255);
            fixture(&options, 65_507)
        }
        "maximum-pads-before-end" => {
            options.resize(65_266, 0);
            options.push(255);
            fixture(&options, 65_507)
        }
        _ => panic!("no message {case}"),
    };
    let ours = dhcp::decode(&bytes).expect("valid input");
    let old = baseline_read(&bytes);
    let theirs = dhcproto::v4::Message::decode(&mut Decoder::new(&bytes)).expect("reference input");
    assert_eq!(ours.header.xid, theirs.xid());
    assert_eq!(old.xid, theirs.xid());
    bytes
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

#[divan::bench(args = MESSAGES)]
fn message_fictionet(bencher: Bencher<'_, '_>, case: &str) {
    let bytes = message(case);
    let mut read = 0u64;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(case)
        .bytes(bytes.len())
        .run(|| {
            if black_box(dhcp::decode(black_box(&bytes))).is_ok() {
                read += 1;
            }
        });
    assert_eq!(read, calls, "every message was read");
}

/// The crate before the rewrite; it panics on a message it cannot read.
#[divan::bench(args = MESSAGES)]
fn message_before(bencher: Bencher<'_, '_>, case: &str) {
    let bytes = message(case);
    Bench::new(bencher)
        .case(case)
        .bytes(bytes.len())
        .run(|| baseline_read(black_box(&bytes)));
}

#[divan::bench(args = MESSAGES)]
fn message_dhcproto(bencher: Bencher<'_, '_>, case: &str) {
    let bytes = message(case);
    let mut read = 0u64;
    let calls = Bench::new(bencher).case(case).bytes(bytes.len()).run(|| {
        let decoded = dhcproto::v4::Message::decode(&mut Decoder::new(black_box(&bytes)));
        if black_box(decoded).is_ok() {
            read += 1;
        }
    });
    assert_eq!(read, calls, "every message was read");
}

/// One option of `length` value octets, then 'end'.
fn option(length: u8) -> Vec<u8> {
    let mut bytes = vec![224, length];
    bytes.extend((0..length).map(|n| n ^ 0x5a));
    bytes.push(255);
    bytes
}

fn scan(bytes: &[u8]) -> Area {
    let mut area = Area::START;
    let mut piece = Piece::new(Borrowed(bytes));
    let _ = pull(&mut area, Time(0), &mut piece);
    area
}

/// This crate scans the option as an option area ending in 'end'.
#[divan::bench(args = OPTIONS)]
fn option_fictionet(bencher: Bencher<'_, '_>, length: u8) {
    let bytes = option(length);
    assert_eq!(scan(&bytes).stop(), Stop::Ended);
    assert!(scan(&bytes).full());
    let mut ended = 0u64;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(length)
        .bytes(bytes.len())
        .run(|| {
            if black_box(scan(black_box(&bytes))).stop() == Stop::Ended {
                ended += 1;
            }
        });
    assert_eq!(ended, calls, "every scan reached 'end'");
}

/// The old crate reads the option alone.
#[divan::bench(args = OPTIONS)]
fn option_before(bencher: Bencher<'_, '_>, length: u8) {
    let bytes = option(length);
    let fragment = &bytes[..bytes.len() - 1];
    let read = |fragment: &[u8]| {
        let mut parser = baseline::OptionFragment::parser();
        parser.step(Time(0), &mut Piece::new(fragment));
        parser.next()
    };
    assert!(matches!(read(fragment), Some(Ok(_))));
    let mut found = 0u64;
    let calls = Bench::new(bencher).case(length).bytes(bytes.len()).run(|| {
        if matches!(black_box(read(black_box(fragment))), Some(Ok(_))) {
            found += 1;
        }
    });
    assert_eq!(found, calls, "every option was read");
}

/// dhcproto reads the option alone.
#[divan::bench(args = OPTIONS)]
fn option_dhcproto(bencher: Bencher<'_, '_>, length: u8) {
    let bytes = option(length);
    assert!(dhcproto::v4::DhcpOption::decode(&mut Decoder::new(&bytes)).is_ok());
    let mut found = 0u64;
    let calls = Bench::new(bencher).case(length).bytes(bytes.len()).run(|| {
        let decoded = dhcproto::v4::DhcpOption::decode(&mut Decoder::new(black_box(&bytes)));
        if black_box(decoded).is_ok() {
            found += 1;
        }
    });
    assert_eq!(found, calls, "every option was read");
}
