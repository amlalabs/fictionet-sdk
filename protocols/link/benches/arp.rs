//! ARP, Ethernet and Neighbor Discovery decoding and encoding on normal,
//! maximal and malformed inputs. One call is one decode or one encode.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_codec::Emit;
use fictionet_codec::Parse;
use fictionet_codec::parse::Borrowed;
use fictionet_codec::{SM, Source};
use fictionet_core::{Piece, Time};
use fictionet_proto_link::{arp, ethernet, ndp};
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
}

/// ARP packets: a normal request, empty, cut short, with address lengths
/// that run past the end, the largest the lengths allow, and a request in
/// 16 MiB of padding.
#[divan::bench(args = ["normal", "empty", "short", "truncated", "maximum", "padded"])]
fn arp_decode(bencher: Bencher, case: &str) {
    let mut bytes = vec![0; 60];
    bytes[..8].copy_from_slice(&[0, 1, 8, 0, 6, 4, 0, 1]);
    match case {
        "normal" => {}
        "empty" => bytes.clear(),
        "short" => bytes.truncate(7),
        "truncated" => {
            bytes[4] = 255;
            bytes[5] = 255;
        }
        "maximum" => {
            bytes.resize(1028, 0);
            bytes[4] = 255;
            bytes[5] = 255;
        }
        _ => bytes.resize(16 * 1024 * 1024, 255),
    }
    let valid = arp::decode(&bytes).is_ok();
    match case {
        "normal" | "maximum" | "padded" => assert!(valid, "{case} decodes"),
        _ => assert!(!valid, "{case} is refused"),
    }
    let mut agreed = 0u64;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(case)
        .bytes(bytes.len())
        .run(|| {
            if black_box(arp::decode(black_box(&bytes))).is_ok() == valid {
                agreed += 1;
            }
        });
    assert_eq!(agreed, calls, "every decode gave the same answer");
}

/// ARP packets with 6- and 4-octet addresses, the largest addresses, and
/// a protocol address too long to encode.
#[divan::bench(args = ["normal", "maximum", "invalid"])]
fn arp_encode(bencher: Bencher, case: &str) {
    let hardware = [17; 255];
    let protocol = [23; 256];
    let (hardware_len, protocol_len) = match case {
        "normal" => (6, 4),
        "maximum" => (255, 255),
        _ => (255, 256),
    };
    let request = arp::Request {
        hardware: 1,
        protocol: 0x0800,
        operation: 3,
        sender_hardware: &hardware[..hardware_len],
        sender_protocol: &protocol[..protocol_len],
        target_hardware: &hardware[..hardware_len],
        target_protocol: &protocol[..protocol_len],
    };
    let mut bytes = [0; 1028];
    let length = 8 + 2 * hardware_len + 2 * protocol_len;
    let expected = if case == "invalid" {
        assert!(arp::encode(&request).is_none());
        0
    } else {
        let mut emitter = arp::encode(&request).expect("valid lengths");
        assert_eq!(emitter.emit(&mut bytes), (length, true));
        assert!(arp::decode(&bytes[..length]).is_ok(), "it decodes back");
        length
    };
    let mut written = 0usize;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(case)
        .bytes(length)
        .run(|| {
            if let Some(mut emitter) = arp::encode(black_box(&request)) {
                written += black_box(emitter.emit(black_box(&mut bytes))).0;
            }
        });
    assert_eq!(written, calls as usize * expected);
}

/// Ethernet frames: typed, LLC, tagged, empty, an undefined length or
/// type, a length that disagrees with the frame, a reserved VLAN ID, the
/// largest frame, and 16 MiB.
#[divan::bench(args = [
    "typed", "llc", "tagged", "empty", "undefined", "mismatch", "reserved", "maximum",
    "oversized",
])]
fn eth_decode(bencher: Bencher, case: &str) {
    let mut bytes = vec![0; 60];
    bytes[6] = 1;
    bytes[12..14].copy_from_slice(&0x800u16.to_be_bytes());
    match case {
        "typed" => {}
        "llc" => bytes[12..14].copy_from_slice(&28u16.to_be_bytes()),
        "tagged" => bytes[12..18].copy_from_slice(&[0x81, 0, 0xff, 0xfe, 8, 0]),
        "empty" => bytes.clear(),
        "undefined" => bytes[12..14].copy_from_slice(&1501u16.to_be_bytes()),
        "mismatch" => bytes[12..14].copy_from_slice(&1500u16.to_be_bytes()),
        "reserved" => bytes[12..18].copy_from_slice(&[0x81, 0, 0xff, 0xff, 8, 0]),
        "maximum" => bytes.resize(1996, 17),
        _ => bytes.resize(16 * 1024 * 1024, 17),
    }
    let valid = ethernet::decode(&bytes).is_ok();
    match case {
        "typed" | "llc" | "tagged" | "maximum" => assert!(valid, "{case} decodes"),
        _ => assert!(!valid, "{case} is refused"),
    }
    let mut agreed = 0u64;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(case)
        .bytes(bytes.len())
        .run(|| {
            if black_box(ethernet::decode(black_box(&bytes))).is_ok() == valid {
                agreed += 1;
            }
        });
    assert_eq!(agreed, calls, "every decode gave the same answer");
}

/// Ethernet frames around 28 octets of data, tagged, around the most data
/// a frame holds, and from a group source address, which is refused.
#[divan::bench(args = ["normal", "tagged", "maximum", "invalid"])]
fn eth_encode(bencher: Bencher, case: &str) {
    let data = [17; 1982];
    let mut request = ethernet::Request {
        destination: [255; 6],
        source: [2; 6],
        tag: None,
        body: ethernet::Client::Typed(0x800),
        data: &data[..28],
    };
    match case {
        "tagged" => request.tag = Some(0xfffe),
        "maximum" => request.data = &data,
        "invalid" => request.source[0] = 1,
        _ => {}
    }
    let mut out = [0; 1996];
    let expected = match ethernet::encode(&request) {
        Some(mut emitter) => {
            assert_ne!(case, "invalid", "a group source is refused");
            let (length, done) = emitter.emit(&mut out);
            assert!(done);
            assert!(ethernet::decode(&out[..length]).is_ok(), "it decodes back");
            length
        }
        None => {
            assert_eq!(case, "invalid");
            0
        }
    };
    let mut written = 0usize;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(case)
        .bytes(request.data.len())
        .run(|| {
            if let Some(mut emitter) = ethernet::encode(black_box(&request)) {
                written += black_box(emitter.emit(black_box(&mut out))).0;
            }
        });
    assert_eq!(written, calls as usize * expected);
}

struct BenchReceiver {
    target: u128,
}

impl ndp::ReceiverView for BenchReceiver {
    fn role(&self) -> ndp::Role {
        ndp::Role::Host
    }
    fn valid(&self, target: u128) -> bool {
        target == self.target
    }
    fn proxied(&self, _: u128) -> bool {
        false
    }
    fn tentative(&self, _: u128) -> bool {
        false
    }
    fn first_hop(&self, _: u128) -> Option<u128> {
        None
    }
    fn configured_mtu(&self) -> Option<u32> {
        None
    }
}

const ENVELOPE: ndp::Envelope = ndp::Envelope {
    source: 0xfe80_0000_0000_0000_0000_0000_0000_0001,
    destination: ndp::ALL_NODES,
    hop_limit: ndp::HOP_LIMIT,
    extension_length: 0,
    security_overhead: 0,
    checksum_destination: None,
};

const HEADER: ndp::Header = ndp::Header::NeighborSolicitation {
    target: ENVELOPE.source,
};

/// A Neighbor Solicitation and its options: two short options, 32 options
/// of the largest length, a zero option length, or the long options cut by
/// one octet. Gives the options and the encoded message.
fn solicitation(case: &str) -> (Vec<u8>, Vec<u8>) {
    let long = case == "maximum" || case == "truncated";
    let mut options = vec![1, 1, 2, 1, 2, 3, 4, 5];
    if long {
        options.clear();
        for _ in 0..32 {
            options.extend([255, 255]);
            options.resize(options.len() + 2038, 0);
        }
    }
    let mut bytes = vec![0; 24 + options.len()];
    let mut emitter = ndp::PutMessage::new(ENVELOPE, HEADER, &options).expect("valid message");
    assert_eq!(emitter.emit(&mut bytes), (bytes.len(), true));
    if case == "zero" {
        options[1] = 0;
        bytes[25] = 0;
    }
    if case == "truncated" {
        options.pop();
        bytes.pop();
    }
    (options, bytes)
}

/// Reads one message; gives whether the reader refused it.
fn nd_read(bytes: &[u8]) -> bool {
    let mut parser = ndp::Message::receiving(
        ENVELOPE,
        BenchReceiver {
            target: ENVELOPE.source,
        },
    )
    .expect("hop limit");
    let mut piece = Piece::new(Borrowed(black_box(bytes)));
    loop {
        parser.step(Time(0), &mut piece);
        if let Some(out) = parser.next()
            && black_box(out).is_err()
        {
            return true;
        }
        if piece.is_empty() {
            return black_box(parser.end()).is_err();
        }
    }
}

#[divan::bench(args = ["normal", "maximum", "zero", "truncated"])]
fn nd_decode(bencher: Bencher, case: &str) {
    let (_, bytes) = solicitation(case);
    let refused = nd_read(&bytes);
    assert_eq!(refused, case == "zero" || case == "truncated", "{case}");
    let mut agreed = 0u64;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(case)
        .bytes(bytes.len())
        .run(|| {
            if nd_read(&bytes) == refused {
                agreed += 1;
            }
        });
    assert_eq!(agreed, calls, "every read gave the same answer");
}

#[divan::bench(args = ["normal", "maximum", "zero", "truncated"])]
fn nd_encode(bencher: Bencher, case: &str) {
    let (options, mut bytes) = solicitation(case);
    let expected = match ndp::PutMessage::new(ENVELOPE, HEADER, &options) {
        Ok(mut emitter) => emitter.emit(&mut bytes).0,
        Err(_) => 0,
    };
    if case == "normal" || case == "maximum" {
        assert_eq!(expected, bytes.len(), "the whole message is written");
    }
    let mut written = 0usize;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(case)
        .bytes(bytes.len())
        .run(|| {
            if let Ok(mut emitter) = ndp::PutMessage::new(ENVELOPE, HEADER, black_box(&options)) {
                written += black_box(emitter.emit(black_box(&mut bytes))).0;
            }
        });
    assert_eq!(written, calls as usize * expected);
}
