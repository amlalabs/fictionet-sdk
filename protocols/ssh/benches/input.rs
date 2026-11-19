//! SSH input: identification lines read whole and byte by byte, packets
//! opened and sealed in the initial epoch, and messages decoded, against
//! ssh-packet where it reads the same thing. One call reads, opens, seals
//! or decodes one line, packet or message.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_codec::parse::Span;
use fictionet_codec::{Fed, Layout};
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_proto_ssh::ident::{self, IdentError, IdentMode};
use fictionet_proto_ssh::packet::{self, Framing, NoMac};
use fictionet_proto_ssh::ssh::{Line, Lines, Message};
use ssh_packet::binrw::BinRead;
use std::{hint::black_box, io::Cursor};

fn main() {
    fictionet_bench_support::main();
}

fn frame(payload: &[u8]) -> Vec<u8> {
    let padding = 8 - ((payload.len() + 5) % 8) + 8;
    let length =
        u32::try_from(payload.len() + padding + 1).expect("benchmark packet length fits u32");
    let mut bytes = length.to_be_bytes().to_vec();
    bytes.push(u8::try_from(padding).expect("benchmark padding fits u8"));
    bytes.extend_from_slice(payload);
    bytes.resize(bytes.len() + padding, 0);
    bytes
}

/// Open one whole decrypted packet in the initial epoch (MAC "none").
fn packet(bytes: &[u8]) -> Option<Span> {
    packet::open(&Framing::INITIAL, &NoMac, 35000, 0, bytes, &[])
}

/// Seal one packet in place: payload at offset 5, padding pool after it.
fn seal(bytes: &mut [u8], payload_len: usize) -> Option<usize> {
    packet::seal(
        &Framing::INITIAL,
        &NoMac,
        35000,
        0,
        bytes,
        payload_len,
        &mut [],
    )
}

fn message(bytes: &[u8]) -> Option<Result<Fed<Message>, fictionet_proto_ssh::ssh::Error>> {
    let mut parser = Message::parser();
    parser.step(Time(0), &mut Piece::new(bytes));
    parser.next()
}

/// The old line reader on a whole identification line.
fn old_line(bytes: &[u8]) -> Option<Result<Fed<Line>, fictionet_proto_ssh::ssh::Error>> {
    let mut parser = Lines::new();
    parser.step(Time(0), &mut Piece::new(bytes));
    parser.next()
}

/// The old line reader fed one byte at a time.
fn old_line_bytes(bytes: &[u8]) -> Option<Result<Fed<Line>, fictionet_proto_ssh::ssh::Error>> {
    let mut parser = Lines::new();
    for byte in bytes {
        parser.step(Time(0), &mut Piece::new(std::slice::from_ref(byte)));
    }
    parser.next()
}

/// The identification reader on a whole line.
fn ident_whole(bytes: &[u8]) -> bool {
    ident::recv_client_ident(IdentMode::Strict, bytes, 0).is_ok()
}

/// The identification reader called after every byte, carrying how far it
/// has looked.
fn ident_bytes(bytes: &[u8]) -> bool {
    let mut scanned = 0;
    for end in 1..=bytes.len() {
        match ident::recv_client_ident(IdentMode::Strict, &bytes[..end], scanned) {
            Err(IdentError::Incomplete) => scanned = end,
            other => return other.is_ok(),
        }
    }
    false
}

/// Identification lines: a typical one, the longest allowed, and 4096
/// bytes with no LF within 255 bytes.
const LINES: [&str; 3] = ["typical", "longest", "no LF"];

/// A line, and whether it is a valid identification.
fn line(name: &str) -> (Vec<u8>, bool) {
    match name {
        "typical" => (
            b"SSH-2.0-OpenSSH_9.6p1 Ubuntu-3ubuntu13.5\r\n".to_vec(),
            true,
        ),
        "longest" => {
            let mut longest = b"SSH-2.0-".to_vec();
            longest.resize(253, b'a');
            longest.extend_from_slice(b"\r\n");
            (longest, true)
        }
        _ => {
            let mut flood = b"SSH-2.0-".to_vec();
            flood.resize(4096, b'a');
            (flood, false)
        }
    }
}

#[divan::bench(args = LINES)]
fn ident(bencher: Bencher<'_, '_>, name: &str) {
    let (bytes, valid) = line(name);
    assert_eq!(ident_whole(&bytes), valid);
    let mut wrong = 0u64;
    Bench::new(bencher)
        .steady_state()
        .case(name)
        .bytes(bytes.len())
        .run(|| {
            if ident_whole(black_box(&bytes)) != valid {
                wrong += 1;
            }
        });
    assert_eq!(wrong, 0);
}

#[divan::bench(args = LINES)]
fn ident_bytewise(bencher: Bencher<'_, '_>, name: &str) {
    let (bytes, valid) = line(name);
    assert_eq!(ident_bytes(&bytes), valid);
    let mut wrong = 0u64;
    Bench::new(bencher)
        .steady_state()
        .case(name)
        .bytes(bytes.len())
        .run(|| {
            if ident_bytes(black_box(&bytes)) != valid {
                wrong += 1;
            }
        });
    assert_eq!(wrong, 0);
}

/// Whether the old line reader gave a whole line.
const fn whole_line(read: Option<Result<Fed<Line>, fictionet_proto_ssh::ssh::Error>>) -> bool {
    matches!(read, Some(Ok(Fed::Last(_))))
}

#[divan::bench(args = LINES)]
fn current_line(bencher: Bencher<'_, '_>, name: &str) {
    let (bytes, valid) = line(name);
    assert_eq!(whole_line(old_line(&bytes)), valid);
    let mut wrong = 0u64;
    Bench::new(bencher)
        .steady_state()
        .case(name)
        .bytes(bytes.len())
        .run(|| {
            if whole_line(old_line(black_box(&bytes))) != valid {
                wrong += 1;
            }
        });
    assert_eq!(wrong, 0);
}

#[divan::bench(args = LINES)]
fn current_line_bytewise(bencher: Bencher<'_, '_>, name: &str) {
    let (bytes, valid) = line(name);
    assert_eq!(whole_line(old_line_bytes(&bytes)), valid);
    let mut wrong = 0u64;
    Bench::new(bencher)
        .steady_state()
        .case(name)
        .bytes(bytes.len())
        .run(|| {
            if whole_line(old_line_bytes(black_box(&bytes))) != valid {
                wrong += 1;
            }
        });
    assert_eq!(wrong, 0);
}

/// Messages: NEWKEYS, an IGNORE of 32760 opaque bytes, a DEBUG with 4096
/// bytes of text, a DEBUG of one byte, and a KEXINIT whose eight name lists
/// hold 1024 names each.
const MESSAGES: [&str; 5] = ["tiny", "huge opaque", "text", "small text", "many names"];

/// A message's payload, checked: this crate and ssh-packet both decode it.
fn payload(name: &str) -> Vec<u8> {
    let bytes = match name {
        "tiny" => vec![21],
        "huge opaque" => {
            let mut huge = vec![2];
            huge.extend_from_slice(&32760u32.to_be_bytes());
            huge.resize(32765, 0x55);
            huge
        }
        "text" => {
            let mut fields = vec![4, 1];
            fields.extend_from_slice(&4096u32.to_be_bytes());
            fields.resize(4102, b'a');
            fields.extend_from_slice(&2u32.to_be_bytes());
            fields.extend_from_slice(b"en");
            fields
        }
        "small text" => vec![4, 1, 0, 0, 0, 1, b'a', 0, 0, 0, 0],
        _ => {
            let mut names = Vec::new();
            for _ in 0..1023 {
                names.extend_from_slice(b"a,");
            }
            names.push(b'a');
            let mut kex = vec![20];
            kex.extend_from_slice(&[0; 16]);
            for _ in 0..8 {
                kex.extend_from_slice(
                    &(u32::try_from(names.len()).expect("benchmark names fit u32")).to_be_bytes(),
                );
                kex.extend_from_slice(&names);
            }
            kex.extend_from_slice(&[0; 13]);
            kex
        }
    };
    assert!(matches!(message(&bytes), Some(Ok(Fed::Last(_)))));
    assert!(reference(name)(&bytes));
    bytes
}

/// ssh-packet's reader for the message `name` names: whether it decodes.
fn reference(name: &str) -> fn(&[u8]) -> bool {
    use ssh_packet::trans::{Debug, Ignore, KexInit, NewKeys};
    match name {
        "tiny" => |b| NewKeys::read(&mut Cursor::new(b)).is_ok(),
        "huge opaque" => |b| Ignore::read(&mut Cursor::new(b)).is_ok(),
        "text" | "small text" => |b| Debug::read(&mut Cursor::new(b)).is_ok(),
        _ => |b| KexInit::read(&mut Cursor::new(b)).is_ok(),
    }
}

/// This crate's message decoder.
#[divan::bench(args = MESSAGES)]
fn current_decode(bencher: Bencher<'_, '_>, name: &str) {
    let payload = payload(name);
    let mut wrong = 0u64;
    Bench::new(bencher)
        .steady_state()
        .case(name)
        .bytes(payload.len())
        .run(|| {
            if !matches!(message(black_box(&payload)), Some(Ok(Fed::Last(_)))) {
                wrong += 1;
            }
        });
    assert_eq!(wrong, 0);
}

#[divan::bench(args = MESSAGES)]
fn ssh_packet_decode(bencher: Bencher<'_, '_>, name: &str) {
    let payload = payload(name);
    let decode = reference(name);
    let mut wrong = 0u64;
    Bench::new(bencher).case(name).bytes(payload.len()).run(|| {
        if !decode(black_box(&payload)) {
            wrong += 1;
        }
    });
    assert_eq!(wrong, 0);
}

/// The packets: the first three messages, framed.
const PACKETS: [&str; 3] = ["tiny", "huge opaque", "text"];

#[divan::bench(args = PACKETS)]
fn open(bencher: Bencher<'_, '_>, name: &str) {
    let payload = payload(name);
    let wire = frame(&payload);
    let span = packet(&wire).expect("the packet opens");
    assert_eq!(wire[span.start..span.end], payload);
    let mut wrong = 0u64;
    Bench::new(bencher)
        .steady_state()
        .case(name)
        .bytes(wire.len())
        .run(|| {
            if packet(black_box(&wire)) != Some(span) {
                wrong += 1;
            }
        });
    assert_eq!(wrong, 0);
}

#[divan::bench(args = PACKETS)]
fn seal_packet(bencher: Bencher<'_, '_>, name: &str) {
    let payload = payload(name);
    let mut room = vec![0u8; 5 + payload.len() + 255];
    room[5..5 + payload.len()].copy_from_slice(&payload);
    let total = seal(&mut room, payload.len()).expect("the payload fits");
    assert!(packet(&room[..total]).is_some());
    let mut buffer = room.clone();
    let mut wrong = 0u64;
    Bench::new(bencher)
        .steady_state()
        .case(name)
        .bytes(room.len())
        .run(|| {
            if seal(black_box(&mut buffer), black_box(payload.len())) != Some(total) {
                wrong += 1;
            }
        });
    assert_eq!(wrong, 0);
    assert!(packet(&buffer[..total]).is_some(), "the last seal opens");
}

/// Packets refused before any payload is read.
#[divan::bench(args = ["short header", "maximum length", "misaligned"])]
fn open_refused(bencher: Bencher<'_, '_>, name: &str) {
    let bytes: &[u8] = match name {
        "short header" => &[0, 0, 0],
        "maximum length" => &[255, 255, 255, 255, 4],
        _ => &[0, 0, 0, 13, 4],
    };
    assert!(packet(bytes).is_none());
    let mut wrong = 0u64;
    Bench::new(bencher)
        .steady_state()
        .case(name)
        .bytes(bytes.len())
        .run(|| {
            if packet(black_box(bytes)).is_some() {
                wrong += 1;
            }
        });
    assert_eq!(wrong, 0);
}
