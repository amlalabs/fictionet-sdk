use fictionet_codec::parse::Span;
use fictionet_codec::{Fed, Layout};
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_proto_ssh::ident::{self, IdentError, IdentMode};
use fictionet_proto_ssh::packet::{self, Framing, NoMac};
use fictionet_proto_ssh::ssh::{Line, Lines, Message};
use ssh_packet::binrw::BinRead;
use std::{hint::black_box, io::Cursor};

fn cpu_ns() -> u64 {
    std::fs::read_to_string("/proc/thread-self/schedstat")
        .expect("thread CPU accounting")
        .split_whitespace()
        .next()
        .expect("CPU time")
        .parse()
        .expect("nanoseconds")
}

fn measure<T>(name: &str, input: &[u8], iterations: usize, mut call: impl FnMut(&[u8]) -> T) {
    for _ in 0..1000 {
        black_box(call(black_box(input)));
    }
    let start = cpu_ns();
    let mut calls = 0usize;
    let elapsed = loop {
        for _ in 0..iterations {
            black_box(call(black_box(input)));
        }
        calls += iterations;
        let elapsed = cpu_ns() - start;
        if elapsed >= 50_000_000 {
            break elapsed;
        }
    };
    println!(
        "{name}: {} bytes, {calls} calls, {elapsed} CPU ns, {:.3} CPU ns/call",
        input.len(),
        elapsed as f64 / calls as f64
    );
}

fn frame(payload: &[u8]) -> Vec<u8> {
    let padding = 8 - ((payload.len() + 5) % 8) + 8;
    let length = (payload.len() + padding + 1) as u32;
    let mut bytes = length.to_be_bytes().to_vec();
    bytes.push(padding as u8);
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

fn main() {
    let typical = b"SSH-2.0-OpenSSH_9.6p1 Ubuntu-3ubuntu13.5\r\n";
    let mut longest = b"SSH-2.0-".to_vec();
    longest.resize(253, b'a');
    longest.extend_from_slice(b"\r\n");
    let mut flood = b"SSH-2.0-".to_vec();
    flood.resize(4096, b'a');
    for (name, line) in [
        ("typical", &typical[..]),
        ("longest", &longest[..]),
        ("no LF within 255 bytes", &flood[..]),
    ] {
        measure(&format!("ident {name}"), line, 200_000, ident_whole);
        measure(&format!("ident bytewise {name}"), line, 2_000, ident_bytes);
        measure(&format!("current line {name}"), line, 200_000, old_line);
        measure(
            &format!("current line bytewise {name}"),
            line,
            2_000,
            old_line_bytes,
        );
    }
    let tiny = [21];
    let mut huge = vec![2];
    huge.extend_from_slice(&32760u32.to_be_bytes());
    huge.resize(32765, 0x55);
    let mut fields = vec![4, 1];
    fields.extend_from_slice(&4096u32.to_be_bytes());
    fields.resize(4102, b'a');
    fields.extend_from_slice(&2u32.to_be_bytes());
    fields.extend_from_slice(b"en");
    assert!(ssh_packet::trans::NewKeys::read(&mut Cursor::new(&tiny)).is_ok());
    assert!(ssh_packet::trans::Ignore::read(&mut Cursor::new(&huge)).is_ok());
    assert!(ssh_packet::trans::Debug::read(&mut Cursor::new(&fields)).is_ok());

    for (name, payload) in [
        ("tiny", tiny.as_slice()),
        ("huge opaque", &huge),
        ("text", &fields),
    ] {
        let wire = frame(payload);
        let span = packet(&wire).expect("the packet opens");
        assert!(&wire[span.start..span.end] == payload);
        assert!(matches!(message(payload), Some(Ok(Fed::Last(_)))));
        measure(&format!("open {name}"), &wire, 2_000_000, packet);
        let mut room = vec![0u8; 5 + payload.len() + 255];
        room[5..5 + payload.len()].copy_from_slice(payload);
        let total = seal(&mut room, payload.len()).expect("the payload fits");
        assert!(packet(&room[..total]).is_some());
        let mut buffer = room.clone();
        measure(&format!("seal {name}"), &room, 2_000_000, |_| {
            seal(black_box(&mut buffer), black_box(payload.len()))
        });
        let decode_iterations = if payload.len() < 64 {
            2_000_000
        } else if name == "huge opaque" {
            500_000
        } else {
            1000
        };
        measure(
            &format!("current decode {name}"),
            payload,
            decode_iterations,
            message,
        );
    }
    measure("ssh-packet decode tiny", &tiny, 500_000, |b| {
        ssh_packet::trans::NewKeys::read(&mut Cursor::new(b))
    });
    measure("ssh-packet decode huge opaque", &huge, 500_000, |b| {
        ssh_packet::trans::Ignore::read(&mut Cursor::new(b))
    });
    measure("ssh-packet decode text", &fields, 500_000, |b| {
        ssh_packet::trans::Debug::read(&mut Cursor::new(b))
    });
    let small = [4, 1, 0, 0, 0, 1, b'a', 0, 0, 0, 0];
    assert!(matches!(message(&small), Some(Ok(Fed::Last(_)))));
    assert!(ssh_packet::trans::Debug::read(&mut Cursor::new(&small)).is_ok());
    measure("current decode small text", &small, 100_000, message);
    measure("ssh-packet decode small text", &small, 100_000, |b| {
        ssh_packet::trans::Debug::read(&mut Cursor::new(b))
    });
    let mut names = Vec::new();
    for _ in 0..1023 {
        names.extend_from_slice(b"a,");
    }
    names.push(b'a');
    let mut kex = vec![20];
    kex.extend_from_slice(&[0; 16]);
    for _ in 0..8 {
        kex.extend_from_slice(&(names.len() as u32).to_be_bytes());
        kex.extend_from_slice(&names);
    }
    kex.extend_from_slice(&[0; 13]);
    assert!(matches!(message(&kex), Some(Ok(Fed::Last(_)))));
    assert!(ssh_packet::trans::KexInit::read(&mut Cursor::new(&kex)).is_ok());
    measure("current decode many names", &kex, 100, message);
    measure("ssh-packet decode many names", &kex, 100, |b| {
        ssh_packet::trans::KexInit::read(&mut Cursor::new(b))
    });
    for (name, bytes) in [
        ("short header", &[0, 0, 0][..]),
        ("maximum length", &[255, 255, 255, 255, 4][..]),
        ("misaligned", &[0, 0, 0, 13, 4][..]),
    ] {
        assert!(packet(bytes).is_none());
        measure(&format!("open {name}"), bytes, 2_000_000, packet);
    }
}
