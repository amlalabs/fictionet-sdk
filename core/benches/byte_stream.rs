use fictionet_core::byte_stream::{
    Choice, Credit, EmptyEndStream, OnConflict, OnOverflow, ReceiveBuffer,
};
use std::hint::black_box;

const N: usize = 65_536;
const WORDS: usize = N / 64;
const SEGMENT: usize = 1_460;
const ROUNDS: u64 = 200_000;

const KEEP: Choice = Choice {
    conflict: OnConflict::KeepFirst,
    overflow: OnOverflow::Trim,
};
const STRICT: Choice = Choice {
    conflict: OnConflict::Refuse,
    overflow: OnOverflow::Refuse,
};

/// Reads everything readable, as a socket reader would, and returns how many
/// bytes it saw.
fn drain(buffer: &mut ReceiveBuffer<N, WORDS>) -> u64 {
    let (a, b) = buffer.readable(u64::MAX);
    let seen = black_box(a.len() + b.len()) as u64;
    buffer.skip(seen);
    seen
}

/// TCP-like traffic: full segments, every eighth pair swapped, the reader
/// draining after each segment. Every byte goes in once.
fn normal() -> u64 {
    let data = [7u8; SEGMENT];
    let mut buffer: Box<ReceiveBuffer<N, WORDS>> = Box::new(ReceiveBuffer::new(0));
    let mut taken = 0;
    let mut i = 0;
    while i < ROUNDS {
        let (first, second) = if i % 8 == 0 { (i + 1, i) } else { (i, i + 1) };
        let _ = black_box(buffer.insert(KEEP, first * SEGMENT as u64, &data));
        taken += drain(&mut buffer);
        let _ = black_box(buffer.insert(KEEP, second * SEGMENT as u64, &data));
        taken += drain(&mut buffer);
        i += 2;
    }
    taken
}

/// A peer that makes every byte cost the most: one-byte segments sent back to
/// front across the whole window (each held out of order until the first
/// arrives, then the frontier crosses all of them), segments repeating the
/// whole window under the conflict check, and segments far outside it.
fn hostile() -> u64 {
    let window = [9u8; N];
    let mut buffer: Box<ReceiveBuffer<N, WORDS>> = Box::new(ReceiveBuffer::new(0));
    let mut taken = 0;
    let rounds = ROUNDS * SEGMENT as u64 / N as u64 / 3;
    let mut r = 0;
    while r < rounds {
        let base = buffer.frontier();
        let mut j = N as u64;
        while j > 0 {
            j -= 1;
            let _ = black_box(buffer.insert(STRICT, base + j, &window[..1]));
        }
        let _ = black_box(buffer.insert(STRICT, base, &window));
        let _ = black_box(buffer.insert(STRICT, u64::MAX - 10, &window));
        taken += drain(&mut buffer);
        let base = buffer.frontier();
        let _ = black_box(buffer.insert(STRICT, base, &window));
        let _ = black_box(buffer.insert(STRICT, base, &window));
        taken += drain(&mut buffer);
        r += 1;
    }
    taken
}

/// A peer resending data the buffer holds, under the conflict check: the
/// window filled once, then sent again whole, as QUIC retransmissions are.
fn retransmit() -> u64 {
    let window = [5u8; N];
    let mut buffer: Box<ReceiveBuffer<N, WORDS>> = Box::new(ReceiveBuffer::new(0));
    let _ = black_box(buffer.insert(STRICT, 0, &window[..N - 1]));
    let mut checked = 0;
    let rounds = ROUNDS * SEGMENT as u64 / N as u64;
    let mut r = 0;
    while r < rounds {
        let _ = black_box(buffer.insert(STRICT, 0, &window[..N - 1]));
        checked += (N - 1) as u64;
        r += 1;
    }
    checked
}

/// HTTP/2-style flow control: charge each frame against a stream and the
/// connection, refill with WINDOW_UPDATE, check what may be sent.
fn credit() -> u64 {
    let mut conn = Credit::new(65_535);
    let mut stream = Credit::new(65_535);
    let mut sent = 0u64;
    let mut i = 0;
    while i < 20_000_000u64 {
        let n = black_box(1 + (i % 16_384));
        let held = stream.awaits_positive(false, false);
        if stream.may_send(EmptyEndStream::Blocked, held, n, false) & conn.allows(n) {
            stream = stream.charge(n).unwrap_or(stream);
            conn = conn.charge(n).unwrap_or(conn);
            sent += n;
        } else {
            stream = stream.grant(n, 2_147_483_647).unwrap_or(stream);
            conn = conn.grant(n, 2_147_483_647).unwrap_or(conn);
        }
        black_box(stream.exceeded_by(n, false));
        i += 1;
    }
    sent
}

fn main() {
    match std::env::args().nth(1).as_deref() {
        Some("normal") => println!("{}", normal()),
        Some("hostile") => println!("{}", hostile()),
        Some("retransmit") => println!("{}", retransmit()),
        Some("credit") => println!("{}", credit()),
        _ => println!("{} {} {} {}", normal(), hostile(), retransmit(), credit()),
    }
}
