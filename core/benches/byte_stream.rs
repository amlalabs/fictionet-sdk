//! A 64 KiB receive buffer under TCP-like, hostile and retransmitted
//! traffic, and HTTP/2-style flow control. The buffer lasts across calls,
//! as a connection's does.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_core::byte_stream::{
    Choice, Credit, EmptyEndStream, OnConflict, OnOverflow, ReceiveBuffer,
};
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
}

const N: usize = 65_536;
const WORDS: usize = N / 64;
const SEGMENT: usize = 1_460;

type Buffer = ReceiveBuffer<N, WORDS>;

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
fn drain(buffer: &mut Buffer) -> u64 {
    let (a, b) = buffer.readable(u64::MAX);
    let seen = black_box(a.len() + b.len()) as u64;
    buffer.skip(seen);
    seen
}

/// TCP-like traffic: one call is two full segments, the pair swapped every
/// fourth call, the reader draining after each segment.
#[divan::bench]
fn normal(bencher: Bencher<'_, '_>) {
    let data = [7u8; SEGMENT];
    let mut buffer: Box<Buffer> = Box::new(ReceiveBuffer::new(0));
    let mut taken = 0;
    let mut i = 0u64;
    let calls = Bench::new(bencher)
        .steady_state()
        .bytes(2 * SEGMENT)
        .run(|| {
            let (first, second) = if i.is_multiple_of(8) {
                (i + 1, i)
            } else {
                (i, i + 1)
            };
            let _ = black_box(buffer.insert(KEEP, first * SEGMENT as u64, &data));
            taken += drain(&mut buffer);
            let _ = black_box(buffer.insert(KEEP, second * SEGMENT as u64, &data));
            taken += drain(&mut buffer);
            i += 2;
        });
    assert_eq!(taken, calls * 2 * SEGMENT as u64, "every byte was read");
}

/// A peer that makes every byte cost the most. One call: one-byte segments
/// sent back to front across the whole window (each held out of order
/// until the first arrives, then the frontier crosses all of them), the
/// window repeated under the conflict check, a segment far outside it, then
/// a fresh window sent twice.
#[divan::bench]
fn hostile(bencher: Bencher<'_, '_>) {
    let window = vec![9u8; N];
    let mut buffer: Box<Buffer> = Box::new(ReceiveBuffer::new(0));
    let mut taken = 0;
    let calls = Bench::new(bencher).steady_state().bytes(2 * N).run(|| {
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
    });
    assert_eq!(taken, calls * 2 * N as u64, "both windows were read");
}

/// A peer resending data the buffer holds, under the conflict check: the
/// window filled once, then each call sends it again whole, as QUIC
/// retransmissions are.
#[divan::bench]
fn retransmit(bencher: Bencher<'_, '_>) {
    let window = vec![5u8; N];
    let mut buffer: Box<Buffer> = Box::new(ReceiveBuffer::new(0));
    assert!(buffer.insert(STRICT, 0, &window[..N - 1]).is_ok());
    let mut accepted = 0u64;
    let calls = Bench::new(bencher).steady_state().bytes(N - 1).run(|| {
        if black_box(buffer.insert(STRICT, 0, &window[..N - 1])).is_ok() {
            accepted += 1;
        }
    });
    assert_eq!(accepted, calls, "the same bytes never conflict");
    assert_eq!(
        drain(&mut buffer),
        (N - 1) as u64,
        "the window is held once"
    );
}

/// HTTP/2-style flow control. One call is one frame: charged against a
/// stream and the connection if both allow it, else a `WINDOW_UPDATE` refills
/// both.
#[divan::bench]
fn credit(bencher: Bencher<'_, '_>) {
    let mut conn = Credit::new(65_535);
    let mut stream = Credit::new(65_535);
    let mut sent = 0u64;
    let mut i = 0u64;
    Bench::new(bencher).steady_state().run(|| {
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
    });
    assert!(sent > 0);
    assert_eq!(stream.used(), sent, "the stream counted every frame sent");
    assert_eq!(conn.used(), sent, "the connection counted every frame sent");
}
