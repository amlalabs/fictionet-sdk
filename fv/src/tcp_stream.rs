//! Fictionet's TCP (the stdlib's TCP endpoint over the vendored smoltcp)
//! with a peer the input controls: any segments, with any sequence and
//! acknowledgment numbers, flags, windows and options, sent in any order,
//! again, or not at all, and the world's segments lost when the input
//! says. The world's side listens, accepts one connection, reads, writes
//! and shuts down when the input says.
//!
//! The specification is a model of what the peer sent, kept by the
//! harness: every byte at its position in the peer's sequence space, the
//! peer's FINs, RSTs and acknowledgments, and the bytes the application
//! wrote. The properties, from RFC 9293 and RFC 5961 and the TLA+ models
//! in `verification/tcp-rfc` and `verification/tcp-layer`:
//!
//! * **The stream is the peer's bytes.** Every byte the application reads
//!   is a byte the peer sent at that position, in order, each once. Where
//!   the peer sent different bytes for one position, it is one of them.
//!   The stream ends only where the peer sent a FIN.
//! * **No reading before the handshake.** A connection is accepted only
//!   after the peer acknowledged the SYN-ACK with an acceptable segment
//!   (RFC 9293 section 3.10.7.4), and the SYN-ACK acknowledges a SYN the
//!   peer sent (section 3.10.7.2). `Layer.tla`'s `BytesAfterHandshake`.
//! * **A segment outside the receive window is not accepted** (section
//!   3.10.7.4; `Rfc9293.tla`'s `WindowFits` and `HeldInWindow`). The
//!   receive buffer is the window (`tcp::Options::buffer`), so its right
//!   edge is never past the first byte the application has not read plus
//!   the buffer. That byte is never past the bytes the peer has sent with
//!   none missing, and one more for a FIN, so no byte past those plus the
//!   buffer, when it arrives, may ever be read.
//! * **A RST is honored only per RFC 5961 section 3.2**: only one whose
//!   sequence number is the next one expected resets the connection. The
//!   harness bounds that number from both sides: at least what the
//!   application has read, and at most the bytes the peer has sent with
//!   none missing, and one more for a FIN.
//! * **What the application wrote reaches the peer in order, once, as
//!   acknowledged.** Every byte the world sends at a position is the byte
//!   the application wrote there, it sends no byte the application did not
//!   write, and it sends a FIN only after a shutdown, after the last byte
//!   (`Rfc9293.tla`'s `SendOrder` and `FinOnlyAfterClose`). At the end,
//!   a peer that acknowledges what it received gets every byte
//!   written, except those it had already acknowledged (an
//!   acknowledgment of bytes not yet sent, section 3.10.7.4, acknowledges
//!   nothing).
//! * **Every segment the world sends is well formed**: its IPv4 header
//!   and TCP checksums are right (RFC 791, RFC 9293 section 3.1).
//!
//! The run is bounded: at most `OPS` steps, segments of at most 600
//! bytes, at most 30 seconds of lab time from the input, and a fixed
//! number of rounds at the end.

use std::collections::BTreeSet;
use std::future::{Future, poll_fn};
use std::net::Ipv4Addr;
use std::pin::pin;
use std::task::Poll;

use fictionet::prelude::*;
use fictionet::stdlib::network::ConnError;
use fictionet::stdlib::network::tcp::{self, TcpConnection};
use fictionet::time::ms;
use fictionet::{Cx, End, Packet, Seed};

use crate::checksum::{pseudo_header, rfc1071};
use crate::input::Input;

const WORLD: Ipv4Addr = Ipv4Addr::new(10, 0, 0, 1);
const PEER: Ipv4Addr = Ipv4Addr::new(10, 0, 0, 2);
const WORLD_PORT: u16 = 80;
const PEER_PORT: u16 = 40_000;
/// The receive and send buffer of each connection: the receive window is
/// never more than this.
const BUFFER: u64 = 4096;
const OPS: usize = 48;
const MAX_WAIT_MS: u64 = 30_000;
const END_ROUNDS: usize = 60;

const FIN: u8 = 0x01;
const SYN: u8 = 0x02;
const RST: u8 = 0x04;
const ACK: u8 = 0x10;

/// A sequence or acknowledgment number: relative to what the other side
/// expects, or any number.
#[derive(Clone, Copy, Debug)]
enum Rel {
    Next(i16),
    Raw(u32),
}

#[derive(Clone, Debug)]
enum Op {
    Seg {
        flags: u8,
        seq: Rel,
        ack: Rel,
        window: u16,
        options: Vec<u8>,
        data: Vec<u8>,
        bad_checksum: bool,
    },
    Pump(u8),
    Wait(u64),
    Accept,
    Read(usize),
    Write(usize),
    Shutdown,
    Lose(u8),
}

fn rel(input: &mut Input<'_>) -> Rel {
    let raw = input.bool();
    let n = input.u32();
    if raw {
        Rel::Raw(n)
    } else {
        Rel::Next(n as u16 as i16)
    }
}

fn parse(input: &mut Input<'_>) -> Vec<Op> {
    let mut ops = Vec::new();
    while !input.is_empty() && ops.len() < OPS {
        ops.push(match input.u8() % 8 {
            0 => Op::Seg {
                flags: input.u8(),
                seq: rel(input),
                ack: rel(input),
                window: input.u16(),
                options: input.bytes(40).to_vec(),
                data: input.bytes(600).to_vec(),
                bad_checksum: input.u8() == 0xbc,
            },
            1 => Op::Pump(input.u8() % 8),
            2 => Op::Wait(u64::from(input.u16()) % 2001),
            3 => Op::Accept,
            4 => Op::Read(1 + usize::from(input.u16()) % 4096),
            5 => Op::Write(usize::from(input.u16()) % 2049),
            6 => Op::Shutdown,
            _ => Op::Lose(input.u8() % 9),
        });
    }
    ops
}

/// The byte the application writes at stream position `at`.
fn pattern(at: u64) -> u8 {
    (at as u8).wrapping_mul(31).wrapping_add((at >> 8) as u8) ^ 0x5a
}

/// `seq` less `base`, as a signed distance in sequence space.
fn dist(seq: u32, base: u32) -> i64 {
    i64::from(seq.wrapping_sub(base) as i32)
}

/// A TCP segment from the peer in an IPv4 packet, its checksums made by
/// the RFCs' arithmetic (`src/checksum.rs`).
fn segment(
    seq: u32,
    ack: u32,
    flags: u8,
    window: u16,
    options: &[u8],
    data: &[u8],
    bad: bool,
) -> Vec<u8> {
    let mut options = options.to_vec();
    while !options.len().is_multiple_of(4) {
        options.push(1);
    }
    let mut t = Vec::with_capacity(20 + options.len() + data.len());
    t.extend_from_slice(&PEER_PORT.to_be_bytes());
    t.extend_from_slice(&WORLD_PORT.to_be_bytes());
    t.extend_from_slice(&seq.to_be_bytes());
    t.extend_from_slice(&ack.to_be_bytes());
    t.push((((20 + options.len()) / 4) as u8) << 4);
    t.push(flags);
    t.extend_from_slice(&window.to_be_bytes());
    t.extend_from_slice(&[0, 0, 0, 0]);
    t.extend_from_slice(&options);
    t.extend_from_slice(data);
    let mut covered = pseudo_header(PEER.into(), WORLD.into(), 6, t.len())
        .expect("one family and a short segment");
    covered.extend_from_slice(&t);
    let mut sum = rfc1071(&covered);
    if bad {
        sum ^= 0x5a5a;
    }
    t[16..18].copy_from_slice(&sum.to_be_bytes());
    let mut p = vec![0x45, 0];
    p.extend_from_slice(&((20 + t.len()) as u16).to_be_bytes());
    p.extend_from_slice(&[0, 0, 0x40, 0, 64, 6, 0, 0]);
    p.extend_from_slice(&PEER.octets());
    p.extend_from_slice(&WORLD.octets());
    let sum = rfc1071(&p);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p.extend_from_slice(&t);
    p
}

/// One segment the world sent, read off the wire.
struct Seen {
    seq: u32,
    ack: u32,
    flags: u8,
    data: Vec<u8>,
}

/// Reads one packet from the world, checking that it is well formed.
fn read_world(p: &[u8]) -> Option<Seen> {
    let ihl = usize::from(p.first().map_or(0, |b| b & 15)) * 4;
    // Every segment the world sends is well formed: an IPv4 header of its
    // length, with its total length, from the world to the peer, whose
    // checksum checks (RFC 791).
    // mutant: src/stdlib/network/tcp/socket.rs:emit_with `stamp.apply(bytes);` -> `stamp.apply(bytes); bytes[10] ^= 1;`
    // input: seed-1
    assert!(
        p.len() >= 20
            && p[0] >> 4 == 4
            && (20..=p.len()).contains(&ihl)
            && usize::from(u16::from_be_bytes([p[2], p[3]])) == p.len()
            && p[12..16] == WORLD.octets()
            && p[16..20] == PEER.octets()
            && rfc1071(&p[..ihl]) == 0,
        "the world sent a malformed IPv4 header: {:?}",
        &p[..p.len().min(20)]
    );
    if p[9] != 6 {
        return None;
    }
    let t = &p[ihl..];
    let mut covered = pseudo_header(WORLD.into(), PEER.into(), 6, t.len()).expect("one family");
    covered.extend_from_slice(t);
    let off = usize::from(t.get(12).map_or(0, |b| b >> 4)) * 4;
    // Every segment the world sends is well formed: a TCP header within
    // the segment, whose checksum checks (RFC 9293 section 3.1).
    // mutant: smoltcp/src/wire/tcp.rs:fill_checksum `self.set_checksum(checksum)` -> `self.set_checksum(checksum ^ 1)`
    // input: seed-1
    assert!(
        t.len() >= 20 && (20..=t.len()).contains(&off) && rfc1071(&covered) == 0,
        "the world sent a malformed TCP header"
    );
    let ports = (
        u16::from_be_bytes([t[0], t[1]]),
        u16::from_be_bytes([t[2], t[3]]),
    );
    if ports != (WORLD_PORT, PEER_PORT) {
        return None;
    }
    Some(Seen {
        seq: u32::from_be_bytes([t[4], t[5], t[6], t[7]]),
        ack: u32::from_be_bytes([t[8], t[9], t[10], t[11]]),
        flags: t[13],
        data: t[off..].to_vec(),
    })
}

/// The bytes a position may hold, one bit per byte value.
#[derive(Clone, Copy, Default)]
struct Bytes([u64; 4]);

impl Bytes {
    fn add(&mut self, b: u8) {
        self.0[usize::from(b >> 6)] |= 1 << (b & 63);
    }
    fn has(&self, b: u8) -> bool {
        self.0[usize::from(b >> 6)] & (1 << (b & 63)) != 0
    }
    fn any(&self) -> bool {
        self.0.iter().any(|w| *w != 0)
    }
}

/// A segment the peer sent with a right checksum, and what the world's
/// side had read when it was sent.
struct Sent {
    seq: u32,
    ack: u32,
    flags: u8,
    data: Vec<u8>,
    read: u64,
}

/// The harness's model of the connection.
#[derive(Default)]
struct Model {
    /// The sequence numbers of the peer's SYNs.
    syns: BTreeSet<u32>,
    /// The peer's next sequence number, for `Rel::Next`.
    next: u32,
    /// The first position of the peer's stream: one past the SYN the
    /// world acknowledged in its SYN-ACK.
    base: Option<u32>,
    /// The world's initial sequence number, from its SYN-ACK.
    world_isn: Option<u32>,
    /// The world answered a second SYN with another SYN-ACK: a second
    /// connection, which this harness does not follow.
    void: bool,
    /// The peer's segments, until the SYN-ACK says where its stream
    /// starts.
    pending: Vec<Sent>,
    /// Each position of the peer's stream: the bytes the peer sent there
    /// in a segment the world might accept.
    stream: Vec<Bytes>,
    /// Positions from 0 that all hold a byte.
    prefix: u64,
    /// Where the peer sent FINs.
    fins: BTreeSet<u64>,
    /// A RST was sent that RFC 5961 lets reset the connection.
    rst_ok: bool,
    /// The acknowledgment and sequence numbers and the length in sequence
    /// space (SYN, data and FIN) of the peer's segments with ACK set, to
    /// check the handshake.
    acks: Vec<(u32, u32, u32)>,
    /// The most of the world's stream the peer acknowledged, among
    /// acknowledgments of bytes the world had sent.
    acked: u64,
    /// What the application read, and whether it read the end.
    read: u64,
    eof: bool,
    /// What the application wrote, and whether it shut down.
    written: u64,
    shut: bool,
    /// The world's stream as the peer received it.
    got: Vec<bool>,
    got_fin: bool,
    /// One past the last position of the world's stream it sent.
    sent: u64,
    /// The world's last acknowledgment number, its SYN-ACK's first: the
    /// end's rounds need it, also when the world sent nothing after the
    /// SYN-ACK.
    world_ack: Option<u32>,
    /// The world segments still to lose.
    lose: u8,
}

impl Model {
    /// Takes in one segment the peer sent, now that the stream's start is
    /// known. `sent` is how far the world had sent when it went.
    fn take(&mut self, s: &Sent, sent: u64) {
        let base = self.base.expect("the stream's start is known");
        if s.flags & ACK != 0 {
            let len =
                s.data.len() as u32 + u32::from(s.flags & SYN != 0) + u32::from(s.flags & FIN != 0);
            self.acks.push((s.ack, s.seq, len));
            if let Some(isn) = self.world_isn {
                let a = dist(s.ack, isn.wrapping_add(1));
                if a >= 0 && a as u64 <= sent {
                    self.acked = self.acked.max(a as u64);
                }
            }
        }
        if s.flags & RST != 0 {
            let at = dist(s.seq, base);
            if at >= 0 && (at as u64) >= s.read && (at as u64) <= self.prefix + 1 {
                self.rst_ok = true;
            }
            return;
        }
        let syn = u32::from(s.flags & SYN != 0);
        if syn == 1 && s.seq.wrapping_add(1) != base {
            return;
        }
        let start = dist(s.seq.wrapping_add(syn), base);
        // The window's right edge is never past the first byte not yet
        // received, at most `prefix` (or one more, for a FIN), plus the
        // buffer.
        let edge = self.prefix + 1 + BUFFER;
        for (j, &b) in s.data.iter().enumerate() {
            let at = start + j as i64;
            if at >= 0 && (at as u64) < edge {
                let at = at as usize;
                if self.stream.len() <= at {
                    self.stream.resize(at + 1, Bytes::default());
                }
                self.stream[at].add(b);
            }
        }
        if s.flags & FIN != 0 {
            let at = start + s.data.len() as i64;
            if at >= 0 && (at as u64) < edge {
                self.fins.insert(at as u64);
            }
        }
        while self
            .stream
            .get(self.prefix as usize)
            .is_some_and(Bytes::any)
        {
            self.prefix += 1;
        }
    }

    /// Takes in one segment the world sent.
    fn world(&mut self, w: &Seen, lost: bool) {
        if w.flags & (SYN | ACK) == SYN | ACK {
            // The SYN-ACK acknowledges a SYN the peer sent, with a right
            // checksum: the receiver checks it and drops the segment when
            // it is wrong (RFC 9293 section 3.1, MUST-3).
            // mutant: smoltcp/src/socket/tcp.rs:process `self.local_seq_max = self.local_seq_no;` -> `self.local_seq_max = self.local_seq_no; self.remote_seq_no = repr.seq_number + 2;`
            // input: seed-1
            // mutant: smoltcp/src/wire/tcp.rs:parse_with `if sum == Sum::Check && !packet.verify_checksum(src_addr, dst_addr) {` -> `if false {`
            // input: findings/tcp_stream/syn-with-bad-checksum-answered
            assert!(
                self.syns.contains(&w.ack.wrapping_sub(1)),
                "a SYN-ACK acknowledges {} which no SYN of the peer's had",
                w.ack
            );
            match (self.base, self.world_isn) {
                (None, _) => {
                    self.world_ack = Some(w.ack);
                    self.base = Some(w.ack);
                    self.world_isn = Some(w.seq);
                    for s in std::mem::take(&mut self.pending) {
                        self.take(&s, 0);
                    }
                }
                (Some(base), Some(isn)) if base == w.ack && isn == w.seq => {}
                _ => self.void = true,
            }
            return;
        }
        if w.flags & ACK != 0 {
            self.world_ack = Some(w.ack);
        }
        let Some(isn) = self.world_isn else {
            return;
        };
        if self.void || w.flags & RST != 0 {
            return;
        }
        let start = dist(w.seq, isn.wrapping_add(1));
        let end = start + w.data.len() as i64;
        for (j, &b) in w.data.iter().enumerate() {
            let at = start + j as i64;
            // The world sends only bytes the application wrote, each at
            // its place.
            // mutant: src/stdlib/services/stack/tunnel.rs:poll_write `ChargedBytes::copy_of(budget, &data[..n])` -> `ChargedBytes::copy_of(budget, &data[..n].iter().map(|b| b ^ 1).collect::<Vec<u8>>())`
            // input: seed-1
            assert!(
                at >= 0 && (at as u64) < self.written && b == pattern(at as u64),
                "the world sent {b} at {at}, of {} written",
                self.written
            );
            if !lost {
                let at = at as usize;
                if self.got.len() <= at {
                    self.got.resize(at + 1, false);
                }
                self.got[at] = true;
            }
        }
        if w.flags & FIN != 0 {
            // A FIN only after a shutdown, after the last byte written.
            // mutant: smoltcp/src/socket/tcp.rs:dispatch `State::FinWait1 | State::LastAck | State::Closing` -> `State::FinWait1 | State::LastAck | State::Closing | State::Established`
            // input: seed-1
            assert!(
                self.shut && end == self.written as i64,
                "a FIN comes only after a shutdown and the last byte written: at {end} with {} written, shut down: {}",
                self.written,
                self.shut
            );
            if !lost {
                self.got_fin = true;
            }
        }
        if end >= 0 {
            self.sent = self.sent.max(end as u64 + u64::from(w.flags & FIN != 0));
        }
    }

    /// Whether the peer acknowledged the SYN-ACK with a segment the world
    /// may accept: the acknowledgment one past the world's initial
    /// sequence number (RFC 9293 section 3.10.7.4, fifth, in SYN-RECEIVED),
    /// on a segment that passes the acceptance test of section 3.10.7.4,
    /// first. RCV.NXT is the stream's start and RCV.WND at most the
    /// buffer, which nothing has filled yet. A segment of no length is
    /// acceptable when RCV.NXT =< SEG.SEQ < RCV.NXT+RCV.WND; one with
    /// length when its first or its last octet, SEG.SEQ+SEG.LEN-1, is in
    /// that range, so it may start before RCV.NXT.
    fn handshake_acked(&self) -> bool {
        let (Some(base), Some(isn)) = (self.base, self.world_isn) else {
            return false;
        };
        let in_window = |seq: u32| (0..BUFFER as i64).contains(&dist(seq, base));
        self.acks.iter().any(|&(ack, seq, len)| {
            ack == isn.wrapping_add(1)
                && (in_window(seq) || (len > 0 && in_window(seq.wrapping_add(len - 1))))
        })
    }

    /// Checks what one read gave the application: bytes, or the end of
    /// the stream when there are none.
    fn read_bytes(&mut self, bytes: &[u8]) {
        if bytes.is_empty() {
            // The stream ends only where the peer sent a FIN.
            // mutant: src/stdlib/services/stack/tunnel.rs:poll_read `Poll::Pending` -> `Poll::Ready(Ok(0))`
            // input: seed-2
            assert!(
                self.eof || self.fins.contains(&self.read),
                "the stream ended at {}, where the peer sent no FIN",
                self.read
            );
            self.eof = true;
            return;
        }
        for &b in bytes {
            // The stream is the peer's bytes: each at its place, in
            // order, once, and only from a segment in the window.
            // mutant: src/stdlib/services/stack/tunnel.rs:poll_read `buf[..n].copy_from_slice(&chunk[..n]);` -> `buf[..n].copy_from_slice(&chunk[..n]); if n > 1 { buf[0] ^= 1; }`
            // input: seed-1
            // mutant: smoltcp/src/socket/tcp.rs:receive_window_end `.min(self.remote_seq_no + self.rx.capacity())` -> `.max(self.remote_seq_no + self.rx.capacity() + 1000)`
            // input: seed-3
            assert!(
                self.stream
                    .get(self.read as usize)
                    .is_some_and(|at| at.has(b)),
                "the application read {b} at {}, which the peer did not send there in the window",
                self.read
            );
            self.read += 1;
        }
    }
}

/// Polls `fut` once.
async fn once<F: Future>(fut: F) -> Option<F::Output> {
    let mut fut = pin!(fut);
    poll_fn(|cx| {
        Poll::Ready(match fut.as_mut().poll(cx) {
            Poll::Ready(v) => Some(v),
            Poll::Pending => None,
        })
    })
    .await
}

async fn settle(fcx: &Cx, n: usize) {
    for _ in 0..n {
        let _ = fcx.yield_now().await;
    }
}

/// Reads every segment the world sent into the model.
async fn drain(fcx: &Cx, raw: &mut End, model: &mut Model) {
    while let Some(Ok(p)) = once(fcx.recv(raw)).await {
        if let Some(w) = read_world(&p) {
            let lost = model.lose > 0;
            model.lose = model.lose.saturating_sub(1);
            model.world(&w, lost);
        }
    }
}

/// What a read or write said about the connection's end.
fn ended(model: &Model, error: ConnError) -> bool {
    if error == ConnError::Reset {
        // A RST is honored only per RFC 5961: one at the next sequence
        // number expected.
        // mutant: smoltcp/src/socket/tcp.rs:process `&& segment_start != window_start` -> `&& !(window_start <= segment_start && segment_start < window_end)`
        // input: seed-2
        assert!(
            model.rst_ok,
            "the connection was reset by no RST the peer could send"
        );
    }
    true
}

async fn world(fcx: Cx, ops: Vec<Op>, isn: u32) {
    let (mut raw, side) = fictionet::pair();
    let endpoint = tcp::endpoint_with(
        &fcx,
        side,
        WORLD.into(),
        tcp::Options::default().buffer(BUFFER as usize),
    );
    let mut listener = endpoint.listen(WORLD_PORT).expect("a free port");
    let mut model = Model {
        next: isn,
        ..Model::default()
    };
    let mut conn: Option<TcpConnection> = None;
    let mut accepting = Some(Box::pin(fcx.run(listener.accept(&fcx))));
    let mut accept_requested = false;
    let mut dead = false;
    let mut waited = 0;
    for op in ops {
        match op {
            Op::Seg {
                flags,
                seq,
                ack,
                window,
                options,
                data,
                bad_checksum,
            } => {
                let seq = match seq {
                    Rel::Next(d) => model.next.wrapping_add(d as i32 as u32),
                    Rel::Raw(n) => n,
                };
                let expect = model.world_isn.map_or(0, |isn| {
                    isn.wrapping_add(1)
                        .wrapping_add(model.got.iter().take_while(|g| **g).count() as u32)
                });
                let ack = match ack {
                    Rel::Next(d) => expect.wrapping_add(d as i32 as u32),
                    Rel::Raw(n) => n,
                };
                raw.send(Packet::new(segment(
                    seq,
                    ack,
                    flags,
                    window,
                    &options,
                    &data,
                    bad_checksum,
                )));
                if !bad_checksum {
                    if flags & SYN != 0 && flags & RST == 0 {
                        model.syns.insert(seq);
                    }
                    if seq == model.next {
                        model.next = seq
                            .wrapping_add(data.len() as u32)
                            .wrapping_add(u32::from(flags & SYN != 0))
                            .wrapping_add(u32::from(flags & FIN != 0));
                    }
                    let s = Sent {
                        seq,
                        ack,
                        flags,
                        data,
                        read: model.read,
                    };
                    // The world takes the segment in this settle; how far
                    // it had sent by then bounds what it may count as
                    // acknowledged.
                    settle(&fcx, 8).await;
                    drain(&fcx, &mut raw, &mut model).await;
                    if model.base.is_some() {
                        let sent = model.sent;
                        model.take(&s, sent);
                    } else {
                        model.pending.push(s);
                    }
                }
            }
            Op::Pump(n) => settle(&fcx, 1 + usize::from(n)).await,
            Op::Wait(t) => {
                let t = t.min(MAX_WAIT_MS - waited);
                waited += t;
                let _ = fcx.sleep(ms(t)).await;
            }
            Op::Accept => accept_requested = true,
            Op::Read(len) => {
                if let Some(c) = conn.as_mut()
                    && !model.void
                {
                    let mut buf = vec![0; len];
                    match once(fcx.until_cancelled(c.read(&mut buf))).await {
                        Some(Ok(n)) => model.read_bytes(&buf[..n]),
                        Some(Err(e)) => dead |= ended(&model, e),
                        None => {}
                    }
                }
            }
            Op::Write(len) => {
                if let Some(c) = conn.as_mut()
                    && !model.shut
                {
                    let data: Vec<u8> = (model.written..model.written + len as u64)
                        .map(pattern)
                        .collect();
                    match once(fcx.until_cancelled(c.write(&data))).await {
                        Some(Ok(n)) => model.written += n as u64,
                        Some(Err(e)) => dead |= ended(&model, e),
                        None => {}
                    }
                }
            }
            Op::Shutdown => {
                if let Some(c) = conn.as_mut()
                    && !model.shut
                {
                    let completion = once(fcx.until_cancelled(c.shutdown())).await;
                    // Polling shutdown requests the FIN; completion also waits
                    // for the transport to hand it and earlier bytes down.
                    model.shut = true;
                    if let Some(Err(error)) = completion {
                        dead |= ended(&model, error);
                    }
                }
            }
            Op::Lose(n) => model.lose = n,
        }
        drain(&fcx, &mut raw, &mut model).await;
        // Acceptance is a retained request: its machine operation can finish
        // during a later input operation, before its caller is polled again.
        if accept_requested
            && let Some(pending) = accepting.as_mut()
            && let Some(got) = once(pending).await
        {
            accepting = None;
            if let Ok(c) = got {
                // No reading before the handshake: a connection
                // is accepted only after the peer acknowledged the
                // SYN-ACK.
                // mutant: src/stdlib/network/state.rs:await_handshake `ready: None` -> `ready: Some(0)`
                // input: seed-1
                assert!(
                    model.void || model.handshake_acked(),
                    "a connection was accepted with no acknowledgment of the SYN-ACK"
                );
                conn = Some(c);
            }
        }
    }

    // The end: the peer acknowledges what it received, with room to
    // spare, round after round, and loses nothing more.
    model.lose = 0;
    let Some(mut c) = conn else { return };
    if model.void {
        return;
    }
    for _ in 0..END_ROUNDS {
        let (Some(isn), Some(ack)) = (model.world_isn, model.world_ack) else {
            break;
        };
        if dead {
            break;
        }
        let have = model.got.iter().take_while(|g| **g).count() as u32;
        let fin = u32::from(model.got_fin && u64::from(have) == model.written);
        let ours = isn.wrapping_add(1).wrapping_add(have).wrapping_add(fin);
        raw.send(Packet::new(segment(ack, ours, ACK, 4096, &[], &[], false)));
        let _ = fcx.sleep(ms(1000)).await;
        drain(&fcx, &mut raw, &mut model).await;
        if have as u64 >= model.written && (!model.shut || model.got_fin) {
            break;
        }
    }
    // Whether the connection is still open, from a read.
    let mut buf = [0u8; 1];
    match once(fcx.until_cancelled(c.read(&mut buf))).await {
        Some(Ok(n)) => model.read_bytes(&buf[..n]),
        Some(Err(e)) => dead |= ended(&model, e),
        None => {}
    }
    if dead {
        return;
    }
    let missing = (0..model.written)
        .find(|&at| at >= model.acked && model.got.get(at as usize) != Some(&true));
    // What the application wrote reaches the peer, in order, as
    // acknowledged: every byte the peer did not acknowledge itself.
    // mutant: smoltcp/src/socket/tcp.rs:process `ack_number.partial_cmp(&self.local_seq_max),` -> `ack_number.partial_cmp(&(self.local_seq_max + 1000)),`
    // input: seed-4
    assert_eq!(
        missing, None,
        "a byte written never reached the peer, of {} written; it acknowledged {}",
        model.written, model.acked
    );
}

/// Inputs that reach every check.
pub fn seeds() -> Vec<Vec<u8>> {
    let isn: u32 = 0xffff_ff00;
    let head = |seed: u64| {
        let mut s = seed.to_be_bytes().to_vec();
        s.extend_from_slice(&isn.to_be_bytes());
        s
    };
    // A segment: flags, sequence and acknowledgment numbers (relative to
    // what the other side expects unless raw), window, options and data.
    let seg = |flags: u8,
               seq: Option<u32>,
               dseq: i16,
               ack: Option<u32>,
               dack: i16,
               window: u16,
               data: &[u8]| {
        let mut s = vec![0, flags];
        for (raw, d) in [(seq, dseq), (ack, dack)] {
            match raw {
                Some(n) => {
                    s.push(1);
                    s.extend_from_slice(&n.to_be_bytes());
                }
                None => {
                    s.push(0);
                    s.extend_from_slice(&(d as u16 as u32).to_be_bytes());
                }
            }
        }
        s.extend_from_slice(&window.to_be_bytes());
        s.extend_from_slice(&0u16.to_be_bytes());
        s.extend_from_slice(&(data.len() as u16).to_be_bytes());
        s.extend_from_slice(data);
        s.push(0);
        s
    };
    let op = |tag: u8, arg: u16| {
        let mut s = vec![tag];
        s.extend_from_slice(&arg.to_be_bytes());
        s
    };
    let accept = vec![3];
    let shutdown = vec![6];
    let text = |n: usize, salt: u8| -> Vec<u8> {
        (0..n).map(|i| (i as u8).wrapping_mul(7) ^ salt).collect()
    };
    let handshake = |s: &mut Vec<u8>| {
        s.extend(seg(SYN, None, 0, Some(0), 0, 4096, &[]));
        s.extend(seg(ACK, None, 0, None, 0, 4096, &[]));
    };
    let mut seeds = Vec::new();
    seeds.push(Vec::new());
    // seed-1: a SYN, an ACK of the wrong number, an accept before the
    // handshake ends, the right ACK, data in order and out of order, a
    // duplicate, reads, writes the peer acknowledges, a shutdown, the
    // peer's FIN and the end of the stream.
    let mut s = head(1);
    s.extend(seg(SYN, None, 0, Some(0), 0, 4096, &[]));
    s.extend(seg(ACK, None, 0, None, 5, 4096, &[]));
    s.extend(&accept);
    // Observe this pending accept before offering the valid acknowledgment.
    s.push(1);
    s.push(3);
    s.extend(seg(ACK, None, 0, None, 0, 4096, &[]));
    s.extend(&accept);
    s.extend(seg(ACK, None, 0, None, 0, 4096, &text(300, 1)));
    s.extend(seg(ACK, None, 100, None, 0, 4096, &text(200, 2)));
    s.extend(seg(ACK, None, 0, None, 0, 4096, &text(100, 3)));
    s.extend(seg(ACK, None, -100, None, 0, 4096, &text(150, 4)));
    s.extend(op(4, 2000));
    s.extend(op(5, 700));
    s.extend(seg(ACK, None, 0, None, 0, 4096, &[]));
    s.extend(op(5, 300));
    s.extend(&shutdown);
    s.extend(seg(ACK | FIN, None, 200, None, 0, 4096, &text(10, 5)));
    s.extend(op(2, 300));
    s.extend(op(4, 2000));
    s.extend(op(4, 2000));
    seeds.push(s);
    // seed-2: RSTs in the window but not at the next sequence number,
    // which must not reset the connection, then one at it.
    let mut s = head(2);
    handshake(&mut s);
    s.extend(&accept);
    s.extend(seg(ACK, None, 0, None, 0, 4096, &text(50, 6)));
    s.extend(op(4, 100));
    s.extend(seg(RST, None, 10, None, 0, 0, &[]));
    s.extend(seg(RST | ACK, None, 2000, None, 0, 0, &[]));
    s.extend(op(4, 100));
    s.extend(op(5, 100));
    s.extend(seg(RST, None, 0, None, 0, 0, &[]));
    s.extend(op(4, 100));
    seeds.push(s);
    // seed-3: a segment past the window's right edge, then the bytes up
    // to it, read, and the byte at the edge.
    let mut s = head(3);
    handshake(&mut s);
    s.extend(&accept);
    s.extend(seg(
        ACK,
        Some(isn.wrapping_add(1 + 4097)),
        0,
        None,
        0,
        4096,
        &text(100, 7),
    ));
    for k in 0..5u32 {
        s.extend(seg(
            ACK,
            Some(isn.wrapping_add(1 + 600 * k)),
            0,
            None,
            0,
            4096,
            &text(600, 8),
        ));
    }
    s.extend(op(4, 4095));
    s.extend(op(4, 4095));
    for k in 5..7u32 {
        let n = if k < 6 { 600 } else { 4097 - 3600 };
        s.extend(seg(
            ACK,
            Some(isn.wrapping_add(1 + 600 * k)),
            0,
            None,
            0,
            4096,
            &text(n, 8),
        ));
    }
    // A read may return one retained segment rather than the whole buffer.
    // Drain every segment to reach the byte originally beyond the window.
    for _ in 0..8 {
        s.extend(op(4, 4095));
    }
    seeds.push(s);
    // seed-4: the peer offers a small window, the world sends part of what
    // was written, and the peer acknowledges bytes not yet sent, with a
    // closed window; then the end acknowledges what arrived.
    let mut s = head(4);
    s.extend(seg(SYN, None, 0, Some(0), 0, 100, &[]));
    s.extend(seg(ACK, None, 0, None, 0, 100, &[]));
    s.extend(&accept);
    s.push(1);
    s.push(7);
    s.extend(op(5, 1000));
    s.extend(op(2, 10));
    s.extend(seg(ACK, None, 0, None, 300, 0, &[]));
    s.extend(op(2, 1000));
    s.push(7);
    s.push(2);
    s.extend(seg(ACK, None, 0, None, 0, 200, &[]));
    s.extend(op(2, 1500));
    seeds.push(s);
    seeds
}

pub fn run(data: &[u8]) {
    let mut input = Input::new(data);
    let seed = input.u64();
    let isn = input.u32();
    let ops = parse(&mut input);
    let result = fictionet::block_on(fictionet::lab(
        Seed::from_u64(seed),
        move |fcx| async move {
            world(fcx, ops, isn).await;
            Err::<(), fictionet::Error>(fictionet::Error::msg("done"))
        },
    ));
    // The world does not fail on its own: the run ends only when the
    // harness ends it.
    // mutant: src/run/mod.rs:poll `self.shared.lab_now.set(at.since_start());` -> `return Poll::Ready(Err(std::io::Error::other("mutant").into()));`
    // input: seed-1
    assert_eq!(
        result.map_err(|e| e.to_string()),
        Err("done".to_string()),
        "the world failed on its own"
    );
}
