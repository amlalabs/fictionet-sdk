//! TCP sequence numbers (RFC 9293 section 3.4) and segment arrival in the
//! synchronized states and SYN-RECEIVED (RFC 9293 section 3.10.7.4, RFC
//! 5961 sections 3 to 5 and 7), over the whole 32-bit space.
//!
//! The specification is written here from the RFCs: the modular order of
//! RFC 1982 that section 3.4 uses, the four-case acceptability table, the
//! RST, SYN and ACK rules of RFC 5961, and the rest of the arrival rules.
//! Every comparison is an offset from the left end of its interval, so the
//! rules hold across wraparound (the Lean `acceptable_eq_table`). Where the
//! RFC leaves a choice the specification takes the one the Lean model in
//! `verification/tcp-rfc/lean/TcpRfc/Arrive.lean` takes, and it names each
//! of the code's documented departures (`Departures.smoltcp`, and the
//! table in `verification/tcp-rfc/README.md`): `challengeSynInSynReceived`,
//! `noAckDroppedFirst`, `ackBeforeSeqInSynReceived`, `ackCheckedBeforeSeq`,
//! `rateLimitEmptyOutOfWindow`, `emptyAckAtRightEdge` and `finAtRightEdge`.
//! `repeatSynAck` is off, as it is by default.
//!
//! smoltcp's `TcpSeqNumber` is compared with the order directly. The
//! acceptance checks are private to the socket (`segment_in_window` and
//! the ACK match in `Socket::process`), so the harness drives a real
//! `smoltcp::socket::tcp::Socket` as Fictionet's TCP engine does
//! (`src/stdlib/network/tcp/layer.rs`): whole IPv4 packets parsed with
//! `IpRepr::parse` and `TcpRepr::parse`, `accepts`, then `process`, the
//! reply taken from `process` or else from one `dispatch` at the same
//! instant. After every segment it compares the reply, the state, RCV.NXT
//! (from the bytes ready to read) and SND.UNA (from the bytes still to be
//! acknowledged) with the specification.

use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::net::{IpAddr, Ipv4Addr, SocketAddr};

use fictionet::{Budget, Chunk, Pool};
use smoltcp::iface::{Config, Context};
use smoltcp::socket::tcp::{DispatchMode, Settings, Socket, State as SocketState};
use smoltcp::time::{Duration, Instant};
use smoltcp::wire::{IpAddress, IpRepr, TcpPacket, TcpRepr, TcpSeqNumber};

use crate::checksum::{pseudo_header, rfc1071};
use crate::input::Input;
use crate::seed::Seed;
use crate::spec::{self, Spec, Why};

// ---------------------------------------------------------------------------
// Sequence numbers (RFC 9293 section 3.4, RFC 1982 section 3.2)

const HALF: u64 = 1 << 31;

/// RFC 1982 section 3.2 with SERIAL_BITS 32: `i1 < i2` when `i2` is ahead
/// by less than half the space, either way round the wrap.
pub fn serial_lt(i1: u32, i2: u32) -> bool {
    let (a, b) = (u64::from(i1), u64::from(i2));
    (a < b && b - a < HALF) || (a > b && a - b > HALF)
}

/// The order RFC 1982 defines: none for numbers exactly half apart.
pub fn serial_cmp(a: u32, b: u32) -> Option<Ordering> {
    if a == b {
        Some(Ordering::Equal)
    } else if serial_lt(a, b) {
        Some(Ordering::Less)
    } else if serial_lt(b, a) {
        Some(Ordering::Greater)
    } else {
        None
    }
}

fn add(a: u32, n: u64) -> u32 {
    ((u64::from(a) + n) % (1 << 32)) as u32
}

fn sub(a: u32, n: u64) -> u32 {
    ((u64::from(a) + (1 << 32) - n % (1 << 32)) % (1 << 32)) as u32
}

fn numbers(a: u32, b: u32, n: u32) -> Result<(), Why> {
    let (x, y) = (TcpSeqNumber::new(a), TcpSeqNumber::new(b));
    // mutant: smoltcp/src/wire/tcp.rs:partial_cmp `(distance != i32::MIN).then(|| distance.cmp(&0))` -> `Some(distance.cmp(&0))`
    // input: seed-0
    ensure_eq!(
        x.partial_cmp(&y),
        serial_cmp(a, b),
        "RFC 9293 3.4: the order of sequence numbers"
    );
    // mutant: smoltcp/src/wire/tcp.rs:SeqNumber::new `Self(bits as i32)` -> `Self(bits as i32 ^ 1)`
    // input: seed-0
    ensure_eq!(x.to_bits(), a, "a sequence number keeps its bits");
    // Lengths below half the space (the type's documented domain).
    let n = u64::from(n >> 1);
    // mutant: smoltcp/src/wire/tcp.rs:add `SeqNumber(self.0.wrapping_add(rhs as i32))` -> `SeqNumber(self.0.wrapping_add(rhs as i32 & 0xffff))`
    // input: seed-0
    ensure_eq!((x + n as usize).to_bits(), add(a, n), "SEQ + n modulo 2^32");
    // mutant: smoltcp/src/wire/tcp.rs:SeqNumber::sub `SeqNumber(self.0.wrapping_sub(rhs as i32))` -> `SeqNumber(self.0.wrapping_sub(rhs as i32 & 0xffff))`
    // input: seed-0
    ensure_eq!((x - n as usize).to_bits(), sub(a, n), "SEQ - n modulo 2^32");
    // mutant: smoltcp/src/wire/tcp.rs:relative_to `self.0.wrapping_sub(origin.0) as u32` -> `self.0.wrapping_add(origin.0) as u32`
    // input: seed-0
    ensure_eq!(
        x.relative_to(y),
        sub(a, u64::from(b)),
        "an offset modulo 2^32"
    );
    // mutant: smoltcp/src/wire/tcp.rs:at_offset `Self(self.0.wrapping_add(offset as i32))` -> `Self(self.0.wrapping_sub(offset as i32))`
    // input: seed-0
    ensure_eq!(
        x.at_offset(b).to_bits(),
        add(a, u64::from(b)),
        "SEQ + offset"
    );
    if matches!(serial_cmp(b, a), Some(Ordering::Less | Ordering::Equal)) {
        // mutant: smoltcp/src/wire/tcp.rs:SeqNumber::sub `result as usize` -> `result as usize + 1`
        // input: seed-7
        ensure_eq!(
            x - y,
            sub(a, u64::from(b)) as usize,
            "the distance from an earlier number"
        );
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Segments

const LOCAL: [u8; 4] = [10, 0, 0, 1];
const REMOTE: [u8; 4] = [10, 0, 0, 2];
const LOCAL_PORT: u16 = 80;
const REMOTE_PORT: u16 = 40_000;
/// The socket's challenge-ACK limit: one per this many milliseconds (RFC
/// 5961 section 7 leaves the rate to the implementation; the socket's
/// setting is part of its configuration, like its window).
const INTERVAL: u64 = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ctl {
    None,
    Psh,
    Fin,
    Rst,
    Syn,
}

/// A segment from the peer: no options, a window of 65,535.
#[derive(Clone, Copy, Debug)]
pub struct Arriving {
    seq: u32,
    ack: Option<u32>,
    ctl: Ctl,
    text: u32,
}

/// The segment as an IPv4 packet (RFC 791, RFC 9293 section 3.1).
fn packet(s: &Arriving) -> Vec<u8> {
    let mut t = vec![0u8; 20];
    t[0..2].copy_from_slice(&REMOTE_PORT.to_be_bytes());
    t[2..4].copy_from_slice(&LOCAL_PORT.to_be_bytes());
    t[4..8].copy_from_slice(&s.seq.to_be_bytes());
    t[8..12].copy_from_slice(&s.ack.unwrap_or(0).to_be_bytes());
    t[12] = 5 << 4;
    t[13] = match s.ctl {
        Ctl::None => 0,
        Ctl::Psh => 0x08,
        Ctl::Fin => 0x01,
        Ctl::Rst => 0x04,
        Ctl::Syn => 0x02,
    } | if s.ack.is_some() { 0x10 } else { 0 };
    t[14..16].copy_from_slice(&u16::MAX.to_be_bytes());
    t.extend((0..s.text).map(|i| b'a' + (i % 26) as u8));
    let (src, dst) = (IpAddr::V4(REMOTE.into()), IpAddr::V4(LOCAL.into()));
    let mut covered = pseudo_header(src, dst, 6, t.len()).expect("one family");
    covered.extend_from_slice(&t);
    let sum = rfc1071(&covered);
    t[16..18].copy_from_slice(&sum.to_be_bytes());
    let mut p = vec![0x45, 0, 0, 0, 0, 0, 0x40, 0, 64, 6, 0, 0];
    p[2..4].copy_from_slice(&((20 + t.len()) as u16).to_be_bytes());
    p.extend_from_slice(&REMOTE);
    p.extend_from_slice(&LOCAL);
    let sum = rfc1071(&p);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p.extend_from_slice(&t);
    p
}

/// A segment the socket sent, read from its bytes (RFC 9293 section 3.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Sent {
    seq: u32,
    ack: Option<u32>,
    flags: u8,
    window: u16,
    len: usize,
}

const FIN: u8 = 0x01;
const SYN: u8 = 0x02;
const RST: u8 = 0x04;
const ACK: u8 = 0x10;

fn sent(ip: &IpRepr, tcp: &TcpRepr, text: usize) -> Sent {
    let mut buf = vec![0u8; 60 + tcp.payload.len()];
    tcp.emit(
        &mut TcpPacket::new_unchecked(&mut buf[..]),
        &ip.src_addr(),
        &ip.dst_addr(),
    );
    let word = |at: usize| u32::from_be_bytes(buf[at..at + 4].try_into().expect("4 bytes"));
    let flags = buf[13] & !0x08;
    Sent {
        seq: word(4),
        ack: (flags & ACK != 0).then(|| word(8)),
        flags,
        window: u16::from_be_bytes([buf[14], buf[15]]),
        len: text + tcp.payload.len(),
    }
}

// ---------------------------------------------------------------------------
// The specification: the state the RFC keeps, and what a segment does

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum St {
    Listen,
    SynReceived,
    Established,
    FinWait1,
    FinWait2,
    CloseWait,
    Closing,
    LastAck,
    TimeWait,
    Closed,
}

impl St {
    fn of(s: SocketState) -> Option<St> {
        Some(match s {
            SocketState::Listen => St::Listen,
            SocketState::SynReceived => St::SynReceived,
            SocketState::Established => St::Established,
            SocketState::FinWait1 => St::FinWait1,
            SocketState::FinWait2 => St::FinWait2,
            SocketState::CloseWait => St::CloseWait,
            SocketState::Closing => St::Closing,
            SocketState::LastAck => St::LastAck,
            SocketState::TimeWait => St::TimeWait,
            SocketState::Closed => St::Closed,
            SocketState::SynSent => return None,
        })
    }
}

/// The reply the RFC asks for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reply {
    None,
    /// `<SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>`.
    Ack,
    /// The same, which RFC 5961 section 7 lets a rate limit hold back.
    Challenge,
    /// `<SEQ=SEG.ACK><CTL=RST>`.
    Rst(u32),
}

/// The transmission control block (RFC 9293 section 3.3.1), with the
/// window's right edge as the socket last advertised it.
#[derive(Clone, Debug)]
struct Tcb {
    st: St,
    iss: u32,
    irs: u32,
    snd_una: u32,
    snd_nxt: u32,
    rcv_nxt: u32,
    /// RCV.NXT + RCV.WND: the furthest SEG.ACK + SEG.WND sent.
    right: u32,
    /// Data octets sent (none before the handshake ends).
    data: u32,
    fin_sent: bool,
    peer_fin: bool,
    /// Octets past RCV.NXT the socket may hold: text past a hole may be
    /// held or dropped (RFC 9293 section 3.10.7.4, SHLD-31).
    held: BTreeSet<u32>,
    /// When the last challenge ACK went out, in milliseconds.
    challenged: Option<u64>,
}

/// `x` lies ahead of `base` by `0 < d <= 2^31`: past SND.NXT, the 2^31
/// point counted as ahead and never as new (the Lean model's choice where
/// RFC 1982 gives no order).
fn ahead(x: u32, base: u32) -> bool {
    let d = x.wrapping_sub(base);
    d != 0 && u64::from(d) <= HALF
}

impl Tcb {
    fn wnd(&self) -> u32 {
        let w = self.right.wrapping_sub(self.rcv_nxt);
        if u64::from(w) >= HALF { 0 } else { w }
    }

    /// Data octets sent and not yet acknowledged.
    fn unacked(&self) -> u32 {
        let acked = self.snd_una.wrapping_sub(self.iss.wrapping_add(1));
        let acked = if u64::from(acked) >= HALF {
            0
        } else {
            acked.min(self.data)
        };
        self.data - acked
    }

    /// The step of RFC 9293 section 3.10.7.4 on one segment, with RFC
    /// 5961 and the departures. Returns the reply and the range RCV.NXT
    /// may land in: text held past a hole may or may not be there.
    fn arrive(&mut self, s: &Arriving) -> (Reply, u32, u32) {
        let before = self.rcv_nxt;
        let stay = (before, before);
        let fin = s.ctl == Ctl::Fin;
        let len = s.text + u32::from(fin);
        // RFC 5961 4.2: a SYN in a synchronized state is answered with a
        // challenge ACK, wherever it lies; `challengeSynInSynReceived` does
        // the same in SYN-RECEIVED.
        if s.ctl == Ctl::Syn {
            return (Reply::Challenge, stay.0, stay.1);
        }
        if s.ctl != Ctl::Rst {
            // `noAckDroppedFirst`: a segment without ACK is dropped.
            let Some(ack) = s.ack else {
                return (Reply::None, stay.0, stay.1);
            };
            if self.st == St::SynReceived {
                // `ackBeforeSeqInSynReceived`: an ACK other than ISS + 1 is
                // reset first (3.10.7.4 fifth: <SEQ=SEG.ACK><CTL=RST>).
                if ack != self.iss.wrapping_add(1) {
                    return (Reply::Rst(ack), stay.0, stay.1);
                }
            } else if ahead(ack, self.snd_nxt) {
                // `ackCheckedBeforeSeq`: an ACK of data never sent draws a
                // challenge ACK and is dropped (RFC 5961 5.2).
                return (Reply::Challenge, stay.0, stay.1);
            }
        }
        let wnd = self.wnd();
        let off = s.seq.wrapping_sub(before);
        // RFC 5961 3.2: a RST exactly at RCV.NXT resets; one elsewhere in
        // the window draws a challenge ACK; one outside it is dropped.
        if s.ctl == Ctl::Rst {
            if off == 0 {
                self.st = if self.st == St::SynReceived {
                    St::Listen
                } else {
                    St::Closed
                };
                return (Reply::None, stay.0, stay.1);
            }
            let reply = if off < wnd {
                Reply::Challenge
            } else {
                Reply::None
            };
            return (reply, stay.0, stay.1);
        }
        // First check, table 6, by offsets from RCV.NXT.
        let in_window = |o: u32| o < wnd;
        let table = match (len == 0, wnd == 0) {
            (true, true) => off == 0,
            (true, false) => in_window(off),
            (false, true) => false,
            (false, false) => in_window(off) || in_window(off.wrapping_add(len - 1)),
        };
        // `emptyAckAtRightEdge`: an empty segment exactly at the right edge
        // of an open window.
        let right_edge = len == 0 && wnd > 0 && off == wnd;
        // A closed window's segment at RCV.NXT: its ACK is taken ("special
        // allowance should be made to accept valid ACKs") and its text
        // answered with an ACK.
        let probe = wnd == 0 && len > 0 && off == 0;
        if !(table || right_edge || probe) {
            // `rateLimitEmptyOutOfWindow`: one that occupies no sequence
            // space draws a challenge ACK; any other an ACK.
            let reply = if len > 0 {
                Reply::Ack
            } else {
                Reply::Challenge
            };
            return (reply, stay.0, stay.1);
        }
        // Fifth check: the ACK field.
        let ack = s.ack.expect("a segment without ACK is gone");
        if self.st == St::SynReceived {
            self.st = St::Established;
            self.snd_una = ack;
        } else {
            let new = ack.wrapping_sub(self.snd_una);
            let sent = self.snd_nxt.wrapping_sub(self.snd_una);
            // SND.UNA < SEG.ACK =< SND.NXT; anything else left is old.
            if new > 0 && new <= sent {
                self.snd_una = ack;
            }
        }
        if self.fin_sent && self.snd_una == self.snd_nxt {
            self.st = match self.st {
                St::FinWait1 => St::FinWait2,
                St::Closing => St::TimeWait,
                St::LastAck => St::Closed,
                other => other,
            };
        }
        let mut reply = Reply::None;
        let (mut low, mut high) = stay;
        if probe && s.text > 0 {
            reply = Reply::Ack;
        }
        if !self.peer_fin && s.text > 0 && wnd > 0 {
            // Seventh check: text from RCV.NXT on, up to the window's edge.
            let back = before.wrapping_sub(s.seq);
            if back < s.text {
                low = before.wrapping_add((s.text - back).min(wnd));
                high = low;
                while self.held.contains(&high) {
                    high = high.wrapping_add(1);
                }
                reply = Reply::Ack;
            } else if off < wnd {
                // Past a hole: held or dropped, and acknowledged at once
                // (RFC 5681 section 4.2).
                for i in 0..s.text.min(wnd - off) {
                    self.held.insert(s.seq.wrapping_add(i));
                }
                reply = Reply::Ack;
            }
        }
        // Eighth check: the FIN, taken only in order and once. With
        // `finAtRightEdge` it may sit exactly at the right edge.
        let back = before.wrapping_sub(s.seq);
        let fin_at = s.seq.wrapping_add(s.text);
        if fin && !self.peer_fin && back <= s.text && fin_at.wrapping_sub(before) <= wnd {
            self.peer_fin = true;
            self.held.clear();
            low = fin_at.wrapping_add(1);
            high = low;
            self.st = match self.st {
                St::Established => St::CloseWait,
                St::FinWait1 => St::Closing,
                St::FinWait2 => St::TimeWait,
                other => other,
            };
            reply = Reply::Ack;
        }
        (reply, low, high)
    }
}

// ---------------------------------------------------------------------------
// The socket, driven as the engine drives it

struct Run {
    cx: Context,
    socket: Socket,
    now: u64,
    tcb: Tcb,
}

fn at(ms: u64) -> Instant {
    Instant::from_millis(10_000 + ms as i64)
}

impl Run {
    /// One `dispatch` at the current instant.
    fn dispatch(&mut self) -> Result<Option<Sent>, Why> {
        let mut out = None;
        self.cx.set_now(at(self.now));
        let _ = self
            .socket
            .dispatch(&mut self.cx, DispatchMode::All, |_, (ip, tcp, piece)| {
                out = Some(sent(&ip, &tcp, piece.map_or(0, |p| p.len())));
                Ok::<(), ()>(())
            });
        if let Some(s) = out {
            self.advertised(&s)?;
        }
        Ok(out)
    }

    /// RFC 9293 3.8.6.2.2 (SHLD-14) and the Lean `right_edge_kept`: the
    /// right edge a segment advertises never moves left.
    fn advertised(&mut self, s: &Sent) -> Result<(), Why> {
        if let Some(ack) = s.ack
            && s.flags & SYN == 0
        {
            let edge = ack.wrapping_add(u32::from(s.window));
            // mutant: smoltcp/src/socket/tcp.rs:scaled_window `self.rx.window() >> self.remote_win_shift` -> `self.rx.window().saturating_sub(self.rx.len()) >> self.remote_win_shift`
            // input: seed-3
            ensure!(
                !serial_lt(edge, self.tcb.right),
                "RFC 9293 3.8.6.2.2: the window's right edge moved left"
            );
            self.tcb.right = edge;
        } else if let Some(ack) = s.ack {
            self.tcb.right = ack.wrapping_add(u32::from(s.window));
        }
        Ok(())
    }

    /// The segment, as the engine hands it to the socket: the reply from
    /// `process`, or else from one `dispatch`.
    fn deliver(&mut self, s: &Arriving) -> Result<Option<Sent>, Why> {
        let bytes = packet(s);
        let ip = IpRepr::parse(&bytes).expect("an IPv4 header the harness built");
        let tcp = TcpPacket::new_checked(&bytes[20..]).expect("a TCP header");
        let (src, dst) = (
            IpAddress::from(Ipv4Addr::from(REMOTE)),
            IpAddress::from(Ipv4Addr::from(LOCAL)),
        );
        let repr = TcpRepr::parse(&tcp, &src, &dst).expect("a segment the harness built");
        self.cx.set_now(at(self.now));
        // mutant: smoltcp/src/socket/tcp.rs:accepts `ip_repr.dst_addr() == tuple.local.addr` -> `ip_repr.dst_addr() != tuple.local.addr`
        // input: seed-0
        ensure!(
            self.socket.accepts(&mut self.cx, &ip, &repr),
            "the connection's socket takes its segments"
        );
        let payload = Chunk::unpaid(repr.payload.to_vec());
        let reply = self
            .socket
            .process(&mut self.cx, &ip, &repr, tcp.options(), &payload)
            .map(|(ip, tcp)| sent(&ip, &tcp, 0));
        match reply {
            Some(r) => {
                self.advertised(&r)?;
                Ok(Some(r))
            }
            None => self.dispatch(),
        }
    }

    /// A segment the sender may send at any time: a retransmission of
    /// data or of its FIN (RFC 9293 3.8.1, RFC 5681 3.2), carrying the
    /// current acknowledgment.
    fn retransmission(&self, r: &Sent) -> bool {
        let t = &self.tcb;
        let from = r.seq.wrapping_sub(t.snd_una);
        let flight = t.snd_nxt.wrapping_sub(t.snd_una);
        let len = r.len as u32 + u32::from(r.flags & FIN != 0);
        r.flags & (SYN | RST) == 0
            && len > 0
            && from < flight
            && from + len <= flight
            && r.ack == Some(t.rcv_nxt)
    }

    /// One segment from the peer, compared with the specification.
    fn step(&mut self, s: Arriving) -> Result<(), Why> {
        let (want, low, high) = self.tcb.arrive(&s);
        let got = self.deliver(&s)?;
        let state = St::of(self.socket.state()).expect("a synchronized state");
        // mutant: smoltcp/src/socket/tcp.rs:process `&& (window_start < segment_start || segment_end > window_end || self.rx_fin_received)` -> `&& segment_end > window_end && (window_start < segment_start || segment_end > window_end || self.rx_fin_received)`
        // input: seed-8
        // mutant: smoltcp/src/socket/tcp.rs:process `(State::FinWait1, TcpControl::None) => {` -> `(State::FinWait1, TcpControl::None) => { let ack_of_fin = !ack_of_fin;`
        // input: seed-3
        // mutant: smoltcp/src/socket/tcp.rs:process `let restore_listener = self.listen_endpoint.is_some();` -> `let restore_listener = self.listen_endpoint.is_none();`
        // input: seed-4
        ensure_eq!(
            state,
            self.tcb.st,
            "RFC 9293 3.10.7.4: the state after {s:?}"
        );
        if !matches!(state, St::Listen | St::Closed) {
            self.observe(&s, low, high)?;
        }
        self.reply(&s, want, got)
    }

    /// RCV.NXT and SND.UNA after a segment, as the socket shows them.
    fn observe(&mut self, s: &Arriving, low: u32, high: u32) -> Result<(), Why> {
        // RCV.NXT: the octets ready to read, the SYN and the peer's FIN.
        let ready = self.socket.recv_queue() as u32;
        let rcv_nxt = self
            .tcb
            .irs
            .wrapping_add(1)
            .wrapping_add(ready)
            .wrapping_add(u32::from(self.tcb.peer_fin));
        // mutant: smoltcp/src/socket/tcp.rs:process `let overlap_end = window_end.min(segment_end);` -> `let overlap_end = segment_end;`
        // input: seed-1
        ensure!(
            rcv_nxt.wrapping_sub(low) <= high.wrapping_sub(low),
            "RFC 9293 3.10.7.4: RCV.NXT is {rcv_nxt}, not in {low}..={high}, after {s:?}"
        );
        self.tcb.rcv_nxt = rcv_nxt;
        self.tcb.held.retain(|h| h.wrapping_sub(rcv_nxt) < 1 << 16);
        // SND.UNA: the data octets not yet acknowledged.
        // mutant: smoltcp/src/socket/tcp.rs:process `self.tx.ack(ack_len);` -> `self.tx.ack(ack_len.saturating_sub(1));`
        // input: seed-0
        ensure_eq!(
            self.socket.send_queue() as u32,
            self.tcb.unacked(),
            "RFC 9293 3.10.7.4: SND.UNA after {s:?}"
        );
        Ok(())
    }

    /// The reply, against the one the RFC asks for.
    fn reply(&mut self, s: &Arriving, want: Reply, got: Option<Sent>) -> Result<(), Why> {
        let want = match want {
            Reply::Challenge => {
                let open = self.tcb.challenged.is_none_or(|t| self.now >= t + INTERVAL);
                if open {
                    self.tcb.challenged = Some(self.now);
                    Reply::Ack
                } else {
                    Reply::None
                }
            }
            other => other,
        };
        let ack = Sent {
            seq: self.tcb.snd_nxt,
            ack: Some(self.tcb.rcv_nxt),
            flags: ACK,
            window: got.map_or(0, |g| g.window),
            len: 0,
        };
        match (want, got) {
            (_, Some(r)) if self.retransmission(&r) => {}
            // mutant: smoltcp/src/socket/tcp.rs:ack_reply `reply_repr.ack_number = Some(self.remote_seq_no + self.rx.len());` -> `reply_repr.ack_number = Some(self.remote_seq_no + self.rx.len() + 1);`
            // input: seed-4
            (Reply::Ack, Some(r)) => ensure_eq!(
                r,
                ack,
                "RFC 9293 3.10.7.4: <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK> after {s:?}"
            ),
            (Reply::None, None) => {}
            // mutant: smoltcp/src/socket/tcp.rs:rst_reply `reply_repr.seq_number = repr.ack_number.unwrap_or_default();` -> `reply_repr.seq_number = repr.ack_number.unwrap_or_default() + 1;`
            // input: seed-4
            (Reply::Rst(seq), Some(r)) => ensure_eq!(
                (r.seq, r.flags),
                (seq, RST),
                "RFC 9293 3.10.7.4: <SEQ=SEG.ACK><CTL=RST> after {s:?}"
            ),
            // mutant: smoltcp/src/socket/tcp.rs:challenge_ack_reply `if cx.now() < self.challenge_ack_timer {` -> `if cx.now() <= self.challenge_ack_timer {`
            // input: seed-1
            // mutant: smoltcp/src/socket/tcp.rs:process `if repr.control == TcpControl::Syn && !matches!(self.state, State::Listen | State::SynSent)` -> `if repr.control == TcpControl::Syn && !matches!(self.state, State::Listen | State::SynSent) && { return None; }`
            // input: seed-0
            (want, got) => {
                fail!("RFC 9293 3.10.7.4: {got:?}, where the RFC says {want:?}, after {s:?}")
            }
        }
        Ok(())
    }

    /// A segment the socket must send now, past any retransmission.
    fn expect(&mut self, what: &str, check: impl Fn(&Sent) -> bool) -> Result<(), Why> {
        for _ in 0..4 {
            match self.dispatch()? {
                Some(r) if check(&r) => return Ok(()),
                Some(r) if self.retransmission(&r) => {}
                // mutant: smoltcp/src/socket/tcp.rs:dispatch `seq_number: self.remote_last_seq,` -> `seq_number: self.remote_last_seq + 1,`
                // input: seed-0
                other => fail!("RFC 9293 3.10: {what}, not {other:?}"),
            }
        }
        fail!("RFC 9293 3.10: {what} never went out");
    }

    /// SEND (3.10.2) of `n` octets, which go out at SND.NXT.
    fn send(&mut self, n: u32) -> Result<(), Why> {
        let pushed = self.socket.push(Chunk::unpaid(vec![b'z'; n as usize]));
        ensure!(pushed.is_ok(), "the send buffer has room");
        let (seq, ack) = (self.tcb.snd_nxt, self.tcb.rcv_nxt);
        // mutant: smoltcp/src/socket/tcp.rs:dispatch `seq_number: self.remote_last_seq,` -> `seq_number: self.remote_last_seq + 1,`
        // input: seed-3
        self.expect("data at SND.NXT", |r| {
            r.seq == seq
                && r.len == n as usize
                && r.ack == Some(ack)
                && r.flags & (SYN | RST | FIN) == 0
        })?;
        self.tcb.snd_nxt = self.tcb.snd_nxt.wrapping_add(n);
        self.tcb.data += n;
        Ok(())
    }

    /// CLOSE (3.10.4): FIN-WAIT-1 or LAST-ACK, and a FIN at SND.NXT.
    fn close(&mut self) -> Result<(), Why> {
        self.socket.close();
        self.tcb.st = match self.tcb.st {
            St::Established => St::FinWait1,
            _ => St::LastAck,
        };
        // mutant: smoltcp/src/socket/tcp.rs:close `self.set_state(State::LastAck);` -> `self.set_state(State::FinWait1);`
        // input: seed-2
        ensure_eq!(
            St::of(self.socket.state()),
            Some(self.tcb.st),
            "RFC 9293 3.10.4: the state after CLOSE"
        );
        let (seq, ack) = (self.tcb.snd_nxt, self.tcb.rcv_nxt);
        self.expect("a FIN at SND.NXT", |r| {
            r.seq == seq && r.len == 0 && r.ack == Some(ack) && r.flags == FIN | ACK
        })?;
        self.tcb.snd_nxt = self.tcb.snd_nxt.wrapping_add(1);
        self.tcb.fin_sent = true;
        Ok(())
    }
}

/// A socket opened actively or passively, checked through its handshake.
fn opened(iss: u32, irs: u32, capacity: usize, passive: bool) -> (Run, Result<(), Why>) {
    let config = Config {
        ip_addr: IpAddress::from(Ipv4Addr::from(LOCAL)),
        initial_seq: Box::new(move |_, _, _| iss),
    };
    let budget = Budget::unlimited();
    let pool = Pool::new(&budget, 2048, 64);
    let mut socket: Socket = Socket::new(capacity, 256, budget.clone(), &pool).expect("the socket fits");
    socket.set_nagle_enabled(false);
    socket.set_ack_delay(None);
    socket.set_settings(Settings {
        challenge_ack_interval: Duration::from_millis(INTERVAL),
        ..Settings::default()
    });
    let mut run = Run {
        cx: Context::new(config, 1500, at(0)),
        socket,
        now: 0,
        tcb: Tcb {
            st: St::SynReceived,
            iss,
            irs,
            snd_una: iss,
            snd_nxt: iss.wrapping_add(1),
            rcv_nxt: irs.wrapping_add(1),
            right: irs.wrapping_add(1),
            data: 0,
            fin_sent: false,
            peer_fin: false,
            held: BTreeSet::new(),
            challenged: None,
        },
    };
    let opened = run.handshake(iss, irs, passive);
    (run, opened)
}

impl Run {
    /// OPEN, and the handshake to SYN-RECEIVED or ESTABLISHED.
    fn handshake(&mut self, iss: u32, irs: u32, passive: bool) -> Result<(), Why> {
        let run = self;
        let syn = Arriving {
            seq: irs,
            ack: None,
            ctl: Ctl::Syn,
            text: 0,
        };
        if passive {
            // LISTEN (3.10.7.2): a SYN is answered with <SEQ=ISS><ACK=RCV.NXT>
            // <CTL=SYN,ACK>.
            run.socket
                .listen(LOCAL_PORT)
                .expect("a closed socket listens");
            let reply = run.deliver(&syn)?;
            // mutant: smoltcp/src/socket/tcp.rs:process `self.local_seq_max = self.local_seq_no;` -> `self.local_seq_max = self.local_seq_no; self.remote_seq_no = repr.seq_number + 2;`
            // input: seed-4
            ensure_eq!(
                reply.map(|r| (r.seq, r.ack, r.flags)),
                Some((iss, Some(irs.wrapping_add(1)), SYN | ACK)),
                "RFC 9293 3.10.7.2: the SYN-ACK"
            );
        } else {
            // OPEN (3.10.1) sends <SEQ=ISS><CTL=SYN>; SYN-SENT (3.10.7.3)
            // takes the SYN-ACK and answers <SEQ=SND.NXT><ACK=RCV.NXT>.
            let remote = SocketAddr::new(IpAddr::V4(REMOTE.into()), REMOTE_PORT);
            let local = SocketAddr::new(IpAddr::V4(LOCAL.into()), LOCAL_PORT);
            run.socket
                .connect(&mut run.cx, remote, local)
                .expect("a closed socket connects");
            let first = run.dispatch()?;
            // mutant: smoltcp/src/socket/tcp.rs:connect `let seq = cx.initial_seq(local_endpoint, remote_endpoint);` -> `let seq = cx.initial_seq(local_endpoint, remote_endpoint) + 1;`
            // input: seed-0
            ensure_eq!(
                first.map(|r| (r.seq, r.flags)),
                Some((iss, SYN)),
                "RFC 9293 3.10.1: the SYN at ISS"
            );
            let reply = run.deliver(&Arriving {
                ack: Some(iss.wrapping_add(1)),
                ..syn
            })?;
            run.tcb.st = St::Established;
            run.tcb.snd_una = iss.wrapping_add(1);
            // mutant: smoltcp/src/socket/tcp.rs:process `if repr.ack_number.is_some() {` -> `if repr.ack_number.is_none() {`
            // input: seed-0
            ensure_eq!(
                (
                    St::of(run.socket.state()),
                    reply.map(|r| (r.seq, r.ack, r.flags))
                ),
                (
                    Some(St::Established),
                    Some((iss.wrapping_add(1), Some(irs.wrapping_add(1)), ACK))
                ),
                "RFC 9293 3.10.7.3: ESTABLISHED, and the ACK of the SYN-ACK"
            );
        }
        Ok(())
    }
}

/// A segment from the input, its numbers at the edges that matter: RCV.NXT
/// and the window's edges for SEG.SEQ, SND.UNA and SND.NXT for SEG.ACK,
/// half the space away, and anywhere.
fn segment(input: &mut Input, t: &Tcb) -> Arriving {
    let text = u32::from(input.u8() % 20);
    let small = u32::from(input.u8());
    let seq = match input.u8() % 12 {
        0 => t.rcv_nxt,
        1 => t.rcv_nxt.wrapping_add(1),
        2 => t.rcv_nxt.wrapping_sub(1),
        3 => t.right.wrapping_sub(1),
        4 => t.right,
        5 => t.right.wrapping_add(1),
        6 => t.rcv_nxt.wrapping_add(1 << 31),
        7 => t.rcv_nxt.wrapping_add((1 << 31) - 1),
        8 => t.rcv_nxt.wrapping_sub(text),
        9 => t.rcv_nxt.wrapping_add(small),
        10 => t.rcv_nxt.wrapping_sub(small),
        _ => input.u32(),
    };
    let ctl = match input.u8() % 8 {
        0..=2 => Ctl::None,
        3 => Ctl::Psh,
        4 | 7 => Ctl::Fin,
        5 => Ctl::Rst,
        _ => Ctl::Syn,
    };
    let ack = match input.u8() % 12 {
        0 => None,
        1 => Some(t.snd_una),
        2 => Some(t.snd_nxt),
        3 => Some(t.snd_una.wrapping_add(1)),
        4 => Some(t.snd_nxt.wrapping_add(1)),
        5 => Some(t.snd_una.wrapping_sub(1)),
        6 => Some(t.snd_una.wrapping_add(1 << 31)),
        7 => Some(t.snd_nxt.wrapping_add(1 << 31)),
        8 => Some(t.snd_una.wrapping_add((1 << 31) - 1)),
        9 => Some(t.snd_una.wrapping_add(small)),
        10 => Some(t.snd_una.wrapping_sub(small)),
        _ => Some(input.u32()),
    };
    Arriving {
        seq,
        ack,
        ctl,
        text,
    }
}

// Seed helpers: segment fields as `segment` reads them.
#[derive(Clone, Copy)]
enum SeqAt {
    RcvNxt,
    Plus1,
    Minus1,
    RightMinus1,
    Right,
    RightPlus1,
    Half,
    HalfMinus1,
    EndsAtRcvNxt,
    Ahead(u8),
}

#[derive(Clone, Copy)]
enum AckAt {
    None,
    Una,
    Nxt,
    UnaPlus1,
    NxtPlus1,
    UnaMinus1,
    UnaHalf,
    NxtHalf,
    UnaHalfMinus1,
}

fn seg(s: &mut Seed, text: u8, seq: SeqAt, ctl: Ctl, ack: AckAt, tick: bool) {
    let (mode, small) = match seq {
        SeqAt::RcvNxt => (0, 0),
        SeqAt::Plus1 => (1, 0),
        SeqAt::Minus1 => (2, 0),
        SeqAt::RightMinus1 => (3, 0),
        SeqAt::Right => (4, 0),
        SeqAt::RightPlus1 => (5, 0),
        SeqAt::Half => (6, 0),
        SeqAt::HalfMinus1 => (7, 0),
        SeqAt::EndsAtRcvNxt => (8, 0),
        SeqAt::Ahead(n) => (9, n),
    };
    let ctl = match ctl {
        Ctl::None => 0,
        Ctl::Psh => 3,
        Ctl::Fin => 4,
        Ctl::Rst => 5,
        Ctl::Syn => 6,
    };
    let ack = match ack {
        AckAt::None => 0,
        AckAt::Una => 1,
        AckAt::Nxt => 2,
        AckAt::UnaPlus1 => 3,
        AckAt::NxtPlus1 => 4,
        AckAt::UnaMinus1 => 5,
        AckAt::UnaHalf => 6,
        AckAt::NxtHalf => 7,
        AckAt::UnaHalfMinus1 => 8,
    };
    s.u8(0)
        .u8(text)
        .u8(small)
        .u8(mode)
        .u8(ctl)
        .u8(ack)
        .bool(tick);
}

fn open(s: &mut Seed, iss: u32, irs: u32, capacity: u8, passive: bool) {
    // The sequence-number part first: half the space apart, and a length.
    s.u32(iss).u32(iss.wrapping_add(1 << 31)).u32(0xffff_ffff);
    s.u32(iss).u32(irs).u8(capacity - 1).bool(passive);
}

/// Inputs that reach every check.
pub fn seeds() -> Vec<Vec<u8>> {
    use AckAt as A;
    use Ctl as C;
    use SeqAt as Q;
    let mut seeds = Vec::new();
    let mut s = Seed::new();

    // seed-0: active open across the wrap; our data in flight; segments at
    // every edge of the window, with ACKs old, new, ahead and half the
    // space away; SYNs and RSTs inside and outside the window.
    open(&mut s, 0xffff_fffe, 0xffff_fff0, 8, false);
    s.u8(12).u8(4);
    for (text, seq, ctl, ack) in [
        (0, Q::RcvNxt, C::None, A::Una),
        (3, Q::Minus1, C::None, A::Una),
        (0, Q::RightMinus1, C::None, A::UnaPlus1),
        (0, Q::Right, C::Psh, A::Una),
        (0, Q::RightPlus1, C::None, A::Una),
        (5, Q::Half, C::None, A::Una),
        (0, Q::HalfMinus1, C::None, A::NxtPlus1),
        (0, Q::RcvNxt, C::None, A::UnaHalf),
        (0, Q::RcvNxt, C::None, A::NxtHalf),
        (0, Q::RcvNxt, C::None, A::UnaHalfMinus1),
        (0, Q::RcvNxt, C::None, A::UnaMinus1),
        (0, Q::Plus1, C::Syn, A::None),
        (0, Q::Plus1, C::Rst, A::None),
        (0, Q::RightPlus1, C::Rst, A::Una),
        (2, Q::RcvNxt, C::None, A::Nxt),
        (0, Q::RcvNxt, C::Rst, A::Una),
    ] {
        seg(&mut s, text, seq, ctl, ack, true);
    }
    seeds.push(s.take());

    // seed-1: text past a hole, then the text that fills it; a closed
    // window; challenge ACKs held back at one instant.
    open(&mut s, 7, 0x7fff_fffa, 6, false);
    for (text, seq, ctl, ack, tick) in [
        (2, Q::Ahead(2), C::None, A::Una, true),
        (2, Q::RcvNxt, C::None, A::Una, true),
        (0, Q::Right, C::None, A::Una, true),
        (3, Q::RcvNxt, C::Psh, A::Una, true),
        (0, Q::RcvNxt, C::None, A::Una, true),
        (1, Q::RcvNxt, C::None, A::Una, true),
        (0, Q::Plus1, C::None, A::Una, true),
        (0, Q::Half, C::None, A::Una, false),
        (0, Q::Half, C::None, A::Una, false),
        (0, Q::RcvNxt, C::Syn, A::Una, false),
        (0, Q::RcvNxt, C::None, A::NxtPlus1, true),
    ] {
        seg(&mut s, text, seq, ctl, ack, tick);
    }
    seeds.push(s.take());

    // seed-2: a bare FIN at RCV.NXT of a closed window; text that fills
    // the window then its FIN; a FIN past a hole; a FIN in CLOSE-WAIT and
    // TIME-WAIT, sent again.
    open(&mut s, 1 << 31, 0xffff_fffd, 4, false);
    for (text, seq, ctl, ack) in [
        (4, Q::Plus1, C::Fin, A::Una),
        (6, Q::RcvNxt, C::Fin, A::Una),
        (0, Q::RcvNxt, C::Fin, A::Una),
        (0, Q::Minus1, C::Fin, A::Una),
        (2, Q::EndsAtRcvNxt, C::Fin, A::Una),
    ] {
        seg(&mut s, text, seq, ctl, ack, true);
    }
    s.u8(13);
    seg(&mut s, 0, Q::RcvNxt, C::None, A::Nxt, true);
    seeds.push(s.take());

    // seed-3: data both ways, CLOSE, the ACK of the FIN, the peer's FIN:
    // FIN-WAIT-1, FIN-WAIT-2, TIME-WAIT. Then CLOSING from a second socket
    // is seed-5.
    open(&mut s, 0x1234_5678, 0x8765_4321, 16, false);
    s.u8(12).u8(7);
    seg(&mut s, 5, Q::RcvNxt, C::None, A::Una, true);
    s.u8(12).u8(2);
    seg(&mut s, 0, Q::RcvNxt, C::None, A::Nxt, true);
    s.u8(13);
    seg(&mut s, 4, Q::RcvNxt, C::Psh, A::Una, true);
    seg(&mut s, 0, Q::RcvNxt, C::None, A::Nxt, true);
    seg(&mut s, 1, Q::RcvNxt, C::Fin, A::Nxt, true);
    seg(&mut s, 0, Q::Minus1, C::Fin, A::Nxt, true);
    seg(&mut s, 2, Q::RcvNxt, C::None, A::Nxt, true);
    seeds.push(s.take());

    // seed-4: passive open; in SYN-RECEIVED a SYN, a segment without ACK,
    // a bad ACK, an unacceptable one; then a RST at RCV.NXT.
    open(&mut s, 0xffff_ffff, 0x0000_0010, 3, true);
    for (text, seq, ctl, ack) in [
        (0, Q::RcvNxt, C::Syn, A::None),
        (0, Q::RcvNxt, C::None, A::None),
        (0, Q::RcvNxt, C::None, A::Una),
        (0, Q::RcvNxt, C::None, A::NxtPlus1),
        (2, Q::Half, C::None, A::Nxt),
        (0, Q::Plus1, C::Rst, A::None),
        (0, Q::RcvNxt, C::Rst, A::None),
    ] {
        seg(&mut s, text, seq, ctl, ack, true);
    }
    seeds.push(s.take());

    // seed-5: passive open to ESTABLISHED with text and a FIN on the ACK,
    // CLOSE in CLOSE-WAIT (LAST-ACK), the ACK of the FIN (CLOSED); then a
    // second run: CLOSE, the peer's FIN before our FIN's ACK (CLOSING),
    // then its ACK (TIME-WAIT).
    open(&mut s, 0x7fff_ffff, 0xffff_ff00, 9, true);
    seg(&mut s, 3, Q::RcvNxt, C::Fin, A::Nxt, true);
    s.u8(12).u8(1);
    s.u8(13);
    seg(&mut s, 0, Q::RcvNxt, C::None, A::Una, true);
    seg(&mut s, 0, Q::RcvNxt, C::None, A::Nxt, true);
    seeds.push(s.take());
    open(&mut s, 0x0000_0100, 0x8000_0000, 2, false);
    s.u8(13);
    seg(&mut s, 0, Q::RcvNxt, C::Fin, A::Una, true);
    seg(&mut s, 0, Q::RcvNxt, C::None, A::Nxt, true);
    seg(&mut s, 0, Q::RcvNxt, C::Rst, A::Una, true);
    seeds.push(s.take());

    // seed-7: numbers in order, the second before the first.
    s.u32(5).u32(3).u32(8);
    seeds.push(s.take());

    // seed-8: a FIN past a hole, inside the window: it waits for the hole.
    open(&mut s, 1 << 31, 0xffff_fffd, 4, false);
    seg(&mut s, 1, Q::Plus1, C::Fin, A::Una, true);
    seeds.push(s.take());
    seeds
}

// ---------------------------------------------------------------------------
// The specification as a transition system

/// What the environment does next.
#[derive(Clone, Debug)]
pub enum Choice {
    /// Sequence numbers `a` and `b` and a length `n`, compared and added.
    Numbers { a: u32, b: u32, n: u32 },
    /// A socket opened with this ISS, the peer's ISN, a receive window and
    /// a passive or active OPEN.
    Open {
        iss: u32,
        irs: u32,
        capacity: usize,
        passive: bool,
    },
    /// A segment from the peer, after one tick of the clock or none.
    Segment { segment: Arriving, tick: bool },
    /// SEND of this many octets.
    Send(u32),
    /// CLOSE.
    Close,
}

/// Where a run is: before the numbers, before OPEN, or with a socket.
pub struct State {
    numbered: bool,
    run: Option<Run>,
    /// Calls and segments since OPEN: at most [`STEPS`].
    steps: usize,
    /// What the checks said about the last step.
    verdict: Result<(), Why>,
}

/// The most calls and segments a run takes after OPEN.
const STEPS: usize = 32;

/// The key: the specification's state and what the socket shows of its
/// own (its state, the octets to read and to acknowledge), with the
/// challenge-ACK limit read as open or closed. Times count only through
/// the limit.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    numbered: bool,
    verdict: Result<(), Why>,
    socket: Option<(St, usize, usize)>,
    tcb: Option<SeenTcb>,
}

/// The TCB as the key holds it: its state, the seven sequence variables,
/// two flags, the octets to acknowledge, and the challenge-ACK limit.
type SeenTcb = (St, [u32; 7], bool, bool, Vec<u32>, bool);

/// TCP sequence numbers and segment arrival (RFC 9293, RFC 5961).
pub struct Seq;

impl Run {
    fn running(&self) -> bool {
        !matches!(self.tcb.st, St::Closed | St::Listen)
    }

    fn may_call(&self) -> bool {
        matches!(self.tcb.st, St::Established | St::CloseWait)
    }
}

impl Spec for Seq {
    type State = State;
    type Choice = Choice;
    type Key = Key;

    fn start(&self) -> State {
        State {
            numbered: false,
            run: None,
            steps: 0,
            verdict: Ok(()),
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        let Some(run) = &state.run else {
            if !state.numbered {
                out.push(Choice::Numbers {
                    a: 0xffff_fffe,
                    b: 0x7fff_fffe,
                    n: u32::MAX,
                });
                out.push(Choice::Numbers { a: 3, b: 1, n: 4 });
            } else {
                for (iss, irs, passive) in [
                    (0xffff_fffe, 0xffff_fffd, false),
                    (0x7fff_ffff, 0xffff_ffff, true),
                ] {
                    out.push(Choice::Open {
                        iss,
                        irs,
                        capacity: 2,
                        passive,
                    });
                }
            }
            return;
        };
        if !run.running() {
            return;
        }
        if run.may_call() {
            out.push(Choice::Send(1));
            out.push(Choice::Close);
        }
        let t = &run.tcb;
        let seqs = [
            t.rcv_nxt,
            t.rcv_nxt.wrapping_add(1),
            t.rcv_nxt.wrapping_sub(1),
            t.right,
        ];
        let acks = [t.snd_una, t.snd_nxt, t.snd_nxt.wrapping_add(1)];
        for seq in seqs {
            for text in [0, 2] {
                for ctl in [Ctl::None, Ctl::Fin] {
                    for ack in acks {
                        let segment = Arriving {
                            seq,
                            ack: Some(ack),
                            ctl,
                            text,
                        };
                        out.push(Choice::Segment {
                            segment,
                            tick: true,
                        });
                    }
                }
            }
            let segment = Arriving {
                seq,
                ack: None,
                ctl: Ctl::Rst,
                text: 0,
            };
            out.push(Choice::Segment {
                segment,
                tick: true,
            });
        }
        for tick in [true, false] {
            let segment = Arriving {
                seq: t.rcv_nxt,
                ack: None,
                ctl: Ctl::Syn,
                text: 0,
            };
            out.push(Choice::Segment { segment, tick });
        }
    }

    fn decode(&self, state: &State, input: &mut Input<'_>) -> Option<Choice> {
        let Some(run) = &state.run else {
            // The numbers and OPEN read zeros from an input that has ended.
            return Some(if !state.numbered {
                Choice::Numbers {
                    a: input.u32(),
                    b: input.u32(),
                    n: input.u32(),
                }
            } else {
                Choice::Open {
                    iss: input.u32(),
                    irs: input.u32(),
                    capacity: 1 + usize::from(input.u8() % 16),
                    passive: input.bool(),
                }
            });
        };
        if input.is_empty() || state.steps >= STEPS || !run.running() {
            return None;
        }
        let op = input.u8() % 16;
        if op == 12 && run.may_call() {
            return Some(Choice::Send(1 + u32::from(input.u8() % 8)));
        }
        if op == 13 && run.may_call() {
            return Some(Choice::Close);
        }
        let segment = segment(input, &run.tcb);
        let tick = input.bool();
        Some(Choice::Segment { segment, tick })
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        state.verdict = match (choice, &mut state.run) {
            (Choice::Numbers { a, b, n }, _) => {
                state.numbered = true;
                numbers(a, b, n)
            }
            (
                Choice::Open {
                    iss,
                    irs,
                    capacity,
                    passive,
                },
                None,
            ) => {
                let (run, opened) = opened(iss, irs, capacity, passive);
                state.run = Some(run);
                opened
            }
            (Choice::Segment { segment, tick }, Some(run)) => {
                state.steps += 1;
                if tick {
                    run.now += INTERVAL;
                }
                run.step(segment)
            }
            (Choice::Send(n), Some(run)) => {
                state.steps += 1;
                run.send(n)
            }
            (Choice::Close, Some(run)) => {
                state.steps += 1;
                run.close()
            }
            (choice, _) => Err(why!("{choice:?} is not a choice here")),
        };
    }

    fn check(&self, state: &State) -> Result<(), Why> {
        state.verdict.clone()
    }

    fn key(&self, state: &State) -> Key {
        let run = state.run.as_ref();
        Key {
            numbered: state.numbered,
            verdict: state.verdict.clone(),
            socket: run.map(|r| {
                (
                    St::of(r.socket.state()).unwrap_or(St::Closed),
                    r.socket.recv_queue(),
                    r.socket.send_queue(),
                )
            }),
            tcb: run.map(|r| {
                let t = &r.tcb;
                let open = t.challenged.is_none_or(|c| r.now >= c + INTERVAL);
                (
                    t.st,
                    [
                        t.iss, t.irs, t.snd_una, t.snd_nxt, t.rcv_nxt, t.right, t.data,
                    ],
                    t.fin_sent,
                    t.peer_fin,
                    t.held.iter().copied().collect(),
                    open,
                )
            }),
        }
    }

    /// Every choice is the environment acting, so each moves the
    /// explorer's clock: a cycle of choices is the environment repeating
    /// itself, not the code spinning. The count is not in the key.
    fn clock(&self, state: &State) -> u64 {
        state.steps as u64
    }
}

pub fn run(data: &[u8]) {
    spec::run(&Seq, data);
}
