//! A closed window and a slow device.
//!
//! The host, alone, has text waiting for a peer whose window is zero. The
//! peer goes on sending segments that are owed an ACK, and the device takes
//! only a frame or two in a poll. RFC 9293 3.8.6.1: the host "SHOULD send the
//! first zero-window probe when a zero window has existed for the
//! retransmission timeout period", whatever else it has to send.

use std::net::SocketAddr;

use super::frames::{self, Seg};
use super::judge::{Finding, Level, Who, finding};
use super::neighbors::{NEIGHBOR_MAC, PORT, asked_for, link_address, meet, neighbor};
use super::plan::{Rng, Scenario};
use crate::scenarios::{SUBJECT_MAC, subject_ip};
use crate::sendcases::is_probe;
use crate::stack::{Stack, TcpOptions};
use crate::wire::{self, Packet, Transport, flag};

/// The host's port.
const HOST_PORT: u16 = 2000;
/// When a probe is late, by how many there are, from when the window closed:
/// the first is due after the retransmission timeout, one second here (RFC
/// 6298 2.1 and 2.4), and the interval doubles.
const LATE_US: [i64; 2] = [3_000_000, 8_000_000];

/// What the peer sends that is owed an ACK.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Owed {
    /// An octet it sent before (RFC 9293 3.10.7.4, first check).
    Old,
    /// An octet past a gap (RFC 5681 4.2).
    Ahead,
    /// Two segments of new text (RFC 9293 3.8.6.3).
    New,
}

/// The peer, the device and the time.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShutWindow {
    /// IPv6 or IPv4.
    pub v6: bool,
    /// The octets the peer takes before its window is zero.
    pub window: u16,
    /// The frames the device takes in a poll.
    pub room: usize,
    /// What the peer sends before a poll, and before every how many.
    pub owed: Owed,
    /// See `owed`.
    pub every: u32,
    /// The time between two polls (µs).
    pub gap_us: i64,
    /// How long an answer of the peer takes (µs).
    pub answer_us: i64,
}

/// `s` with a closed window in one scenario of five, from a draw of its own.
pub(super) fn draw(mut s: Scenario) -> Scenario {
    let mut r = Rng::new(s.seed ^ 0x0f19_2027_0101_0019);
    if !r.chance(20) {
        return s;
    }
    s.shut_window = Some(ShutWindow {
        v6: r.chance(50),
        window: if r.chance(20) {
            0
        } else {
            r.range(1, 3000) as u16
        },
        room: r.pick(&[1, 1, 1, 2]),
        owed: r.pick(&[Owed::Old, Owed::Ahead, Owed::New]),
        every: r.pick(&[1, 1, 1, 2]),
        gap_us: r.log(1000, 30_000) as i64,
        answer_us: r.log(20, 30_000) as i64,
    });
    s
}

/// The peer's side of the connection.
struct Peer {
    v6: bool,
    snd_nxt: u32,
    rcv_nxt: u32,
    /// The octets it still takes.
    window: u16,
}

impl Peer {
    /// A segment of `len` octets at `seq`.
    fn segment(&self, seq: u32, flags: u8, len: usize) -> Vec<u8> {
        let (from, to) = (neighbor(self.v6, 0), subject_ip(self.v6));
        let seg = Seg {
            sport: PORT,
            dport: HOST_PORT,
            seq,
            ack: self.rcv_nxt,
            flags,
            window: self.window,
            payload: vec![7; len],
            options: Vec::new(),
        };
        let packet = frames::ip_packet(
            from,
            to,
            6,
            &frames::tcp(from, to, &seg),
            frames::Ip4::default(),
        );
        frames::ethernet(NEIGHBOR_MAC, SUBJECT_MAC, &packet)
    }

    fn ack(&self) -> Vec<u8> {
        self.segment(self.snd_nxt, flag::ACK, 0)
    }

    /// The segments `owed` names.
    fn owes(&mut self, owed: Owed) -> Vec<Vec<u8>> {
        const TEXT: usize = 1000;
        match owed {
            Owed::Old => vec![self.segment(self.snd_nxt.wrapping_sub(1), flag::ACK, 1)],
            Owed::Ahead => vec![self.segment(self.snd_nxt.wrapping_add(1), flag::ACK, 1)],
            Owed::New => (0..2)
                .map(|_| {
                    let segment = self.segment(self.snd_nxt, flag::ACK, TEXT);
                    self.snd_nxt = self.snd_nxt.wrapping_add(TEXT as u32);
                    segment
                })
                .collect(),
        }
    }

    /// Its answer to a segment of the host, if it has one.
    fn answers(&mut self, t: &wire::Tcp) -> Option<Vec<u8>> {
        if t.has(flag::SYN) {
            self.rcv_nxt = t.seq.wrapping_add(1);
            let iss = self.snd_nxt.wrapping_sub(1);
            return Some(self.segment(iss, flag::SYN | flag::ACK, 0));
        }
        let asks = is_probe(t, self.rcv_nxt);
        if t.seq == self.rcv_nxt {
            let taken = self.window.min(t.payload.len() as u16);
            self.rcv_nxt = self.rcv_nxt.wrapping_add(u32::from(taken));
            self.window -= taken;
        }
        asks.then(|| self.ack())
    }
}

/// When the window was closed for `host`, and when it probed it, until the
/// last time a probe may take. `None` of a stack whose device cannot be
/// slowed.
fn run(shut: &ShutWindow, host: &mut dyn Stack) -> Option<(Option<i64>, Vec<i64>)> {
    let mut now = meet(shut.v6, 1, host);
    if !host.device_room(shut.room) {
        return None;
    }
    let mut peer = Peer {
        v6: shut.v6,
        snd_nxt: 1001,
        rcv_nxt: 0,
        window: shut.window,
    };
    let to = neighbor(shut.v6, 0);
    let socket = host.tcp_socket(&TcpOptions::default());
    if host
        .tcp_connect(socket, SocketAddr::new(to, PORT), HOST_PORT)
        .is_err()
    {
        return Some((None, Vec::new()));
    }
    let mut answers: Vec<(i64, Vec<u8>)> = Vec::new();
    let (mut closed, mut probes) = (None, Vec::new());
    let end = now + 2 * LATE_US[1];
    for poll in 0_u32.. {
        if now > closed.map_or(end, |at: i64| at + LATE_US[1]) {
            break;
        }
        for (_, frame) in answers.extract_if(.., |(at, _)| *at <= now) {
            host.receive(frame);
        }
        let is_closed = closed.is_some_and(|at| at <= now);
        if is_closed && poll.is_multiple_of(shut.every) {
            for frame in peer.owes(shut.owed) {
                host.receive(frame);
            }
        }
        host.tcp_recv(socket, &mut [0; 4000]);
        host.tcp_send(socket, &[7; 4000]);
        let mut sent = Vec::new();
        host.poll(now, &mut sent);
        for frame in &sent {
            if let Some(to) = asked_for(frame) {
                answers.push((now + shut.answer_us, link_address(to, false)));
            }
            let Some(Packet::Ip(ip)) = wire::parse(frame).map(|f| f.packet) else {
                continue;
            };
            let Transport::Tcp(t) = ip.transport else {
                continue;
            };
            if is_closed && is_probe(&t, peer.rcv_nxt) {
                probes.push(now);
            }
            if let Some(answer) = peer.answers(&t) {
                answers.push((now + shut.answer_us, answer));
                if peer.window == 0 {
                    closed = closed.or(Some(now + shut.answer_us));
                }
            }
        }
        now += shut.gap_us;
    }
    Some((closed, probes))
}

/// What is wrong with the probes of `host`.
#[must_use]
pub fn judge(shut: &ShutWindow, host: &mut dyn Stack) -> Option<Finding> {
    let (closed, probes) = run(shut, host)?;
    let (level, why) = match closed {
        None => (
            Level::Must,
            format!("the text never filled a window of {}", shut.window),
        ),
        Some(closed) => {
            let late = (0..).zip(LATE_US).find(|(n, late)| {
                let probe: Option<&i64> = probes.get(*n);
                probe.is_none_or(|at| at - closed > *late)
            });
            let (n, late) = late?;
            let level = if probes.is_empty() {
                Level::Must
            } else {
                Level::Should
            };
            let why = format!(
                "the window closed at {closed} us with text waiting, and {n} probes went in {} s",
                late / 1_000_000
            );
            (level, why)
        }
    };
    Some(finding(
        "window-not-probed",
        "RFC 9293 3.8.6.1 (MUST-36; the first probe after the retransmission timeout, SHLD-29, and then at intervals that double, SHLD-30)",
        level,
        Who::Subject,
        "shut window".into(),
        why,
    ))
}

#[cfg(test)]
mod tests {
    use super::super::plan::{DrawSettings, generate};

    #[test]
    fn the_draw_adds_a_closed_window_and_changes_nothing_else() {
        // By what the peer sends and by family, on a device with room for one.
        let mut n = [[0; 2]; 3];
        let before = DrawSettings {
            round21: true,
            ..DrawSettings::default()
        };
        for seed in 19_000_001..19_002_001 {
            let mut s = generate(seed, 300, &DrawSettings::default());
            if let Some(shut) = s.shut_window.take() {
                let room_for_one = shut.room == 1;
                n[shut.owed as usize][usize::from(shut.v6)] += usize::from(room_for_one);
            }
            assert_eq!(
                format!("{:?}", generate(seed, 300, &before)),
                format!("{s:?}")
            );
        }
        assert!(n.iter().flatten().all(|n| *n >= 20), "{n:?}");
    }
}
