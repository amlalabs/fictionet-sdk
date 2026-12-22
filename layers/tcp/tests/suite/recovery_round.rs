//! The RFC 5681 section 4.3 per-RTT budget of a loss recovery episode,
//! driven over an in-memory link with a fixed delay and chosen losses:
//!
//! "until all lost segments in the window of data in question are
//! repaired, the number of segments transmitted in each RTT MUST be no
//! more than half the number of outstanding segments when the loss was
//! detected."
//!
//! Two properties are checked from the wire alone, on every ACK:
//!
//! - liveness: in a loss recovery episode, while a segment that the ACKs
//!   received mark lost (RFC 6675 `IsLost` with SACK, the first
//!   unacknowledged segment after three duplicate ACKs or a partial ACK
//!   without) has never been sent again, and ACKs keep arriving, the
//!   sender transmits within one RTT; and it never goes quiet with such a
//!   segment, leaving it to the retransmission timer;
//! - the cap: in every interval of one RTT (the link's round trip) during
//!   an episode, at most `max(segments / 2, 1)` segments go out, where
//!   `segments` is the number outstanding when the loss was detected.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::FireTimers;
use crate::common::Opens;
use fictionet_layer_tcp::{
    Algorithm, Arenas, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, Recovery, Repair, Run,
    Sack, State, Syns, Tcp, layout, lift_seq, runs_for,
};
use fictionet_proto_tcp::segment::Network;

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;
const AB: Network = Network::V4 {
    source: A,
    destination: B,
};
const BA: Network = Network::V4 {
    source: B,
    destination: A,
};

fn host(bytes: usize, seed: u32) -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs: runs_for(bytes),
        early_runs: runs_for(bytes),
        resets: RESETS,
    };
    let need = layout(&config);
    let rows = (0..need.rows)
        .map(|_| {
            Conn::closed(
                vec![0; need.receive_bytes],
                vec![0; need.send_bytes],
                vec![Run::EMPTY; need.early],
                vec![Run::EMPTY; need.runs],
            )
        })
        .collect();
    let mut key = [0u8; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(
        &config,
        Arenas {
            rows,
            owed: vec![NO_RESET; need.owed],
        },
        key,
    )
    .expect("arenas fit")
}

/// xorshift64: the generated cases.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n.max(1)
    }
}

/// Which data segments the link drops, by segment index (octet offset
/// from ISS + 1 over SMSS) and by which transmission of it this is (0 for
/// the first).
#[derive(Clone, Debug)]
enum Loss {
    /// Every `k`-th first transmission of a segment in `from..to`, starting
    /// at `from + phase`.
    EveryKth {
        k: u64,
        phase: u64,
        from: u64,
        to: u64,
    },
    /// The first transmissions of the segments in the listed ranges.
    Bursts(Vec<(u64, u64)>),
    /// The listed (segment, transmission) pairs.
    Exact(Vec<(u64, u32)>),
    /// Every `k`-th first transmission in `from..to`, and the first
    /// retransmission of every `r`-th of those.
    EveryKthAndResends { k: u64, from: u64, to: u64, r: u64 },
}

impl Loss {
    fn drops(&self, index: u64, nth: u32) -> bool {
        match self {
            Self::EveryKth { k, phase, from, to } => {
                nth == 0 && index >= *from && index < *to && (index - from) % k == phase % k
            }
            Self::Bursts(b) => nth == 0 && b.iter().any(|&(s, e)| index >= s && index < e),
            Self::Exact(v) => v.iter().any(|&(i, n)| i == index && n == nth),
            Self::EveryKthAndResends { k, from, to, r } => {
                let hit = index >= *from && index < *to && (index - from).is_multiple_of(*k);
                let which = if hit { (index - from) / k } else { 0 };
                (nth == 0 && hit) || (nth == 1 && hit && which % r == 0)
            }
        }
    }
}

#[derive(Clone, Debug)]
struct Case {
    algorithm: Algorithm,
    sack: bool,
    /// One-way delay, ms; the RTT is twice this.
    delay: u64,
    /// Segments in the first flight (cwnd forced to this many SMSS).
    flight: u64,
    /// Segments of data in all; more than `flight` means new data waits.
    total: u64,
    loss: Loss,
}

struct Packet {
    at: u64,
    bytes: Vec<u8>,
}

fn seq_of(p: &[u8]) -> u32 {
    u32::from_be_bytes([p[4], p[5], p[6], p[7]])
}

fn ack_of(p: &[u8]) -> u32 {
    u32::from_be_bytes([p[8], p[9], p[10], p[11]])
}

fn header_len(p: &[u8]) -> usize {
    usize::from(p[12] >> 4) * 4
}

fn text_of(p: &[u8]) -> usize {
    p.len() - header_len(p)
}

/// The SACK blocks of an ACK, as wire sequence numbers.
fn sack_of(p: &[u8]) -> Vec<(u32, u32)> {
    let mut out = Vec::new();
    let end = header_len(p);
    let mut i = 20;
    while i < end {
        match p[i] {
            0 => break,
            1 => i += 1,
            kind => {
                let len = usize::from(p[i + 1]);
                if len < 2 {
                    break;
                }
                if kind == 5 {
                    let mut j = i + 2;
                    while j + 8 <= i + len {
                        let l = u32::from_be_bytes([p[j], p[j + 1], p[j + 2], p[j + 3]]);
                        let r = u32::from_be_bytes([p[j + 4], p[j + 5], p[j + 6], p[j + 7]]);
                        out.push((l, r));
                        j += 8;
                    }
                }
                i += len;
            }
        }
    }
    out
}

/// What a run did, as seen on the wire.
#[derive(Debug, Default)]
struct Outcome {
    /// Retransmission timeouts.
    timeouts: u64,
    /// Segment indices dropped at their first transmission.
    dropped: Vec<u64>,
    /// Segment indices sent again while in fast recovery, before any
    /// timeout.
    resent_fast: Vec<u64>,
    /// When the transfer completed, ms.
    done_at: u64,
    /// Whether the link dropped a retransmission.
    resend_lost: bool,
}

/// The sender's view of what the receiver holds, rebuilt from the ACKs it
/// received: the cumulative ACK and the union of the SACK blocks.
struct Board {
    una: u64,
    sacked: Vec<(u64, u64)>,
    dup_acks: u64,
}

impl Board {
    fn add(&mut self, l: u64, r: u64) {
        if l >= r {
            return;
        }
        self.sacked.push((l, r));
        self.sacked.sort_unstable();
        let mut merged: Vec<(u64, u64)> = Vec::new();
        for &(a, b) in &self.sacked {
            match merged.last_mut() {
                Some(last) if a <= last.1 => last.1 = last.1.max(b),
                _ => merged.push((a, b)),
            }
        }
        self.sacked = merged;
    }

    fn prune(&mut self) {
        let una = self.una;
        self.sacked.retain(|&(_, r)| r > una);
        for run in &mut self.sacked {
            run.0 = run.0.max(una);
        }
    }

    fn is_sacked(&self, x: u64) -> bool {
        self.sacked.iter().any(|&(l, r)| x >= l && x < r)
    }

    /// Octets SACKed above `x`.
    fn sacked_above(&self, x: u64) -> u64 {
        self.sacked
            .iter()
            .map(|&(l, r)| if r <= x { 0 } else { r - l.max(x + 1) })
            .sum()
    }

    /// Runs SACKed wholly above `x`.
    fn runs_above(&self, x: u64) -> usize {
        self.sacked.iter().filter(|&&(l, _)| l > x).count()
    }

    /// RFC 6675 section 4, `IsLost` with `DupThresh` 3, for `x` not SACKed.
    fn is_lost(&self, x: u64, mss: u64) -> bool {
        self.sacked_above(x) > 2 * mss || self.runs_above(x) >= 3
    }
}

/// Data segments the link carries from A to B per millisecond.
const RATE: u64 = 20;

/// The two hosts, the link between them and what the checks have seen.
struct Sim<'c> {
    c: &'c Case,
    a: Host,
    b: Host,
    /// Packets on the way to B, with their arrival times.
    ab: Vec<Packet>,
    /// Packets on the way to A.
    ba: Vec<Packet>,
    /// When the A to B link is next free, in units of 1/RATE ms.
    link_free: u64,
    out: Vec<u8>,
    opened: bool,
    mss: u64,
    data: Vec<u8>,
    written: usize,
    got: usize,
    o: Outcome,
    /// Transmissions of each segment index.
    sends: Vec<u32>,
    board: Board,
    /// Highest end the sender has sent, relative to ISS + 1.
    wire_max: u64,
    /// The open episode: its cap and the times of its transmissions.
    episode: Option<(u64, Vec<u64>)>,
    /// The highest end sent when the open episode began: an ACK that reaches
    /// it ends the episode (RFC 6675 section 5, step A).
    recovery_point: u64,
    /// NewReno: the recovery point of the episode the wire shows.
    recover_wire: Option<u64>,
    /// Since when a segment marked lost has not been sent again while
    /// the sender sent nothing.
    owed_since: Option<u64>,
    timed_out: bool,
    /// The shortest round trip: twice the delay.
    rtt: u64,
    /// The longest: with a whole first flight queued at the link.
    rtt_max: u64,
}

impl<'c> Sim<'c> {
    fn new(c: &'c Case) -> Self {
        let bytes = 4 << 20;
        let mut a = host(bytes, 11);
        let mut b = host(bytes, 22);
        b.rows[0]
            .open_passive(80, fictionet_layer_tcp::Bound::Any, 1)
            .unwrap();
        b.rows[0].set_timestamps(false);
        b.rows[0].set_congestion_control(c.algorithm);
        let ends = Ends {
            network: AB,
            local_port: 10000,
            remote_port: 80,
        };
        a.connect(0, ends, 1).unwrap();
        a.rows[0].set_timestamps(false);
        a.rows[0].set_congestion_control(c.algorithm);
        Self {
            c,
            a,
            b,
            ab: Vec::new(),
            ba: Vec::new(),
            link_free: 0,
            out: vec![0u8; 70000],
            opened: false,
            mss: 0,
            data: Vec::new(),
            written: 0,
            got: 0,
            o: Outcome::default(),
            sends: Vec::new(),
            board: Board {
                una: 0,
                sacked: Vec::new(),
                dup_acks: 0,
            },
            wire_max: 0,
            episode: None,
            recovery_point: 0,
            recover_wire: None,
            owed_since: None,
            timed_out: false,
            rtt: 2 * c.delay,
            rtt_max: 2 * c.delay + c.flight.div_ceil(RATE) + 2,
        }
    }

    /// Everything A sends now; answers whether it sent data.
    fn pull_a(&mut self, now: u64) -> Result<bool, String> {
        let mut sent = false;
        loop {
            let una = self.a.rows[0].incarnation.send.una;
            let iss1 = self.a.rows[0].incarnation.send.iss + 1;
            let fast = self.a.rows[0].incarnation.congestion.recovery == Recovery::Fast;
            let Some((n, _)) = crate::common::pull(&mut self.a, &mut self.out, now) else {
                break;
            };
            let p = self.out[..n].to_vec();
            let text = text_of(&p) as u64;
            let mut drop = false;
            if self.opened && text > 0 {
                sent = true;
                let mss = self.mss;
                let start = lift_seq(una, seq_of(&p)) - iss1;
                let end = start + text;
                let first = start / mss;
                let last = (end - 1) / mss;
                let nth = self.sends[first as usize];
                drop = self.c.loss.drops(first, nth);
                if drop && nth == 0 {
                    self.o.dropped.push(first);
                }
                for k in first..=last {
                    self.sends[k as usize] += 1;
                }
                if drop && nth > 0 {
                    self.o.resend_lost = true;
                }
                if nth > 0 && fast && self.o.timeouts == 0 {
                    self.o.resent_fast.push(first);
                }
                self.wire_max = self.wire_max.max(end);
                if let Some((cap, times)) = &mut self.episode {
                    times.push(now);
                    let since = (now + 1).saturating_sub(self.rtt);
                    let in_rtt = times.iter().filter(|&&t| t >= since).count() as u64;
                    if in_rtt > *cap {
                        return Err(format!(
                            "{in_rtt} segments sent in one RTT ({} ms) up to t={now}, \
                             more than half the segments outstanding at the loss ({cap})",
                            self.rtt
                        ));
                    }
                }
            }
            // The link sends RATE segments a millisecond, one after another.
            let slot = self.link_free.max(now * RATE);
            self.link_free = slot + 1;
            if !drop {
                self.ab.push(Packet {
                    at: slot.div_ceil(RATE) + self.c.delay,
                    bytes: p,
                });
            }
        }
        Ok(sent)
    }

    /// Everything B sends now, each segment answered on its own.
    fn pull_b(&mut self, now: u64) {
        while let Some((n, _)) = crate::common::pull(&mut self.b, &mut self.out, now) {
            self.ba.push(Packet {
                at: now + self.c.delay,
                bytes: self.out[..n].to_vec(),
            });
        }
    }

    /// An ACK arrives at A: the wire's scoreboard and episode follow it.
    fn ack_to_a(&mut self, p: &[u8], now: u64) -> Result<(), String> {
        let iss1 = self.a.rows[0].incarnation.send.iss + 1;
        let una = self.a.rows[0].incarnation.send.una;
        let was_fast = self.a.rows[0].incarnation.congestion.recovery == Recovery::Fast;
        self.a.take(&BA, p, Syns::Taken, now);
        if !self.opened {
            return Ok(());
        }
        let board = &mut self.board;
        let ack = lift_seq(una, ack_of(p)).saturating_sub(iss1);
        let carries = text_of(p) > 0;
        if ack > board.una {
            if self.recover_wire.is_some_and(|r| ack >= r) {
                self.recover_wire = None;
            }
            board.una = ack;
            board.dup_acks = 0;
            board.prune();
        } else if ack == board.una && !carries && self.wire_max > ack {
            board.dup_acks += 1;
            if board.dup_acks == 3 && self.recover_wire.is_none() {
                self.recover_wire = Some(self.wire_max);
            }
        }
        for (l, r) in sack_of(p) {
            let l = lift_seq(una, l).saturating_sub(iss1);
            let r = lift_seq(una, r).saturating_sub(iss1);
            board.add(l.max(board.una), r);
        }
        let fast = self.a.rows[0].incarnation.congestion.recovery == Recovery::Fast;
        // RFC 5681 section 4.3 limits the sender "until all lost segments in
        // the window of data in question are repaired", to "half the number
        // of outstanding segments when the loss was detected". The ACK of the
        // recovery point ends that window. A sender still in recovery after
        // it is in a second one, for a loss in the next window, with a limit
        // of its own; the segment at SND.UNA must be lost by what the ACKs say
        // (RFC 6675 section 5, step 2). From that ACK on only the second limit
        // is checked: nothing of the first recovery is sent after it.
        let again = fast && was_fast && ack >= self.recovery_point;
        if again && !board.is_lost(board.una, self.mss) {
            return Err(format!(
                "t={now}: still in recovery after the ACK of the recovery point, {ack}, \
                 with no segment lost at SND.UNA"
            ));
        }
        if (fast && !was_fast) || again {
            // Outstanding segments when the loss was detected.
            let segments = (self.wire_max - board.una).div_ceil(self.mss);
            self.episode = Some(((segments / 2).max(1), Vec::new()));
            self.recovery_point = self.wire_max;
        }
        if !fast {
            self.episode = None;
        }
        Ok(())
    }

    /// RFC 6675 section 4, `SetPipe`, from the wire's scoreboard: each
    /// segment not SACKed counts once unless it is lost, and once more when
    /// it was sent again.
    fn pipe(&self) -> u64 {
        let mss = self.mss;
        let board = &self.board;
        let mut pipe = 0;
        let mut seg = board.una / mss;
        while seg * mss < self.wire_max {
            let start = seg * mss;
            if !board.is_sacked(start) {
                let lost = board.is_lost(start, mss);
                if !lost {
                    pipe += mss;
                }
                if self.sends[seg as usize] > 1 {
                    pipe += mss;
                }
            }
            seg += 1;
        }
        pipe
    }

    /// The first segment the ACKs mark lost that went only once.
    fn owed(&self) -> Option<u64> {
        lost_unsent(
            &self.board,
            &self.sends,
            self.mss,
            self.wire_max,
            self.c.sack,
            self.recover_wire,
        )
    }

    fn step(&mut self, now: u64) -> Result<bool, String> {
        self.a.fire_timers(now);
        self.b.fire_timers(now);
        let recovery = self.a.rows[0].incarnation.congestion.recovery;
        if recovery == Recovery::Timeout && !self.timed_out {
            self.o.timeouts += 1;
        }
        self.timed_out = recovery == Recovery::Timeout;
        if !self.opened
            && self.a.rows[0].incarnation.state == State::Established
            && self.b.rows[0].incarnation.state == State::Established
        {
            self.opened = true;
            if !self.c.sack {
                for h in [&mut self.a, &mut self.b] {
                    h.rows[0].incarnation.agreed.sack = Sack::Off;
                    h.rows[0].incarnation.congestion.repair = Repair::Partial;
                }
            }
            self.mss = self.a.rows[0].incarnation.agreed.send_mss;
            let total = (self.c.total * self.mss) as usize;
            self.data = (0..total).map(|i| (i * 7 + i / 251) as u8).collect();
            self.sends = vec![0; self.c.total as usize + 1];
            self.a.rows[0].incarnation.congestion.cwnd = self.c.flight * self.mss;
            self.a.rows[0].incarnation.congestion.ssthresh = u64::MAX / 4;
        }
        if self.opened
            && self.written < self.data.len()
            && self.a.rows[0].incarnation.state == State::Established
        {
            let room = self.a.rows[0].send_buffer.room();
            let n = room.min(self.data.len() - self.written);
            if n > 0 {
                let from = self.written;
                crate::common::row_send(&mut self.a, 0, &self.data[from..from + n]).unwrap();
                self.written += n;
            }
        }
        let mut sent = self.pull_a(now)?;
        // Deliveries due now, each answered at once.
        let mut i = 0;
        while i < self.ab.len() {
            if self.ab[i].at <= now {
                let p = self.ab.remove(i);
                self.b.take(&AB, &p.bytes, Syns::Taken, now);
                self.pull_b(now);
            } else {
                i += 1;
            }
        }
        let mut i = 0;
        while i < self.ba.len() {
            if self.ba[i].at <= now {
                let p = self.ba.remove(i);
                self.ack_to_a(&p.bytes, now)?;
                let sent_now = self.pull_a(now)?;
                sent |= sent_now;
                if !self.opened {
                    continue;
                }
                // Liveness, from what the ACKs told the sender, in an
                // episode.
                if sent_now || self.a.rows[0].incarnation.congestion.recovery != Recovery::Fast {
                    self.owed_since = None;
                    continue;
                }
                match (self.owed(), self.owed_since) {
                    (Some(_), None) => self.owed_since = Some(now),
                    (Some(seg), Some(since)) if now > since + self.rtt_max => {
                        return Err(format!(
                            "t={now}: ACKs arrived for {} ms (more than one RTT, at most {} \
                             ms) while segment {seg} was marked lost and never sent again, \
                             and nothing went",
                            now - since,
                            self.rtt_max
                        ));
                    }
                    (None, _) => self.owed_since = None,
                    _ => {}
                }
            } else {
                i += 1;
            }
        }
        if sent {
            self.owed_since = None;
        }
        self.pull_b(now);
        // B reads.
        let (x, y) = self.b.rows[0].readable();
        let n = x.len() + y.len();
        if n > 0 {
            let got = self.got;
            if x != &self.data[got..got + x.len()] || y != &self.data[got + x.len()..got + n] {
                return Err(format!("t={now}: data differs at {got}"));
            }
            self.got += n;
            self.b.rows[0].consume(n);
        }
        if self.opened && !self.data.is_empty() && self.got == self.data.len() {
            self.o.done_at = now;
            return Ok(true);
        }
        // With SACK, RFC 6675 section 5 step (C) sends only while "cwnd -
        // pipe >= 1 SMSS" (cwnd is ssthresh in recovery, step 4.2): when the
        // pipe holds lost segments not yet known lost, the timer repairs.
        if let Some(since) = self.owed_since
            && self.ab.is_empty()
            && self.ba.is_empty()
            && self.a.rows[0].incarnation.congestion.recovery == Recovery::Fast
            && !(self.c.sack
                && self.a.rows[0].incarnation.congestion.ssthresh < self.pipe() + self.mss)
        {
            let a = &self.a.rows[0];
            return Err(format!(
                "t={now}: the sender went quiet since t={since} with segment {:?} marked \
                 lost and never sent again: only the retransmission timer can repair it \
                 (una {}, cwnd {}, ssthresh {}, recovery {:?})",
                self.owed(),
                self.board.una,
                a.incarnation.congestion.cwnd,
                a.incarnation.congestion.ssthresh,
                a.incarnation.congestion.recovery
            ));
        }
        Ok(false)
    }
}

/// Runs one transfer; answers what happened or the first broken property.
fn run(c: &Case) -> Result<Outcome, String> {
    let mut sim = Sim::new(c);
    for now in 1..300_000u64 {
        if sim.step(now)? {
            return Ok(sim.o);
        }
    }
    // A lost retransmission is repaired by the retransmission timer (RFC
    // 6675 section 5.1, RFC 6582 section 4.1), and the timer backs off
    // until a fresh RTT sample: such a transfer may outlast the run.
    if sim.o.resend_lost {
        return Ok(sim.o);
    }
    Err(format!(
        "stalled: {} of {} octets, una {}, {} timeouts",
        sim.got,
        sim.data.len(),
        sim.board.una,
        sim.o.timeouts
    ))
}

/// The first segment the ACKs mark lost that went only once.
fn lost_unsent(
    board: &Board,
    sends: &[u32],
    mss: u64,
    wire_max: u64,
    sack: bool,
    recover_wire: Option<u64>,
) -> Option<u64> {
    if sack {
        // RFC 6675 section 4, IsLost with DupThresh 3.
        let mut x = board.una;
        while x < wire_max {
            let seg = x / mss;
            let start = seg * mss;
            if !board.is_sacked(start) && sends[seg as usize] == 1 && board.is_lost(start, mss) {
                return Some(seg);
            }
            x = start + mss;
        }
        None
    } else {
        // RFC 6582: three duplicate ACKs, or a partial ACK of an episode.
        let seg = board.una / mss;
        let lost = board.dup_acks >= 3 || recover_wire.is_some_and(|r| board.una < r);
        (lost && board.una < wire_max && sends[seg as usize] == 1).then_some(seg)
    }
}

fn check(c: &Case) -> Outcome {
    match run(c) {
        Ok(o) => o,
        Err(e) => panic!("{c:?}: {e}"),
    }
}

/// The goodput bench's 10M/200ms trace in small: a flight of 500
/// segments, every third lost, new data waiting. Every hole is repaired by
/// fast retransmit, and no retransmission timeout fires.
fn every_third(algorithm: Algorithm, sack: bool) {
    let c = Case {
        algorithm,
        sack,
        delay: 25,
        flight: 500,
        total: 1500,
        loss: Loss::EveryKth {
            k: 3,
            phase: 1,
            from: 0,
            to: 500,
        },
    };
    let o = check(&c);
    assert_eq!(o.timeouts, 0, "{c:?}: a retransmission timeout fired");
    for seg in &o.dropped {
        assert!(
            o.resent_fast.contains(seg),
            "{c:?}: segment {seg} was not sent again by fast retransmit"
        );
    }
}

#[test]
fn every_third_lost_sack_reno() {
    every_third(Algorithm::Reno, true);
}

#[test]
fn every_third_lost_newreno() {
    every_third(Algorithm::Reno, false);
}

#[test]
fn every_third_lost_sack_cubic() {
    every_third(Algorithm::Cubic, true);
}

#[test]
fn every_third_lost_newreno_cubic() {
    every_third(Algorithm::Cubic, false);
}

/// One generated case.
fn generated(seed: u64) -> Case {
    let mut r = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let flight = 8 + r.below(400);
    let sack = r.below(4) != 0;
    let algorithm = if r.below(3) == 0 {
        Algorithm::Cubic
    } else {
        Algorithm::Reno
    };
    let total = if r.below(2) == 0 {
        flight
    } else {
        flight * (2 + r.below(3))
    };
    // Half the outstanding segments: the budget.
    let budget = (flight / 2).max(1);
    let loss = match r.below(7) {
        0 => {
            let k = 2 + r.below(6);
            Loss::EveryKth {
                k,
                phase: r.below(k),
                from: r.below(flight / 4 + 1),
                to: flight,
            }
        }
        1 => {
            let mut b = Vec::new();
            for _ in 0..1 + r.below(4) {
                let s = r.below(flight);
                b.push((s, s + 1 + r.below(8)));
            }
            Loss::Bursts(b)
        }
        // Tail losses.
        2 => Loss::Bursts(vec![(flight - 1 - r.below(flight.min(6)), flight)]),
        // Lost retransmissions.
        3 => Loss::EveryKthAndResends {
            k: 2 + r.below(4),
            from: r.below(flight / 4 + 1),
            to: flight,
            r: 1 + r.below(5),
        },
        // As many holes as the budget, or one more.
        4 | 5 => {
            let holes = budget + u64::from(r.below(5) == 4);
            let holes = holes.min(flight - 1);
            // Spread over the flight, the first segment kept.
            let mut v: Vec<(u64, u32)> = (0..holes)
                .map(|h| (1 + h * (flight - 1) / holes, 0))
                .collect();
            v.dedup();
            Loss::Exact(v)
        }
        _ => {
            let mut v = Vec::new();
            for _ in 0..1 + r.below(flight / 3 + 1) {
                v.push((r.below(flight), 0));
            }
            Loss::Exact(v)
        }
    };
    Case {
        algorithm,
        sack,
        delay: 2 + r.below(40),
        flight,
        total,
        loss,
    }
}

/// Liveness and the per-RTT cap over generated loss patterns (every k-th,
/// bursts, tail losses, lost retransmissions, holes equal to the budget
/// and one more, with and without new data waiting, SACK and NewReno, Reno
/// and CUBIC), fixed seeds.
#[test]
fn liveness_and_cap_over_loss_patterns() {
    for seed in 1..=5000 {
        let c = generated(seed);
        if let Err(e) = run(&c) {
            panic!("seed {seed}: {c:?}: {e}");
        }
    }
}

#[test]
fn sack_loss_enters_recovery_even_when_the_ack_window_changes() {
    use fictionet_layer_tcp::{ACK, wire};
    use fictionet_proto_tcp::segment::{self, Outgoing, SackBlock, Summary};

    let case = Case {
        loss: Loss::Exact(Vec::new()),
        ..generated(81)
    };
    assert!(case.sack);
    let mut sim = Sim::new(&case);
    let mut now = 1;
    while !sim.opened
        || sim.a.rows[0].incarnation.send.max - sim.a.rows[0].incarnation.send.una < 4 * sim.mss
    {
        sim.step(now).expect("establish and send the flight");
        now += 1;
        assert!(now < 1_000);
    }
    let row = &sim.a.rows[0];
    let una = row.incarnation.send.una;
    let mss = row.incarnation.congestion.mss;
    assert_eq!(row.incarnation.agreed.sack, Sack::On);
    assert_eq!(row.incarnation.congestion.recovery, Recovery::None);
    assert!(row.incarnation.congestion.duplicate_acks < 3);
    let mut options = Summary::absent();
    options.sack[0] = SackBlock {
        left: wire(una + mss),
        right: wire(una + 4 * mss),
    };
    options.sack_len = 1;
    let ack = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: wire(row.incarnation.recv.next),
        acknowledgment: wire(una),
        flags: ACK,
        window: row.incarnation.last_rx_ack_window.saturating_sub(1),
        urgent: 0,
        options,
    };
    let n = segment::header_len(&BA, &ack, 0, 0).expect("SACK header");
    assert!(segment::write(&BA, &ack, &[], n, &mut sim.out[..n]));
    sim.a.take(&BA, &sim.out[..n], Syns::Taken, now);
    let row = &sim.a.rows[0];
    assert_eq!(row.incarnation.congestion.recovery, Recovery::Fast);
    assert!(row.incarnation.congestion.duplicate_acks < 3);

    // Keep the recovery flight, and give the RTT estimator identical send
    // and ACK clock readings before the repair goes: the round it starts
    // lasts the SRTT as it stands at that send, floored at one millisecond.
    let row = &mut sim.a.rows[0];
    row.incarnation.rtt = fictionet_core::rtt::Tcp::new(&row.incarnation.rtt_config);
    fictionet_core::rtt::Tcp::observe(
        &row.incarnation.rtt_config,
        &mut row.incarnation.rtt,
        &fictionet_core::rtt::TcpSample {
            sent_at: now,
            acknowledged_at: now,
            retransmitted: false,
            timestamp_disambiguated: false,
        },
    );
    assert_eq!(row.incarnation.rtt.smoothed_rtt(), Some(0));
    let (n, _) =
        crate::common::pull(&mut sim.a, &mut sim.out, now).expect("retransmit the lost segment");
    assert!(text_of(&sim.out[..n]) > 0);
    assert_eq!(seq_of(&sim.out[..n]), wire(una));
    let previous = sim.a.rows[0].incarnation.send_cold.ep_seg_sent;
    assert!(previous > 0);

    let elapsed_ack = Outgoing {
        options: Summary::absent(),
        ..ack
    };
    let n = segment::header_len(&BA, &elapsed_ack, 0, 0).expect("ACK header");
    assert!(segment::write(&BA, &elapsed_ack, &[], n, &mut sim.out[..n]));
    sim.a.take(&BA, &sim.out[..n], Syns::Taken, now);
    assert_eq!(sim.a.rows[0].incarnation.send_cold.ep_seg_sent, previous);

    sim.a.take(&BA, &sim.out[..n], Syns::Taken, now + 1);
    assert_eq!(sim.a.rows[0].incarnation.send_cold.ep_seg_sent, 0);
}

/// The budget exactly spent on the holes, new data waiting: every other
/// segment of a flight lost.
#[test]
fn holes_equal_budget() {
    for (sack, algorithm) in [
        (true, Algorithm::Reno),
        (false, Algorithm::Reno),
        (true, Algorithm::Cubic),
    ] {
        for extra in [0, 1] {
            let flight = 200;
            let mut v: Vec<(u64, u32)> = (0..100).map(|h| (1 + 2 * h, 0)).collect();
            if extra == 1 {
                v.push((flight - 2, 0));
            }
            v.sort_unstable();
            v.dedup();
            check(&Case {
                algorithm,
                sack,
                delay: 10,
                flight,
                total: 3 * flight,
                loss: Loss::Exact(v),
            });
        }
    }
}

/// Generated cases where the ACK that ends one recovery starts the next.
#[test]
fn a_second_recovery_has_its_own_limit() {
    for seed in [7799, 13817, 16107, 44713] {
        check(&generated(seed));
    }
}
