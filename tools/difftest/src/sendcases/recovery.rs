//! Loss and order: one path and one receiver for every sender.
//!
//! Each case is a path with a fixed delay that loses chosen segments, holds
//! them back, or loses ACKs. The stack under test and Linux send the same
//! stream over it to the same receiver, which acknowledges as Linux does:
//! every second segment, and at once when a segment is out of order, fills a
//! gap or came before, with the newest SACK block first (RFC 2018 4) and a
//! report of a duplicate (RFC 2883). The rules on every frame decide whether
//! a run passes. What no rule has a number for is measured, and read beside
//! Linux: see [`Measured`].

mod ecn;

use std::fmt::Write as _;
use std::net::IpAddr;

use super::{Case, OnLinux, Open, Remote, Script, Send, seq_lt};
use crate::dst::frames;
use crate::dst::plan::Rng;
use crate::probe::HARNESS_IP;
use crate::scenarios::SUBJECT_MAC;
use crate::stack::Congestion;
use crate::wire::{Tcp, flag};
use fictionet_difftest_guest::{GUEST_MAC, GUEST_V4};

/// The path's delay, one way (µs): a round trip of 100 ms.
const DELAY_US: i64 = 50_000;
/// A round trip (µs).
const ROUND_US: i64 = 2 * DELAY_US;
/// How long the receiver waits for a second segment (µs).
const ACK_DELAY_US: i64 = 40_000;
/// What the receiver offers: about 90 segments, which every sender fills.
const WINDOW: u32 = 128 * 1024;
/// How long a transfer may take (µs).
const LIMIT_US: i64 = 60_000_000;

/// What the path does, by the order of the data segments' first sending
/// (from 1) or of the receiver's ACKs (from 1).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Fault {
    /// Segment `nth` lost the first `times` times it goes.
    Lost { nth: u32, times: u32 },
    /// `count` segments in a row from `nth`, lost the first time.
    Burst { nth: u32, count: u32 },
    /// The last `count` segments of the stream, lost the first `times` times.
    End { count: u32, times: u32 },
    /// Segment `nth` marked as from a full queue the first time it goes (CE,
    /// RFC 3168 5), and every `every`th after it, when there is one.
    Marked { nth: u32, every: Option<u32> },
    /// Segment `nth` held back the first time.
    Late { nth: u32, by_us: i64 },
    /// Every segment from `nth` on that goes within `for_us` of it, held
    /// until then: the path stands still.
    Still { nth: u32, for_us: i64 },
    /// One segment in `every` of `count` from `nth`, held back.
    LateEvery {
        nth: u32,
        count: u32,
        every: u32,
        by_us: i64,
    },
    /// One segment in `every` from `nth`, lost the first time.
    LostEvery { nth: u32, every: u32 },
    /// `count` ACKs from `nth`, lost for two round trips at most: a timer
    /// that backs off would have the path lose each of its resends.
    AcksLost { nth: u32, count: u32 },
    /// `count` ACKs from `nth`, each twice.
    AcksTwice { nth: u32, count: u32 },
    /// Every segment that goes within `for_us` of segment `nth`, lost.
    Gone { nth: u32, for_us: i64 },
    /// From the `sending`th sending of segment `nth` on, packets over `mtu`
    /// octets are refused (RFC 1191 4, a Destination Unreachable, which names
    /// the size unless the router `is_old`).
    Refused {
        nth: u32,
        sending: u32,
        mtu: usize,
        is_old: bool,
    },
}

/// The slowest link each way, in bits a second, and the octets that wait
/// for it toward the receiver.
#[derive(Debug, Clone, Copy)]
struct Rates {
    data: i64,
    acks: i64,
    queue: i64,
}

/// The links of a path without slow ones. They space a burst alike for every
/// sender, the one whose segments all leave at one instant too.
const LINK: Rates = Rates {
    data: 100_000_000,
    acks: 100_000_000,
    queue: 1 << 30,
};

/// What a sender did on a path, as the harness saw it.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct Measured {
    /// From the first octet sent to the last received.
    pub whole_ms: i64,
    /// The longest time without a data segment.
    pub silent_ms: i64,
    /// The longest time from a loss to the lost octets' next sending.
    pub repaired_ms: i64,
    /// How often the octets on the path, the most in each round trip, fell
    /// by 15% or more.
    pub cuts: u32,
    /// Data segments that went again.
    pub resent: u32,
    /// Those whose octets were not lost the time before.
    pub needless: u32,
    /// The data segments that ended that silence, until the next ACK.
    pub then: u32,
    /// The most octets on the path in each round trip, in full segments.
    pub flight: Vec<u32>,
}

impl std::fmt::Display for Measured {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{:>6} ms, silent {:>5} then {:>3}, repaired after {:>5}, cuts {:>2}, resent {:>3}, needless {:>3}, flight",
            self.whole_ms,
            self.silent_ms,
            self.then,
            self.repaired_ms,
            self.cuts,
            self.resent,
            self.needless
        )?;
        self.flight.iter().try_for_each(|n| write!(f, " {n}"))
    }
}

/// How often `flight` fell by 15% or more, a fall over several round trips
/// counted once.
fn cuts(flight: &[u32]) -> u32 {
    let (mut cuts, mut falling) = (0, false);
    for pair in flight.windows(2) {
        if pair[1] * 100 <= pair[0] * 85 {
            cuts += u32::from(!falling);
            falling = true;
        } else if pair[1] >= pair[0] {
            falling = false;
        }
    }
    cuts
}

/// A data segment the sender sent.
#[derive(Debug, Clone, Copy)]
struct Sent {
    at: i64,
    start: u64,
    end: u64,
    lost: bool,
}

/// What is on its way.
enum What {
    /// A data segment, and whether the path marked it.
    Segment(Tcp, bool),
    /// An ACK or an ICMP message, and the octets the sender learns of.
    Frame(Vec<u8>, u64),
    /// An ACK that is lost.
    Lost(Vec<u8>),
}

/// The path, the receiver behind it, and what was seen.
struct Path<'a> {
    faults: &'a [Fault],
    rates: Rates,
    /// When the data link and the ACK link are free.
    free: [i64; 2],
    way: Vec<(i64, u64, What)>,
    order: u64,
    /// The octets of a full segment, and of the stream.
    full: u64,
    total: u64,
    /// Each data segment's octets at its first sending, and how often each
    /// went.
    firsts: Vec<(u64, u64, u32)>,
    still_until: Option<i64>,
    gone_until: Option<i64>,
    /// The size of packet that the path takes, once it is smaller, and the one
    /// its router names.
    mtu: Option<(usize, u32)>,
    acks_lost_from: Option<i64>,
    sent: Vec<Sent>,
    /// When an ACK or an ICMP message reached the sender.
    heard: Vec<i64>,
    /// The octets on the path that are not lost, and the most in each
    /// round trip.
    flying: u64,
    most: Vec<u64>,
    /// The receiver: octets it has not reported, segments it owes an ACK,
    /// since when, the newest segments first, `TS.Recent`, its ACKs so far.
    unreported: u64,
    owed: u32,
    since: Option<i64>,
    recent: Vec<u64>,
    ts_recent: u32,
    acks: u32,
}

impl<'a> Path<'a> {
    fn new(faults: &'a [Fault], rates: Option<Rates>, r: &Remote<'_>) -> Self {
        Self {
            faults,
            rates: rates.unwrap_or(LINK),
            free: [0; 2],
            way: Vec::new(),
            order: 0,
            full: 0,
            total: r.send.total,
            firsts: Vec::new(),
            still_until: None,
            gone_until: None,
            mtu: None,
            acks_lost_from: None,
            sent: Vec::new(),
            heard: Vec::new(),
            flying: 0,
            most: Vec::new(),
            unreported: 0,
            owed: 0,
            since: None,
            recent: Vec::new(),
            ts_recent: r.ts_recent,
            acks: 0,
        }
    }

    fn put(&mut self, due: i64, what: What) {
        self.order += 1;
        self.way.push((due, self.order, what));
    }

    /// The number of the segment that first carried the octet at `start`,
    /// and how often its octets went now.
    fn count(&mut self, start: u64, end: u64) -> (u32, u32) {
        if self.firsts.last().is_none_or(|last| start >= last.1) {
            self.firsts.push((start, end, 0));
        }
        let mut found = (0, 0);
        for (k, first) in (1..).zip(&mut self.firsts) {
            if first.0 < end && start < first.1 {
                first.2 += 1;
                if found.0 == 0 {
                    found = (k, first.2);
                }
            }
        }
        found
    }

    /// What the faults do to segment `nth` on its `times`th sending at
    /// `now`: how much later it comes, or nothing for a loss.
    fn fate(&mut self, now: i64, (nth, times): (u32, u32), start: u64) -> Option<i64> {
        let first = times == 1;
        let mut late = 0;
        for fault in self.faults {
            let (lost, by) = match *fault {
                Fault::Lost { nth: n, times: k } => (n == nth && times <= k, 0),
                Fault::Burst { nth: n, count } => (first && (n..n + count).contains(&nth), 0),
                Fault::End { count, times: k } => (
                    times <= k && start + u64::from(count) * self.full >= self.total,
                    0,
                ),
                Fault::Late { nth: n, by_us } => (false, if first && n == nth { by_us } else { 0 }),
                Fault::Still { nth: n, for_us } => {
                    if nth >= n && self.still_until.is_none() {
                        self.still_until = Some(now + for_us);
                    }
                    (false, self.still_until.map_or(0, |t| (t - now).max(0)))
                }
                Fault::Gone { nth: n, for_us } => {
                    if nth >= n && self.gone_until.is_none() {
                        self.gone_until = Some(now + for_us);
                    }
                    (self.gone_until.is_some_and(|t| now < t), 0)
                }
                Fault::LateEvery {
                    nth: n,
                    count,
                    every,
                    by_us,
                } => {
                    let hit =
                        first && (n..n + count).contains(&nth) && (nth - n).is_multiple_of(every);
                    (false, if hit { by_us } else { 0 })
                }
                Fault::LostEvery { nth: n, every } => {
                    (first && nth >= n && (nth - n).is_multiple_of(every), 0)
                }
                Fault::Marked { .. }
                | Fault::AcksLost { .. }
                | Fault::AcksTwice { .. }
                | Fault::Refused { .. } => (false, 0),
            };
            if lost {
                return None;
            }
            late += by;
        }
        Some(late)
    }

    /// The Packet Too Big for `t`, if the path refuses it.
    fn refuses(&mut self, t: &Tcp, (nth, times): (u32, u32)) -> Option<Vec<u8>> {
        for fault in self.faults {
            if let Fault::Refused {
                nth: n,
                sending,
                mtu,
                is_old,
            } = *fault
                && (nth == n && times >= sending || nth > n && sending == 1)
            {
                self.mtu = Some((mtu, if is_old { 0 } else { mtu as u32 }));
            }
        }
        let (mtu, named) = self.mtu?;
        let len = 40 + t.options_len + t.payload.len();
        if len <= mtu {
            return None;
        }
        let (from, to) = (IpAddr::from(GUEST_V4), IpAddr::from(HARNESS_IP));
        let mut header = Vec::with_capacity(20);
        header.extend_from_slice(&t.sport.to_be_bytes());
        header.extend_from_slice(&t.dport.to_be_bytes());
        header.extend_from_slice(&t.seq.to_be_bytes());
        header.resize(len - 20, 0);
        let about = frames::ip_packet(from, to, 6, &header, frames::Ip4::default());
        let message = frames::icmp_error(to, from, (3, 4), named, &about[..28]);
        Some(frames::ethernet(SUBJECT_MAC, GUEST_MAC, &message))
    }

    /// Whether the path marks segment `nth` on its `times`th sending.
    fn marks(&self, (nth, times): (u32, u32)) -> bool {
        times == 1
            && self.faults.iter().any(|fault| {
                matches!(*fault, Fault::Marked { nth: n, every } if nth == n
                    || every.is_some_and(|e| nth > n && (nth - n).is_multiple_of(e)))
            })
    }

    /// The sender's data segment `t` enters the path at `now`.
    fn enters(&mut self, r: &Remote<'_>, now: i64, t: &Tcp) {
        let start = r.off(t.seq);
        let len = t.payload.len() as u64;
        // The FIN has a sequence number: alone after it went with text, it goes again.
        let end = start + len + u64::from(t.has(flag::FIN));
        self.full = self.full.max(len);
        let number = self.count(start, end);
        // A lost segment takes its time on the link too, unless the queue is full.
        let bits = |octets: i64| octets * 8 * 1_000_000 / self.rates.data;
        let wait = (self.free[0] - now).max(0);
        let full = wait > bits(self.rates.queue);
        let leaves = now + wait + bits(54 + len as i64);
        if !full {
            self.free[0] = leaves;
        }
        let late = self.fate(leaves, number, start);
        let refusal = self.refuses(t, number);
        let lost = full || late.is_none() || refusal.is_some();
        if let Some(message) = refusal {
            self.put(leaves + ROUND_US / 2, What::Frame(message, 0));
        }
        self.sent.push(Sent {
            at: now,
            start,
            end,
            lost,
        });
        if !lost {
            self.flying += len;
            self.put(
                leaves + DELAY_US + late.unwrap_or(0),
                What::Segment(t.clone(), self.marks(number)),
            );
        }
        let round = ((now - self.sent[0].at) / ROUND_US) as usize;
        self.most
            .resize(self.most.len().max(round + 1), self.flying);
        self.most[round] = self.most[round].max(self.flying);
    }

    /// The receiver takes `t` at `now`.
    fn arrives(&mut self, r: &mut Remote<'_>, now: i64, t: &Tcp, is_marked: bool) {
        let (start, end) = (r.off(t.seq), r.off(t.seq) + t.payload.len() as u64);
        // RFC 7323 4.3 (2).
        if let Some((value, _)) = t.options.timestamps
            && !seq_lt(value, self.ts_recent)
            && start <= r.got
        {
            self.ts_recent = value;
        }
        let held = |r: &Remote<'_>| r.ooo.iter().any(|(s, e)| *s <= start && end <= *e);
        let again = end > start && (end <= r.got || held(r));
        let gap = !r.ooo.is_empty() || start > r.got;
        r.take(t);
        r.ecn.echo |= is_marked;
        self.unreported += end - start;
        self.recent.retain(|s| *s != start);
        self.recent.insert(0, start);
        self.owed += 1;
        self.since.get_or_insert(now);
        if again || gap || self.owed >= 2 || t.has(flag::FIN) {
            self.acknowledges(r, now, again.then_some((start, end)));
        }
    }

    /// The receiver sends an ACK, with a report of `twice` if it has one.
    fn acknowledges(&mut self, r: &mut Remote<'_>, now: i64, twice: Option<(u64, u64)>) {
        self.owed = 0;
        self.since = None;
        self.recent.retain(|s| *s > r.got);
        let mut blocks: Vec<(u64, u64)> = twice.into_iter().collect();
        let mut runs: Vec<(u64, u64)> = r.ooo.iter().map(|(s, e)| (*s, *e)).collect();
        // A FIN has a sequence number: past a hole it is reported, as in Linux.
        if let Some(fin) = r.fin_at.filter(|fin| *fin > r.got) {
            match runs.last_mut() {
                Some((_, end)) if *end == fin => *end += 1,
                _ => runs.push((fin, fin + 1)),
            }
        }
        for at in &self.recent {
            if let Some(run) = runs.iter().find(|(s, e)| (s..e).contains(&at))
                && !blocks.contains(run)
            {
                blocks.push(*run);
            }
        }
        let blocks: Vec<(u32, u32)> = blocks
            .into_iter()
            .map(|(s, e)| (r.seq(s), r.seq(e)))
            .collect();
        r.ts_recent = self.ts_recent;
        let frame = r.frame_with(flag::ACK, r.snd_nxt, r.rcv_nxt(), WINDOW, 0, &blocks);
        self.acks += 1;
        let nth = self.acks;
        let hit = |from: u32, count: u32| (from..from + count).contains(&nth);
        let mut copies = 1;
        for fault in self.faults {
            match *fault {
                Fault::AcksLost { nth, count } if hit(nth, count) => {
                    let from = *self.acks_lost_from.get_or_insert(now);
                    if now - from <= 2 * ROUND_US {
                        copies = 0;
                    }
                }
                Fault::AcksTwice { nth, count } if hit(nth, count) => copies = 2,
                _ => {}
            }
        }
        if copies == 0 {
            self.put(now + DELAY_US, What::Lost(frame));
            return;
        }
        let goes = self.free[1].max(now) + frame.len() as i64 * 8_000_000 / self.rates.acks;
        self.free[1] = goes;
        let learns = std::mem::take(&mut self.unreported);
        for copy in 0..copies {
            let learns = if copy == 0 { learns } else { 0 };
            self.put(goes + DELAY_US, What::Frame(frame.clone(), learns));
        }
    }

    /// What is due at `now` arrives.
    fn arrive_due(&mut self, r: &mut Remote<'_>, now: i64) {
        loop {
            let next = (self.way.iter().enumerate())
                .filter(|(_, (due, ..))| *due <= now)
                .min_by_key(|(_, (due, order, _))| (*due, *order))
                .map(|(k, _)| k);
            let Some(k) = next else { break };
            match self.way.swap_remove(k).2 {
                What::Segment(t, is_marked) => self.arrives(r, now, &t, is_marked),
                What::Lost(frame) => r.w.lose(frame),
                What::Frame(frame, learns) => {
                    self.flying = self.flying.saturating_sub(learns);
                    r.w.send(frame);
                    self.heard.push(now);
                }
            }
        }
        if self.since.is_some_and(|since| now - since >= ACK_DELAY_US) {
            self.acknowledges(r, now, None);
        }
    }

    /// What the sender did, the last octet received at `done`.
    fn measured(&self, done: i64) -> Measured {
        let ms = |us: i64| us / 1000;
        let sent = &self.sent;
        let pairs = sent.windows(2).map(|p| (p[1].at - p[0].at, p[1].at));
        let (silent, ended) = pairs.max_by_key(|(gap, _)| *gap).unwrap_or((0, done));
        let heard = self.heard.iter().find(|at| **at > ended);
        let next = heard.map_or(done, |at| *at);
        let then = sent.iter().filter(|s| (ended..next).contains(&s.at));
        let (mut last_new, mut repaired) = (0, 0);
        let (mut resent, mut needless) = (0, 0);
        let mut high = 0;
        for (k, s) in sent.iter().enumerate() {
            if s.start >= high {
                last_new = s.at;
            }
            high = high.max(s.end);
            let covers = |p: &&Sent| p.start < s.end && s.start < p.end;
            if let Some(before) = sent[..k].iter().rev().find(covers) {
                resent += 1;
                if before.lost {
                    repaired = repaired.max(s.at - before.at);
                } else {
                    needless += 1;
                }
            }
        }
        let first = sent.first().map_or(done, |s| s.at);
        // The round trips in which the stream had more to send.
        let rounds = ((last_new - first) / ROUND_US) as usize;
        let full = self.full.max(1);
        let flight: Vec<u32> = (self.most.iter().take(rounds))
            .map(|most| most.div_ceil(full) as u32)
            .collect();
        Measured {
            whole_ms: ms(done - first),
            silent_ms: ms(silent),
            then: then.count() as u32,
            repaired_ms: ms(repaired),
            cuts: cuts(&flight),
            resent,
            needless,
            flight,
        }
    }
}

/// Receives the stream over the path.
fn over(r: &mut Remote<'_>, faults: &[Fault], rates: Option<Rates>) -> Result<(), String> {
    let mut path = Path::new(faults, rates, r);
    // The path's faults start with the sender's first data.
    let began = r.now();
    // In real time what came is given when the wait is over.
    let step = if r.w.real_time() { 500 } else { 10_000 };
    loop {
        let now = r.now();
        if now - began > LIMIT_US {
            return Err(format!(
                "the stream did not end in {} s: {} of {} octets in order",
                LIMIT_US / 1_000_000,
                r.got,
                r.send.total
            ));
        }
        path.arrive_due(r, now);
        if r.fin_in() {
            break;
        }
        let mut next = path.way.iter().map(|(due, ..)| *due).min();
        if let Some(since) = path.since {
            next = Some(next.map_or(since + ACK_DELAY_US, |n| n.min(since + ACK_DELAY_US)));
        }
        let us = next.map_or(10_000, |due| due - r.now()).clamp(1, step);
        for t in r.wait_raw(us) {
            if t.has(flag::RST) {
                return Err("the stack reset the connection".into());
            }
            if !t.payload.is_empty() || t.has(flag::FIN) {
                let now = r.now();
                path.enters(r, now, &t);
            }
        }
    }
    let measured = path.measured(r.now());
    r.notes.push(("measured", measured.to_string()));
    // The last ACKs arrive, then the harness closes.
    while let Some(due) = path.way.iter().map(|(due, ..)| *due).min() {
        r.wait_raw((due - r.now()).clamp(1, 1000));
        let now = r.now();
        path.arrive_due(r, now);
    }
    r.fin(WINDOW);
    for _ in 0..300 {
        if r.our_fin_acked {
            return Ok(());
        }
        r.wait_raw(10_000);
    }
    Err("the stack did not acknowledge the harness's FIN in 3 s".into())
}

/// A path drawn from the run's seed: one to three faults, and on one path in
/// four a slow link, slower for the ACKs.
fn drawn(r: &mut Remote<'_>) -> Result<(), String> {
    let mut draw = Rng::new(r.seed ^ 0x0609_2027_0101_0001);
    let (faults, rates) = draw_path(&mut draw);
    over_drawn(r, &faults, rates)
}

fn draw_path(draw: &mut Rng) -> (Vec<Fault>, Option<Rates>) {
    let faults: Vec<Fault> = (0..draw.range(1, 3))
        .map(|_| {
            let nth = draw.log(1, 900) as u32;
            let by_us = draw.log(300, 90_000) as i64;
            let count = draw.log(1, 60) as u32;
            match draw.weighted(&[3, 3, 4, 1, 2, 2, 2, 1, 1, 1, 2]) {
                0 => Fault::Lost {
                    nth,
                    times: draw.range(1, 3) as u32,
                },
                1 => Fault::Burst { nth, count },
                2 => Fault::Late { nth, by_us },
                3 => Fault::Still {
                    nth,
                    for_us: draw.log(50_000, 2_000_000) as i64,
                },
                4 => Fault::LateEvery {
                    nth,
                    count: 400,
                    every: draw.log(3, 100) as u32,
                    by_us,
                },
                5 => Fault::LostEvery {
                    nth,
                    every: draw.log(20, 300) as u32,
                },
                6 => Fault::End {
                    count: draw.log(1, 12) as u32,
                    times: 1,
                },
                7 => Fault::AcksLost { nth, count },
                8 => Fault::AcksTwice { nth, count },
                9 => Fault::Gone {
                    nth,
                    for_us: draw.log(1_000, 300_000) as i64,
                },
                _ => Fault::Refused {
                    nth,
                    sending: draw.range(1, 2) as u32,
                    mtu: draw.range(600, 1480) as usize,
                    is_old: false,
                },
            }
        })
        .collect();
    let rates = draw.chance(25).then(|| {
        let data = draw.log(1_000_000, 20_000_000) as i64;
        Rates {
            data,
            acks: data / draw.log(1, 100) as i64,
            queue: draw.log(15_000, 200_000) as i64,
        }
    });
    (faults, rates)
}

/// [`over`], with what was drawn in what the run says.
fn over_drawn(r: &mut Remote<'_>, faults: &[Fault], rates: Option<Rates>) -> Result<(), String> {
    let result = over(r, faults, rates);
    if let Some((_, measured)) = r.notes.iter_mut().find(|(rule, _)| *rule == "measured") {
        let _ = write!(measured, ", on {faults:?} {rates:?}");
    }
    result.map_err(|why| format!("{why}, on {faults:?} {rates:?}"))
}

/// The paths: what each does, and what of it a sender should see.
#[allow(clippy::too_many_lines, reason = "a table, one entry a path")]
fn paths() -> Vec<(&'static str, &'static str, Script)> {
    vec![
        ("recovery-one-lost-reno", "recovery-one-lost-cubic", |r| {
            over(r, &[Fault::Lost { nth: 300, times: 1 }], None)
        }),
        // A tenth of a round trip: less than a quarter (RFC 8985 6.2).
        (
            "recovery-late-little-reno",
            "recovery-late-little-cubic",
            |r| {
                let by_us = ROUND_US / 10;
                over(r, &[Fault::Late { nth: 300, by_us }], None)
            },
        ),
        ("recovery-late-much-reno", "recovery-late-much-cubic", |r| {
            let by_us = ROUND_US * 2 / 5;
            over(r, &[Fault::Late { nth: 300, by_us }], None)
        }),
        (
            "recovery-late-stretch-reno",
            "recovery-late-stretch-cubic",
            |r| {
                let stretch = Fault::LateEvery {
                    nth: 200,
                    count: 1000,
                    every: 100,
                    by_us: ROUND_US / 100,
                };
                over(r, &[stretch], None)
            },
        ),
        ("recovery-burst-5-reno", "recovery-burst-5-cubic", |r| {
            over(r, &[Fault::Burst { nth: 300, count: 5 }], None)
        }),
        ("recovery-burst-40-reno", "recovery-burst-40-cubic", |r| {
            let (nth, count) = (300, 40);
            over(r, &[Fault::Burst { nth, count }], None)
        }),
        ("recovery-scattered-reno", "recovery-scattered-cubic", |r| {
            let lost = [300, 303, 307, 311, 330].map(|nth| Fault::Lost { nth, times: 1 });
            over(r, &lost, None)
        }),
        (
            "recovery-lost-again-reno",
            "recovery-lost-again-cubic",
            |r| over(r, &[Fault::Lost { nth: 300, times: 2 }], None),
        ),
        // After a timeout, with what SACK said forgotten, one plain loss.
        (
            "recovery-timeout-then-lost-reno",
            "recovery-timeout-then-lost-cubic",
            |r| {
                let lost = [(300, 3), (900, 1)].map(|(nth, times)| Fault::Lost { nth, times });
                over(r, &lost, None)
            },
        ),
        ("recovery-end-1-reno", "recovery-end-1-cubic", |r| {
            over(r, &[Fault::End { count: 1, times: 1 }], None)
        }),
        ("recovery-end-3-reno", "recovery-end-3-cubic", |r| {
            over(r, &[Fault::End { count: 3, times: 1 }], None)
        }),
        // The probe is lost as well (RFC 8985 7.3), and the timer is left.
        (
            "recovery-end-1-twice-reno",
            "recovery-end-1-twice-cubic",
            |r| over(r, &[Fault::End { count: 1, times: 2 }], None),
        ),
        // A probe for no loss: the end is late by four round trips.
        ("recovery-end-late-reno", "recovery-end-late-cubic", |r| {
            let (nth, for_us) = (1480, 4 * ROUND_US);
            over(r, &[Fault::Still { nth, for_us }], None)
        }),
        // All of a flight is lost, and more text waits for cwnd.
        (
            "recovery-flight-lost-reno",
            "recovery-flight-lost-cubic",
            |r| {
                let (nth, for_us) = (20, ROUND_US);
                over(r, &[Fault::Gone { nth, for_us }], None)
            },
        ),
        (
            "recovery-one-in-100-reno",
            "recovery-one-in-100-cubic",
            |r| {
                let (nth, every) = (100, 100);
                over(r, &[Fault::LostEvery { nth, every }], None)
            },
        ),
        ("recovery-still-reno", "recovery-still-cubic", |r| {
            let (nth, for_us) = (300, 15 * ROUND_US);
            over(r, &[Fault::Still { nth, for_us }], None)
        }),
        (
            "recovery-acks-twice-reno",
            "recovery-acks-twice-cubic",
            |r| {
                let (nth, count) = (150, 40);
                over(r, &[Fault::AcksTwice { nth, count }], None)
            },
        ),
        ("recovery-acks-lost-reno", "recovery-acks-lost-cubic", |r| {
            let (nth, count) = (150, 40);
            over(r, &[Fault::AcksLost { nth, count }], None)
        }),
        ("recovery-refused-reno", "recovery-refused-cubic", |r| {
            over(
                r,
                &[Fault::Refused {
                    nth: 300,
                    sending: 1,
                    mtu: 1280,
                    is_old: false,
                }],
                None,
            )
        }),
        (
            "recovery-refused-and-lost-reno",
            "recovery-refused-and-lost-cubic",
            |r| {
                let refused = Fault::Refused {
                    nth: 300,
                    sending: 1,
                    mtu: 1280,
                    is_old: false,
                };
                over(r, &[refused, Fault::Lost { nth: 295, times: 1 }], None)
            },
        ),
        // The path becomes smaller when the lost segment goes again.
        (
            "recovery-refused-repair-reno",
            "recovery-refused-repair-cubic",
            |r| {
                let refused = Fault::Refused {
                    nth: 300,
                    sending: 2,
                    mtu: 1280,
                    is_old: false,
                };
                over(r, &[Fault::Lost { nth: 300, times: 1 }, refused], None)
            },
        ),
        // "Hosts MUST be able to deal with Datagram Too Big messages that do
        // not include the next-hop MTU" (RFC 1191 3).
        (
            "recovery-refused-unnamed-reno",
            "recovery-refused-unnamed-cubic",
            |r| {
                let refused = Fault::Refused {
                    nth: 300,
                    sending: 1,
                    mtu: 1280,
                    is_old: true,
                };
                over(r, &[refused], None)
            },
        ),
        // A path of 600 octets behind a router that names no size: the sender
        // tries "the greatest plateau value that is less than the returned
        // Total Length field" (RFC 1191 5), until one fits.
        (
            "recovery-refused-unnamed-600-reno",
            "recovery-refused-unnamed-600-cubic",
            |r| {
                let refused = Fault::Refused {
                    nth: 300,
                    sending: 1,
                    mtu: 600,
                    is_old: true,
                };
                over(r, &[refused], None)
            },
        ),
        // 5 Mbit/s one way and 100 kbit/s back, and a queue that the window
        // overflows.
        ("recovery-rates-reno", "recovery-rates-cubic", |r| {
            let rates = Rates {
                data: 5_000_000,
                acks: 100_000,
                queue: 40_000,
            };
            over(r, &[], Some(rates))
        }),
    ]
}

/// `case` without SACK, where a sender learns of one hole in a round trip (RFC
/// 6582), and a timeout finds the whole flight lost.
const fn plain(mut case: Case) -> Case {
    case.open.sack = false;
    case
}

/// From jumbo frames to an Ethernet path behind a router that names no size:
/// four steps down (RFC 1191 5, table 7-1). Linux's link here has 1500 octets.
fn jumbo_cases(on: impl Fn(Congestion, &'static str, Script) -> Case) -> [Case; 2] {
    [
        (Congestion::Reno, "recovery-refused-unnamed-jumbo-reno"),
        (Congestion::Cubic, "recovery-refused-unnamed-jumbo-cubic"),
    ]
    .map(|(congestion, name)| {
        let mut case = on(congestion, name, |r| {
            let refused = Fault::Refused {
                nth: 60,
                sending: 1,
                mtu: 1500,
                is_old: true,
            };
            over(r, &[refused], None)
        });
        case.mtu = 9000;
        case.open.mss = Some(8960);
        case.linux = OnLinux::Never;
        case
    })
}

/// Every case: each path with Reno and with CUBIC.
pub(super) fn cases(case: impl Fn(&'static str, Script) -> Case) -> Vec<Case> {
    let open = Open {
        wscale: Some(2),
        window: WINDOW,
        sack: true,
        ts: true,
        // The handshake goes over the path as well: its round trip is the
        // sender's first.
        answer_us: ROUND_US,
        ..super::OPEN
    };
    let send = Send {
        total: 1500 * 1448,
        tx_bytes: 512 * 1024,
        ..super::SEND
    };
    let on = |congestion, name, script| Case {
        open,
        send,
        congestion: Some(congestion),
        ..case(name, script)
    };
    let mut all = Vec::new();
    for (reno, cubic, script) in paths() {
        all.push(on(Congestion::Reno, reno, script));
        all.push(on(Congestion::Cubic, cubic, script));
    }
    all.extend(jumbo_cases(on));
    // Small writes, and a flight of them lost.
    all.push(Case {
        send: Send {
            total: 60_000,
            chunk: 100,
            every_us: 1000,
            nagle: false,
            ..send
        },
        ..on(Congestion::Reno, "recovery-small-all-lost-reno", |r| {
            let (nth, for_us) = (60, ROUND_US);
            over(r, &[Fault::Gone { nth, for_us }], None)
        })
    });
    for (congestion, name) in [
        (Congestion::Reno, "recovery-drawn-reno"),
        (Congestion::Cubic, "recovery-drawn-cubic"),
    ] {
        all.push(Case {
            seeds: true,
            linux: OnLinux::EachSeed,
            ..on(congestion, name, drawn)
        });
    }
    for (congestion, name) in [
        (Congestion::Reno, "recovery-no-sack-drawn-reno"),
        (Congestion::Cubic, "recovery-no-sack-drawn-cubic"),
    ] {
        all.push(Case {
            seeds: true,
            linux: OnLinux::EachSeed,
            ..plain(on(congestion, name, drawn))
        });
    }
    for (congestion, name) in [
        (Congestion::Reno, "recovery-no-sack-flight-lost-reno"),
        (Congestion::Cubic, "recovery-no-sack-flight-lost-cubic"),
    ] {
        all.push(plain(on(congestion, name, |r| {
            let (nth, for_us) = (300, ROUND_US);
            over(r, &[Fault::Gone { nth, for_us }], None)
        })));
    }
    all.extend(ecn::cases(on));
    all
}

#[cfg(test)]
mod tests {
    use super::super::{Case, SimWire, Wire, all, run_case};
    use super::{Fault, Path, ROUND_US, cuts, flag, over};
    use crate::link::Direction;
    use crate::suite::{Kind, Turns};
    use crate::wire;

    /// A sender takes its least round trip from the handshake too.
    #[test]
    fn the_handshake_takes_a_round_trip() {
        let all = all();
        let case = all.iter().find(|c| c.name == "recovery-one-lost-reno");
        let case = case.expect("the case");
        let ports = (27_000, 47_000);
        let mut w = SimWire::new(Kind::Ours, 1, ports, case, &Turns::default());
        let _ = run_case(&mut w, Some(Kind::Ours), case, ports, 1);
        let went = |flags: u8| {
            let of = |frame: &[u8]| {
                wire::parse(frame).is_some_and(|f| {
                    matches!(f.packet, wire::Packet::Ip(ip)
                    if matches!(&ip.transport, wire::Transport::Tcp(t) if t.flags == flags))
                })
            };
            let event = w.events().iter().find(|e| of(&e.frame));
            event.expect("a segment with these flags").time_us
        };
        assert!(went(flag::SYN | flag::ACK) - went(flag::SYN) >= ROUND_US);
    }

    /// The link spaces what a sender sends at one instant, so its ACKs do not
    /// come at one instant either.
    #[test]
    fn a_burst_crosses_the_link_one_segment_after_the_other() {
        let all = all();
        let case = all.iter().find(|c| c.name == "recovery-one-lost-reno");
        let case = case.expect("the case");
        let ports = (27_000, 47_000);
        let mut w = SimWire::new(Kind::Ours, 1, ports, case, &Turns::default());
        let _ = run_case(&mut w, Some(Kind::Ours), case, ports, 1);
        let mut acks: Vec<i64> = (w.events().iter())
            .filter(|e| e.sent && matches!(e.direction, Direction::In))
            .map(|e| e.time_us)
            .collect();
        // The harness's FIN goes with the last ACK.
        acks.pop();
        assert!(acks.len() > 100);
        let near: Vec<_> = acks
            .windows(2)
            .filter(|pair| pair[1] - pair[0] < 100)
            .collect();
        assert!(near.is_empty(), "{near:?}");
    }

    /// The segment before the last one is lost, and the FIN comes with the last one.
    #[test]
    fn a_fin_past_a_hole_is_reported() {
        let all = all();
        let case = all.iter().find(|c| c.name == "recovery-one-lost-reno");
        let case = Case {
            script: |r| {
                over(
                    r,
                    &[Fault::Lost {
                        nth: 1499,
                        times: 1,
                    }],
                    None,
                )
            },
            ..*case.expect("the case")
        };
        let ports = (27_000, 47_000);
        let mut w = SimWire::new(Kind::Ours, 1, ports, &case, &Turns::default());
        let _ = run_case(&mut w, Some(Kind::Ours), &case, ports, 1);
        let segments = |from: Direction| {
            (w.events().iter().filter(move |e| e.direction == from))
                .filter_map(|e| match wire::parse(&e.frame)?.packet {
                    wire::Packet::Ip(ip) => match ip.transport {
                        wire::Transport::Tcp(t) => Some(t),
                        _ => None,
                    },
                    _ => None,
                })
                .collect::<Vec<_>>()
        };
        let fin = segments(Direction::Out);
        let fin = fin.iter().find(|t| t.has(flag::FIN)).expect("a FIN");
        let end = fin.seq.wrapping_add(fin.payload.len() as u32 + 1);
        let acks = segments(Direction::In);
        assert!(
            acks.iter()
                .any(|t| t.options.sack.iter().any(|b| b.1 == end))
        );
    }

    /// A FIN alone, after it went with the last text, is no new segment.
    #[test]
    fn a_fin_that_goes_again_alone_is_resent() {
        let all = all();
        let case = all.iter().find(|c| c.name == "recovery-one-lost-reno");
        let case = Case {
            script: |r| {
                let mut path = Path::new(&[], None, r);
                let mut sent = std::iter::repeat_with(|| r.wait_raw(ROUND_US))
                    .take(10)
                    .flatten();
                let mut last = sent.find(|t| !t.payload.is_empty()).expect("text");
                drop(sent);
                last.flags |= flag::FIN;
                path.enters(r, 0, &last);
                last.seq = last.seq.wrapping_add(last.payload.len() as u32);
                last.payload.clear();
                path.enters(r, 1, &last);
                let times: Vec<u32> = path.firsts.iter().map(|first| first.2).collect();
                assert_eq!(times, [2]);
                assert_eq!(path.measured(2).resent, 1);
                Ok(())
            },
            ..*case.expect("the case")
        };
        let ports = (27_000, 47_000);
        let mut w = SimWire::new(Kind::Ours, 1, ports, &case, &Turns::default());
        let _ = run_case(&mut w, Some(Kind::Ours), &case, ports, 1);
    }

    #[test]
    fn a_fall_over_several_round_trips_is_one_cut() {
        assert_eq!(cuts(&[10, 20, 40, 80, 90, 90]), 0);
        assert_eq!(cuts(&[90, 90, 70, 45, 46, 47]), 1);
        assert_eq!(cuts(&[90, 1, 2, 4, 8, 4, 5]), 2);
        assert_eq!(cuts(&[90, 80, 89]), 0);
    }
}
