//! Plans aimed at one change of the stack, drawn from a seed as
//! [`generate`](super::plan::generate) draws a whole scenario, and what
//! they check (`--plans late-reader`, `--plans two-falls`, `--plans part-acks`).
//!
//! - `late-reader`: a reader that stops reading for 0.5 to 400 s (12 s
//!   against the guest) with data waiting at the sender, then reads, and
//!   one of the sender's segments lost after the window opens.
//! - `two-falls`: the path's size falls twice while data is on its way, on
//!   half the connections with the peer's window small until after the
//!   first.
//! - `part-acks`: readers with room for less than a segment or a few, on a
//!   link that loses segments and ACKs, so that an ACK often ends inside the
//!   last packet sent, and a loss probe, a timeout or the FIN comes next.
//!
//! In the first two the link loses nothing else and keeps the order, so what
//! goes again and when is the sender's own doing.

use std::collections::BTreeMap;

use super::judge::{Finding, Level, Who};
use super::plan::{
    Act, Action, Chaos, Conn, Event, LoseAfterOpen, Net, Open, Rng, Scenario, When, WindowCap, conn,
};
use super::world::{Outcome, other};
use crate::app::Mode;
use crate::link::Direction;
use crate::stack::TcpState;
use crate::wire::{self, Packet, Tcp, Transport, flag};

/// Which plans the seeds are drawn from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Plans {
    /// A reader that stops for a while, and one segment lost after it.
    LateReader,
    /// Two falls of the path's size.
    TwoFalls,
    /// ACKs of a part of the last packet.
    PartAcks,
}

impl std::str::FromStr for Plans {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, String> {
        match s {
            "late-reader" => Ok(Self::LateReader),
            "two-falls" => Ok(Self::TwoFalls),
            "part-acks" => Ok(Self::PartAcks),
            _ => Err(format!("{s}: late-reader, two-falls or part-acks")),
        }
    }
}

impl Plans {
    /// The scenario of `seed`.
    #[must_use]
    pub fn draw(self, seed: u64, linux_every: u64) -> Scenario {
        let linux = linux_every > 0 && seed.is_multiple_of(linux_every);
        let mut r = Rng::new(seed ^ 0x0c4a_2026_1219_0001);
        let delay = r.log(100, 30_000) as i64;
        let block = if linux {
            (seed / linux_every) % 2000
        } else {
            seed.wrapping_mul(97) % 2000
        };
        let base = 20_000 + block as u16 * 16;
        let mut s = Scenario {
            seed,
            linux,
            chaos: Chaos {
                delay_us: delay,
                jitter_us: 0,
                loss_ppm: 0,
                dup_ppm: 0,
                hold_ppm: 0,
                hold_us: 0,
                until: 0,
            },
            events: Vec::new(),
            conns: Vec::new(),
            udp: Vec::new(),
            finish_at: 0,
            limit: 0,
            mtu: 1500,
            dad_conflict: false,
            pings: Vec::new(),
            strays: Vec::new(),
            shut_window: None,
            withdrawn_route: None,
        };
        for i in 0..r.range(1, 3) as usize {
            let mut c = plain(&mut r, i, base, linux);
            match self {
                Self::LateReader => late_reader(&mut r, &mut c, &mut s, linux),
                Self::TwoFalls => two_falls(&mut r, &mut c, &mut s, linux),
                Self::PartAcks => part_acks(&mut r, &mut c, &mut s),
            }
            s.conns.push(c);
        }
        s.limit = s.finish_at + if linux { 25_000_000 } else { 300_000_000 };
        s
    }
}

/// A connection with the settings a scenario draws and no script.
fn plain(r: &mut Rng, i: usize, base: u16, linux: bool) -> Conn {
    let mut c = conn(r, i, base, 1000, linux);
    c.open = if r.chance(50) {
        Open::SubjectConnects
    } else {
        Open::SubjectListens
    };
    c.open_at = r.range(0, 1000) as i64;
    c.peer_at = if c.open == Open::SubjectListens {
        c.open_at + r.log(1, 5000) as i64
    } else {
        0
    };
    c.actions.clear();
    c.strip = None;
    c.peer.close_rst = false;
    c.peer.mss = None;
    for t in [&mut c.tcp, &mut c.peer.tcp] {
        t.keep_alive_ms = None;
        t.timeout_ms = None;
        t.tx_bytes = t.tx_bytes.max(16_384);
    }
    c
}

const fn on_open(after: i64, act: Act) -> Action {
    Action {
        when: When::OnState(TcpState::Established, after),
        act,
    }
}

fn late_reader(r: &mut Rng, c: &mut Conn, s: &mut Scenario, linux: bool) {
    let pause = r.log(500, if linux { 12_000 } else { 400_000 });
    // What is left when the buffer is full: less than a segment, or more.
    let more = if r.chance(60) {
        r.log(1, 6000)
    } else {
        r.log(6000, 200_000)
    };
    let room = r.log(2048, 65_535) as usize;
    // Who reads late: the peer, or the stack under test.
    let toward = if r.chance(70) {
        c.peer.tcp.rx_bytes = room;
        c.peer.mode = Mode::Hold(pause);
        c.actions.push(on_open(0, Act::Send(room as u64 + more)));
        Direction::Out
    } else {
        c.tcp.rx_bytes = room;
        c.peer.mode = Mode::Source(room as u64 + more);
        c.actions.push(on_open(0, Act::PauseRead(pause)));
        Direction::In
    };
    c.extra.lose_after_open = r.chance(85).then(|| LoseAfterOpen {
        way: toward,
        nth: r.pick(&[1, 1, 1, 2, 2, 3, 5]),
    });
    s.finish_at = s.finish_at.max(pause as i64 * 1000 + 2_000_000);
}

fn two_falls(r: &mut Rng, c: &mut Conn, s: &mut Scenario, linux: bool) {
    let d = s.chaos.delay_us;
    let bytes = r.log(30_000, if linux { 200_000 } else { 2_000_000 });
    c.peer.mode = if r.chance(70) {
        Mode::Sink
    } else {
        Mode::Duplex(bytes)
    };
    c.actions.push(on_open(0, Act::Send(bytes)));
    c.tcp.tx_bytes = c.tcp.tx_bytes.max(65_536);
    if s.conns.is_empty() {
        // Both families hear of the same path: the sizes are one family's.
        let sizes: &[u16] = if c.v6 {
            &[1480, 1400, 1300, 1280]
        } else {
            &[1400, 1280, 1000, 800, 576, 552, 400, 296]
        };
        let first = r.range(0, sizes.len() as u64 - 2) as usize;
        let second = r.range(first as u64 + 1, sizes.len() as u64 - 1) as usize;
        let at = c.open_at.max(c.peer_at) + d * r.range(2, 16) as i64 + r.range(0, d as u64) as i64;
        // Within the first one's answer, a few round trips later, or later.
        let gap = match r.weighted(&[4, 4, 2]) {
            0 => r.range(1, 2 * d as u64) as i64,
            1 => r.range(2 * d as u64, 12 * d as u64) as i64,
            _ => r.log(100_000, 3_000_000) as i64,
        };
        for (at, size) in [(at, sizes[first]), (at + gap, sizes[second])] {
            s.events.push(Event {
                at,
                net: Net::Mtu(size),
            });
        }
        s.finish_at = s.finish_at.max(at + gap + 2_000_000);
    } else {
        c.v6 = s.conns[0].v6;
    }
    if r.chance(50) {
        // The window grows past what it was when the path fell.
        let until_us = d * r.range(3, 30) as i64;
        c.extra.window_cap = Some(if r.chance(50) {
            WindowCap {
                octets: r.log(300, 4000) as u32,
                until_us,
                then: None,
            }
        } else {
            // A window never over 536 octets bounds the segment (Linux
            // `tcp_bound_to_half_wnd`: the whole window up to 536, half of
            // it past that); it then grows past 536 to less than twice the
            // cut size, so the segment size falls after the cut.
            WindowCap {
                octets: r.range(200, 536) as u32,
                until_us,
                then: Some((
                    r.range(540, 1100) as u32,
                    until_us + d * r.range(4, 40) as i64,
                )),
            }
        });
        c.peer.tcp.rx_bytes = c.peer.tcp.rx_bytes.max(16_384);
    }
}

fn part_acks(r: &mut Rng, c: &mut Conn, s: &mut Scenario) {
    s.chaos.loss_ppm = r.range(50_000, 300_000) as u32;
    s.chaos.until = r.range(1, 20) as i64 * 1_000_000;
    s.finish_at = s.finish_at.max(s.chaos.until + 2_000_000);
    for t in [&mut c.tcp, &mut c.peer.tcp] {
        t.rx_bytes = r.log(150, 3000) as usize;
        t.nagle = r.chance(30);
    }
    let bytes = r.log(500, 60_000);
    c.peer.mode = match r.weighted(&[4, 4, 2]) {
        0 => Mode::Sink,
        1 => Mode::Duplex(bytes),
        _ => Mode::Trickle(bytes, r.log(50, 3000)),
    };
    // Writes of every size some time apart, so the last packet is often short.
    for _ in 0..r.range(5, 60) {
        let at = r.range(0, s.chaos.until as u64) as i64;
        c.actions.push(on_open(at, Act::Send(r.log(1, 3000))));
    }
    if r.chance(50) {
        c.actions.push(on_open(s.chaos.until, Act::Close));
    }
}

/// A segment a side sent, or one delivered to it.
struct Seg {
    at: i64,
    sent: bool,
    len: usize,
    t: Tcp,
}

/// What the link told a side: a Packet Too Big of this size about its
/// connection.
enum Item {
    Seg(Seg),
    TooBig(i64, usize),
}

/// What the side that sends going `way` on connection `c` sent and heard.
fn heard(c: &Conn, out: &Outcome, way: Direction) -> Vec<Item> {
    let own = if way == Direction::Out {
        (c.subject_port, c.peer_port)
    } else {
        (c.peer_port, c.subject_port)
    };
    let mut items = Vec::new();
    for e in &out.events {
        let Some(Packet::Ip(ip)) = wire::parse(&e.frame).map(|f| f.packet) else {
            continue;
        };
        match ip.transport {
            Transport::Tcp(t) => {
                let sent = e.sent && e.direction == way && (t.sport, t.dport) == own;
                let got = !e.sent && e.direction == other(way) && (t.dport, t.sport) == own;
                if sent || got {
                    items.push(Item::Seg(Seg {
                        at: e.time_us,
                        sent,
                        len: ip.total_len,
                        t,
                    }));
                }
            }
            Transport::Icmp {
                kind, code, body, ..
            } if !e.sent && e.direction == other(way) => {
                let v6 = ip.src.is_ipv6();
                if (v6 && kind == 2 || !v6 && kind == 3 && code == 4) && body.len() > 4 {
                    let mtu = if v6 {
                        u32::from_be_bytes([body[0], body[1], body[2], body[3]]) as usize
                    } else {
                        usize::from(u16::from_be_bytes([body[2], body[3]]))
                    };
                    let quoted = &body[4..];
                    let ports = super::frames::view(quoted)
                        .and_then(|v| quoted.get(v.header..v.header + 4))
                        .map(|p| {
                            (
                                u16::from_be_bytes([p[0], p[1]]),
                                u16::from_be_bytes([p[2], p[3]]),
                            )
                        });
                    if ports == Some(own) {
                        items.push(Item::TooBig(e.time_us, mtu));
                    }
                }
            }
            _ => {}
        }
    }
    items
}

/// The sizes, and when, of each Packet Too Big about connection `c` that the
/// stack under test was told.
pub(super) fn too_bigs(c: &Conn, out: &Outcome) -> Vec<(i64, usize)> {
    heard(c, out, Direction::Out)
        .iter()
        .filter_map(|item| match item {
            Item::TooBig(at, mtu) => Some((*at, *mtu)),
            Item::Seg(_) => None,
        })
        .collect()
}

/// `a - b` as a sequence distance.
const fn past(a: u32, b: u32) -> i32 {
    a.wrapping_sub(b) as i32
}

/// The least a retransmission timer waits (Linux's `TCP_RTO_MIN`, and
/// ours): what goes again sooner was not its doing.
const TIMER_US: i64 = 200_000;

/// Longer than a timer without backoff waits on a link whose round trip is
/// at most 60 ms (RFC 6298 2: at least 1 s until it has a sample).
const FIRST_TIMER_US: i64 = 1_500_000;

/// What the plans of this module look at, per connection and sender.
#[must_use]
pub fn rules(
    s: &Scenario,
    out: &Outcome,
    reached: &mut BTreeMap<&'static str, u64>,
) -> Vec<Finding> {
    let mut found = Vec::new();
    for (i, c) in s.conns.iter().enumerate() {
        for way in [Direction::Out, Direction::In] {
            let who = if way == Direction::Out {
                Who::Subject
            } else {
                Who::Peer
            };
            let mut push = |(rule, rfc, detail): (&'static str, &'static str, String)| {
                found.push(Finding {
                    rule,
                    rfc,
                    level: Level::Should,
                    who,
                    item: format!("conn {i}"),
                    detail,
                    first_window: None,
                });
            };
            for next in after_part_acks(&heard(c, out, way)) {
                *reached.entry(next.name(way)).or_default() += 1;
            }
            if c.extra.lose_after_open.is_some_and(|l| l.way == way) {
                let items = heard(c, out, way);
                let lost = out.edge.get(i).is_some_and(|e| e.lost_after_open > 0);
                *reached
                    .entry(if lost {
                        "late-reader: a segment lost after the window opened"
                    } else {
                        "late-reader: no segment lost"
                    })
                    .or_default() += 1;
                after_open(&items, out.elapsed)
                    .into_iter()
                    .for_each(&mut push);
            }
            if s.events
                .iter()
                .filter(|e| matches!(e.net, Net::Mtu(_)))
                .count()
                == 2
                && s.chaos.until == 0
            {
                let items = heard(c, out, way);
                let told = items
                    .iter()
                    .filter(|i| matches!(i, Item::TooBig(..)))
                    .count();
                if told > 0 {
                    *reached
                        .entry(if told > 1 {
                            "two-falls: a sender told twice or more"
                        } else {
                            "two-falls: a sender told once"
                        })
                        .or_default() += 1;
                }
                after_falls(&items, c.v6, 2 * s.chaos.delay_us)
                    .into_iter()
                    .for_each(&mut push);
            }
        }
    }
    found
}

/// What a sender sends first after an ACK that ends inside the last packet it
/// sent.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AfterPart {
    /// Text again, sooner than a timeout can be.
    Early,
    /// Text again, later: a timeout, or a loss probe that waited as long.
    Late,
    /// New text.
    New,
    /// The FIN, with new text or none.
    Fin,
}

impl AfterPart {
    const fn name(self, way: Direction) -> &'static str {
        match (self, way) {
            (Self::Early, Direction::Out) => "part ACK to subject, text again within 200 ms",
            (Self::Late, Direction::Out) => "part ACK to subject, text again later",
            (Self::New, Direction::Out) => "part ACK to subject, new text",
            (Self::Fin, Direction::Out) => "part ACK to subject, FIN",
            (Self::Early, Direction::In) => "part ACK to peer, text again within 200 ms",
            (Self::Late, Direction::In) => "part ACK to peer, text again later",
            (Self::New, Direction::In) => "part ACK to peer, new text",
            (Self::Fin, Direction::In) => "part ACK to peer, FIN",
        }
    }
}

/// What came after each ACK that ends inside the packet with the last octet sent.
fn after_part_acks(items: &[Item]) -> Vec<AfterPart> {
    let mut all = Vec::new();
    // SND.UNA and SND.MAX, the start of the last packet, and when an ACK ended
    // inside it, until the next segment with text or a FIN.
    let mut sent: Option<(u32, u32)> = None;
    let mut last = 0;
    let mut part: Option<i64> = None;
    for item in items {
        let Item::Seg(g) = item else { continue };
        let t = &g.t;
        let end = t.seq.wrapping_add(t.len());
        if t.has(flag::RST) {
            return all;
        }
        let Some((una, max)) = &mut sent else {
            if g.sent && t.has(flag::SYN) {
                (sent, last) = (Some((t.seq, end)), t.seq);
            }
            continue;
        };
        if !g.sent {
            if t.has(flag::ACK) && past(t.ack, *una) > 0 && past(t.ack, *max) <= 0 {
                *una = t.ack;
                let is_inside = past(t.ack, last) > 0 && t.ack != *max;
                part = is_inside.then_some(g.at);
            }
            continue;
        }
        // A probe below SND.UNA carries nothing that is owed.
        if t.is_empty() || past(end, *una) <= 0 {
            continue;
        }
        if let Some(at) = part.take() {
            all.push(if t.has(flag::FIN) {
                AfterPart::Fin
            } else if t.seq == *max {
                AfterPart::New
            } else if g.at - at < TIMER_US {
                AfterPart::Early
            } else {
                AfterPart::Late
            });
        }
        if past(end, *max) >= 0 {
            (*max, last) = (end, t.seq);
        }
    }
    all
}

type Broken = (&'static str, &'static str, String);

/// The window opens with octets of a probe outstanding: they go again at
/// once; and a segment lost after that goes again by a timer without the
/// probes' backoff.
#[allow(
    clippy::too_many_lines,
    reason = "the sender's state and the rules on it, segment by segment"
)]
fn after_open(items: &[Item], end: i64) -> Vec<Broken> {
    let mut found: Vec<Broken> = Vec::new();
    let mut una: Option<u32> = None;
    let mut max: Option<u32> = None;
    let mut window = 1u32;
    let (mut own_scale, mut scale) = (None, None);
    // Since when SND.UNA's octet, sent into a shut window, waits.
    let mut probe: Option<i64> = None;
    // When the window opened last, and when SND.UNA's octet last went.
    let mut opened: Option<i64> = None;
    let mut went: Option<i64> = None;
    let late = |from: i64, at: i64, found: &mut Vec<Broken>| {
        if at - from > TIMER_US {
            found.push((
                "probe-octet-late",
                "RFC 9293 3.8.6.1 (a zero-window probe is no resend of the timer's), SHLD-16 (data in the window is sent again); Linux tcp_ack_probe ends the probe timer and its backoff when the window opens",
                format!(
                    "the window opened at {from} us and the octet its probes carried went at {at} us, {} ms later",
                    (at - from) / 1000
                ),
            ));
        }
    };
    let backed = |from: i64, at: i64, found: &mut Vec<Broken>| {
        if at - from > FIRST_TIMER_US {
            found.push((
                "backoff-after-window-opened",
                "RFC 6298 2 (the RTO is the estimate's), 5.5 (backed off when the timer expires for a loss); Linux tcp_ack_probe sets icsk_backoff to 0 when the window opens",
                format!(
                    "a segment sent at {from} us, after the window opened, went again first at {at} us, {} ms later",
                    (at - from) / 1000
                ),
            ));
        }
    };
    for item in items {
        let Item::Seg(g) = item else { continue };
        let t = &g.t;
        if g.sent {
            if t.has(flag::SYN) {
                own_scale = t.options.wscale;
                una = Some(t.seq);
                max = Some(t.seq.wrapping_add(1));
                continue;
            }
            let last = t.seq.wrapping_add(t.len());
            let Some(u) = una else { continue };
            if t.is_empty() || t.has(flag::RST) {
                continue;
            }
            if past(t.seq, u) <= 0 && past(last, u) > 0 {
                if let Some(from) = probe.take() {
                    late(from, g.at, &mut found);
                } else if let (Some(_), Some(from)) = (opened, went.take()) {
                    backed(from, g.at, &mut found);
                    // Only the first time it goes again.
                    opened = None;
                }
                went = Some(g.at);
            }
            if max.is_none_or(|m| past(last, m) > 0) {
                max = Some(last);
            }
            continue;
        }
        if t.has(flag::RST) {
            return found;
        }
        if t.has(flag::SYN) {
            scale = t.options.wscale;
            window = u32::from(t.window);
            continue;
        }
        if !t.has(flag::ACK) || una.is_some_and(|u| past(t.ack, u) < 0) {
            continue;
        }
        if una != Some(t.ack) {
            una = Some(t.ack);
            probe = None;
            // What is outstanding past the new SND.UNA went at the latest
            // now as far as its timer is concerned (RFC 6298 5.3).
            went = max.is_some_and(|m| past(m, t.ack) > 0).then_some(g.at);
        }
        let shift = if own_scale.is_some() {
            u32::from(scale.unwrap_or(0).min(14))
        } else {
            0
        };
        let now = u32::from(t.window) << shift;
        if window == 0 && now > 0 {
            opened = Some(g.at);
            went = None;
            if max.zip(una).is_some_and(|(m, u)| past(m, u) > 0) {
                probe = Some(g.at);
            }
        } else if now == 0 {
            opened = None;
            probe = None;
        }
        window = now;
    }
    if let Some(from) = probe {
        late(from, end, &mut found);
    } else if let (Some(_), Some(from)) = (opened, went)
        && max.zip(una).is_some_and(|(m, u)| past(m, u) > 0)
    {
        backed(from, end, &mut found);
    }
    found
}

/// Whether the first outstanding segment is lost by the blocks the peer
/// reported above it: three of them apart, or more than two segments' octets
/// (RFC 6675 4, `IsLost`, `DupThresh` 3). It may then go again whatever it
/// did since; Linux, which compares the times of sending (RFC 8985), waits.
fn is_lost(una: u32, sacked: &[(u32, u32)], path: usize) -> bool {
    let mut runs: Vec<(u32, u32)> = Vec::new();
    let mut blocks = sacked.to_vec();
    blocks.sort_by_key(|(a, _)| a.wrapping_sub(una));
    for (a, b) in blocks {
        match runs.last_mut() {
            Some((_, end)) if past(a, *end) <= 0 => {
                if past(b, *end) > 0 {
                    *end = b;
                }
            }
            _ => runs.push((a, b)),
        }
    }
    let octets: usize = runs.iter().map(|(a, b)| b.wrapping_sub(*a) as usize).sum();
    runs.len() >= 3 || octets > 2 * path
}

/// After a Packet Too Big, what was too large goes again before the timer
/// would send it, and what went at a size that fits goes once: not again
/// before an answer to it can have come (`round_trip`).
#[allow(
    clippy::too_many_lines,
    reason = "the sender's state and the rules on it, segment by segment"
)]
fn after_falls(items: &[Item], v6: bool, round_trip: i64) -> Vec<Broken> {
    let mut found: Vec<Broken> = Vec::new();
    let mut una: Option<u32> = None;
    // Each sending of data: from, to, the packet's octets, when.
    let mut sent: Vec<(u32, u32, usize, i64)> = Vec::new();
    let mut path = usize::MAX;
    let mut cut_at: Option<i64> = None;
    let mut duplicates = 0;
    // What the peer reported received past SND.UNA, its runs apart.
    let mut sacked: Vec<(u32, u32)> = Vec::new();
    let mut shut = false;
    // Since when SND.UNA's packet is known to be too large for the path.
    let mut owed: Option<i64> = None;
    for item in items {
        let g = match item {
            Item::TooBig(at, mtu) => {
                if *mtu >= path {
                    continue;
                }
                path = *mtu;
                cut_at = Some(*at);
                let first = una.and_then(|u| {
                    sent.iter()
                        .rev()
                        .find(|(a, b, ..)| past(*a, u) <= 0 && past(*b, u) > 0)
                });
                // Under its least path size Linux keeps segments of that size
                // and lets the path cut them (`ip_rt_min_pmtu`, 552 octets;
                // ours the same), so what fits that goes by the timer.
                let least = if v6 { path } else { path.max(552) };
                if !shut && first.is_some_and(|(_, _, len, _)| *len > least) {
                    owed = Some(*at);
                }
                continue;
            }
            Item::Seg(g) => g,
        };
        let t = &g.t;
        if let Some(from) = owed
            && g.at - from > TIMER_US
        {
            owed = None;
            found.push((
                "cut-segment-late",
                "RFC 1191 6.4 (the resend in immediate response to the smaller path), as Linux tcp_simple_retransmit",
                format!(
                    "a Packet Too Big of {path} at {from} us; the first segment too large for it had not gone again at {} us",
                    g.at
                ),
            ));
        }
        if g.sent {
            if t.has(flag::SYN) {
                una = Some(t.seq);
                sent.clear();
                continue;
            }
            let Some(u) = una else { continue };
            let last = t.seq.wrapping_add(t.len());
            if t.is_empty() || t.has(flag::RST) {
                continue;
            }
            let covers = past(t.seq, u) <= 0 && past(last, u) > 0;
            if covers {
                owed = None;
            }
            if let Some(cut) = cut_at
                && !(covers && (duplicates >= 3 || is_lost(u, &sacked, path)))
                && let Some((a, b, len, at)) = sent.iter().find(|(a, b, len, at)| {
                    *at >= cut
                        && g.at - at < round_trip
                        && *len <= path
                        && past(*a, last) < 0
                        && past(t.seq, *b) < 0
                })
            {
                found.push((
                    "cut-segment-twice",
                    "RFC 1191 6.4 (not several retransmissions of the same data), as Linux tcp_simple_retransmit marks a packet lost once",
                    format!(
                        "octets {}..{} of a {len}-octet packet sent at {at} us, which the path of {path} takes, again at {} us, within a round trip of {round_trip} us",
                        a.wrapping_sub(u),
                        b.wrapping_sub(u),
                        g.at
                    ),
                ));
                return found;
            }
            sent.push((t.seq, last, g.len, g.at));
            continue;
        }
        if t.has(flag::RST) {
            return found;
        }
        if t.has(flag::SYN) || !t.has(flag::ACK) {
            continue;
        }
        sacked.extend(t.options.sack.iter().filter(|(a, _)| past(*a, t.ack) > 0));
        shut = t.window == 0;
        if shut {
            owed = None;
        }
        if una == Some(t.ack) {
            duplicates += u32::from(t.payload.is_empty());
        } else if una.is_none_or(|u| past(t.ack, u) > 0) {
            una = Some(t.ack);
            duplicates = 0;
            owed = None;
            sacked.retain(|(_, b)| past(*b, t.ack) > 0);
            sent.retain(|(_, b, ..)| past(*b, t.ack) > 0);
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Two packets of 300 octets, an ACK, and what the sender sends then.
    #[test]
    fn what_follows_an_ack_inside_the_last_packet_is_told_apart() {
        let seg = |at, sent, seq, ack, flags, len: usize| {
            Item::Seg(Seg {
                at,
                sent,
                len: 40 + len,
                t: Tcp {
                    sport: 1,
                    dport: 2,
                    seq,
                    ack,
                    flags,
                    window: 600,
                    options: wire::TcpOptions::default(),
                    options_len: 0,
                    payload: vec![0; len],
                    checksum_ok: true,
                },
            })
        };
        let then = |ack: u32, at, seq, flags, len| {
            after_part_acks(&[
                seg(0, true, 0, 0, flag::SYN, 0),
                seg(100, false, 0, 1, flag::SYN | flag::ACK, 0),
                seg(200, true, 1, 1, flag::ACK, 300),
                seg(200, true, 301, 1, flag::ACK, 300),
                seg(1000, false, 1, ack, flag::ACK, 0),
                // An ACK of this side owes nothing.
                seg(1000, true, 601, 1, flag::ACK, 0),
                seg(at, true, seq, 1, flags, len),
            ])
        };
        assert_eq!(then(306, 51_000, 306, flag::ACK, 295), [AfterPart::Early]);
        assert_eq!(then(306, 51_000, 301, flag::ACK, 300), [AfterPart::Early]);
        assert_eq!(then(306, 201_000, 306, flag::ACK, 295), [AfterPart::Late]);
        assert_eq!(then(306, 1000, 601, flag::ACK, 300), [AfterPart::New]);
        assert_eq!(
            then(306, 1000, 601, flag::ACK | flag::FIN, 0),
            [AfterPart::Fin]
        );
        assert_eq!(then(301, 51_000, 301, flag::ACK, 300), []);
        assert_eq!(then(601, 1000, 601, flag::ACK, 300), []);
        assert_eq!(then(6, 51_000, 6, flag::ACK, 295), []);
    }
}
