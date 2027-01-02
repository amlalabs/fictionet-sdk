//! What the peer did wrong when a connection went nowhere, read off the
//! frames: a stack that gives an OPEN or a FIN up early, or puts a wrong
//! sequence number on its ACKs, leaves the stack under test waiting as RFC
//! 9293 has it wait. [`judge`](mod@super::judge) asks here for a connection it found
//! stuck or broken, so the failure goes to the end that caused it.

use super::ack_numbers::WINDOW_MAX;
use super::judge::{AckRead, Class, Finding, Level, Who, ack_read};
use super::plan::{Open, Scenario};
use super::world::{Outcome, other};
use crate::app::Mode;
use crate::dst::Net;
use crate::link::Direction;
use crate::stack::TcpState;
use crate::wire::{self, Packet, Tcp, Transport, flag};

/// After how long without an acknowledgment a side may close the connection
/// (RFC 9293 3.8.3: R2 "MUST ... correspond to at least 100 seconds").
const R2_US: i64 = 100_000_000;

/// Longer than any retransmission timeout (RFC 6298 2.5: at most 60 s).
const SILENCE_US: i64 = 65_000_000;
/// The longest retransmission timeout Linux backs off to: `TCP_RTO_MAX`,
/// "((unsigned)(120*HZ))" (include/net/tcp.h).
const RTO_MAX_US: i64 = 120_000_000;
/// RFC 9293 3.8.3: "R2 for a SYN segment MUST be set large enough to
/// provide retransmission of the segment for at least 3 minutes."
const SYN_R2_US: i64 = 180_000_000;

pub const fn lt(a: u32, b: u32) -> bool {
    (b.wrapping_sub(a) as i32) > 0
}

/// A segment of the connection: when, which way, whether it is its sending
/// (else its delivery), and what it was.
pub struct Seen {
    pub at: i64,
    pub way: Direction,
    pub sent: bool,
    pub tcp: Tcp,
}

/// The connection's segments, and when the peer asked the link for the
/// listener's address.
pub(super) fn read(s: &Scenario, out: &Outcome, i: usize) -> (Vec<Seen>, Vec<i64>) {
    let c = &s.conns[i];
    let listener = crate::scenarios::subject_ip(c.v6);
    let (mut seen, mut asked) = (Vec::new(), Vec::new());
    for e in &out.events {
        match wire::parse(&e.frame).map(|f| f.packet) {
            Some(Packet::Arp { op: 1, target, .. })
                if e.sent && e.direction == Direction::In && target == listener =>
            {
                asked.push(e.time_us);
            }
            Some(Packet::Ip(ip)) => match ip.transport {
                Transport::Tcp(tcp) => {
                    let ports = match e.direction {
                        Direction::In => (tcp.sport, tcp.dport),
                        Direction::Out => (tcp.dport, tcp.sport),
                    };
                    if ports == (c.peer_port, c.subject_port) {
                        seen.push(Seen {
                            at: e.time_us,
                            way: e.direction,
                            sent: e.sent,
                            tcp,
                        });
                    }
                }
                Transport::Icmp {
                    kind: 135, body, ..
                } if e.sent
                    && e.direction == Direction::In
                    && body
                        .get(4..20)
                        .and_then(|a| <[u8; 16]>::try_from(a).ok())
                        .is_some_and(|a| std::net::IpAddr::from(a) == listener) =>
                {
                    asked.push(e.time_us);
                }
                _ => {}
            },
            _ => {}
        }
    }
    (seen, asked)
}

/// The peer's OPEN failed before three minutes were over, though nothing
/// refused it and no SYN of it arrived.
fn open_given_up(
    s: &Scenario,
    out: &Outcome,
    i: usize,
    seen: &[Seen],
    asked: &[i64],
) -> Option<String> {
    let (c, side) = (&s.conns[i], &out.subject[i]);
    let failed = out.peer[i].as_ref().is_some_and(|r| r.err != "none");
    let refused = seen.iter().any(|x| {
        !x.sent
            && (x.way == Direction::In && x.tcp.has(flag::SYN)
                || x.way == Direction::Out && x.tcp.has(flag::RST))
    });
    if c.open != Open::SubjectListens
        || side.entered(TcpState::SynReceived)
        || side.synchronized()
        || !failed
        || refused
    {
        return None;
    }
    let last = seen
        .iter()
        .filter(|x| x.sent && x.way == Direction::In)
        .map(|x| x.at)
        .chain(asked.iter().copied())
        .max()
        .unwrap_or(c.peer_at);
    let early = last - c.peer_at + SILENCE_US < SYN_R2_US;
    let ended = out.elapsed - last > SILENCE_US || out.elapsed - c.peer_at < SYN_R2_US;
    (early && ended).then(|| {
        format!(
            "the peer's OPEN at {} us failed ({}) though nothing refused it; its last attempt was at {last} us",
            c.peer_at,
            out.peer[i].as_ref().map_or("", |r| r.err.as_str())
        )
    })
}

/// The peer acknowledged what the stack under test sent only on segments
/// wholly below the window, empty or with text it sent before, which the
/// first check drops, their ACK unread. One past all that was sent is not
/// taken (300210332046, ours>freertos: a forged one, 100000 octets on). Text
/// and a FIN we acknowledge at once move RCV.NXT before the next segment
/// (300230330913, ours>freertos: one FIN four times in an instant, each copy
/// with a newer ACK).
pub fn acks_below_its_sequence(seen: &[Seen]) -> Option<String> {
    let mut rcv_nxt: Option<u32> = None;
    let mut snd_max: Option<u32> = None;
    let (mut taken, mut dropped): (Option<u32>, Option<(u32, u32, i64)>) = (None, None);
    for (k, x) in seen.iter().enumerate() {
        let t = &x.tcp;
        let end = t.seq.wrapping_add(t.len());
        if x.way == Direction::Out && x.sent && !t.has(flag::RST) {
            snd_max = Some(snd_max.map_or(end, |m| if lt(m, end) { end } else { m }));
        }
        if x.way == Direction::Out && x.sent && t.has(flag::ACK) && !t.has(flag::RST) {
            if rcv_nxt.is_none_or(|r| lt(r, t.ack)) {
                rcv_nxt = Some(t.ack);
            }
        } else if x.way == Direction::In && !x.sent && t.has(flag::ACK) && !t.has(flag::RST) {
            let Some(rcv) = rcv_nxt else {
                // SYN-SENT takes the ACK of the SYN,ACK that answers its SYN.
                if t.has(flag::SYN) {
                    taken = Some(t.ack);
                }
                continue;
            };
            if lt(t.seq, rcv) && !lt(rcv, t.seq.wrapping_add(t.len())) {
                if dropped.is_none_or(|(_, a, _)| lt(a, t.ack)) {
                    dropped = Some((t.seq, t.ack, x.at));
                }
            } else if taken.is_none_or(|a| lt(a, t.ack)) && snd_max.is_none_or(|m| !lt(m, t.ack)) {
                taken = Some(t.ack);
            }
            let at_once = || {
                let now = seen[k..].iter().take_while(|y| y.at == x.at);
                now.filter(|y| y.way == Direction::Out && y.sent && y.tcp.has(flag::ACK))
                    .any(|y| !lt(y.tcp.ack, end))
            };
            if !lt(rcv, t.seq) && lt(rcv, end) && at_once() {
                rcv_nxt = Some(end);
            }
        }
    }
    let (seq, ack, at) = dropped?;
    if taken.is_some_and(|a| !lt(a, ack)) {
        return None;
    }
    Some(format!(
        "the peer acknowledged {ack} only on segments wholly below RCV.NXT (SEQ {seq} first at {at} us), where its SND.NXT was acknowledged before: an ACK is <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>, and one that fails the sequence check is dropped"
    ))
}

/// The peer's last word we can read is a window of 0, and it opened the
/// window again only on segments wholly below its own SND.NXT, which the first
/// check drops, their window unread ("If an incoming segment is not
/// acceptable, an acknowledgment should be sent in reply ... After sending
/// the acknowledgment, drop the unacceptable segment"). 300230002267,
/// 300230235842, 300230334720 (ours>freertos): `FreeRTOS`, its FIN sent, sent
/// its window on the FIN's own number and answered the probes the same way
/// or not at all. 300230243809, 300230242030: on a copy of the FIN itself, and a right
/// one 18 s later, when the user timeout had `closed` the connection. Nor is
/// the window of an ACK below SND.UNA read: "If SND.UNA =< SEG.ACK =< SND.NXT,
/// the send window should be updated" (300230051810, a forged one).
fn window_below_its_sequence(seen: &[Seen], closed: i64) -> Option<String> {
    // All it holds is below `next`.
    let below = |t: &Tcp, next: u32| {
        lt(t.seq, next) && !lt(next, t.seq.wrapping_add(t.len())) && !t.has(flag::SYN)
    };
    let mut snd_max: Option<u32> = None;
    let mut rcv_nxt: Option<u32> = None;
    let mut ours_max: Option<u32> = None;
    let mut una: Option<u32> = None;
    let mut low = Vec::new();
    let mut shut = false;
    let mut opened: Option<(u32, u16, i64)> = None;
    for (k, x) in seen.iter().enumerate().take_while(|(_, x)| x.at <= closed) {
        let t = &x.tcp;
        let end = t.seq.wrapping_add(t.len());
        if t.has(flag::RST) || !t.has(flag::ACK) {
            continue;
        }
        match (x.way, x.sent) {
            (Direction::In, true) => {
                if snd_max.is_some_and(|m| below(t, m)) {
                    low.push((t.seq, t.ack, t.window));
                }
                if snd_max.is_none_or(|m| lt(m, end)) {
                    snd_max = Some(end);
                }
            }
            (Direction::Out, true) => {
                if rcv_nxt.is_none_or(|r| lt(r, t.ack)) {
                    rcv_nxt = Some(t.ack);
                }
                if ours_max.is_none_or(|m| lt(m, end)) {
                    ours_max = Some(end);
                }
            }
            // One that acknowledges what was never sent is dropped too.
            (Direction::In, false) if ours_max.is_some_and(|m| lt(m, t.ack)) => {}
            (Direction::In, false) => {
                if rcv_nxt.is_some_and(|r| below(t, r)) {
                    if shut && t.window > 0 && low.contains(&(t.seq, t.ack, t.window)) {
                        opened.get_or_insert((t.seq, t.window, x.at));
                    }
                    continue;
                }
                if una.is_none_or(|u| !lt(t.ack, u)) {
                    una = Some(t.ack);
                    shut = t.window == 0;
                    opened = None;
                }
                // What we acknowledge at once is taken before the next one.
                let taken = seen[k..]
                    .iter()
                    .take_while(|y| y.at == x.at)
                    .any(|y| y.way == Direction::Out && y.sent && !lt(y.tcp.ack, end));
                if taken && rcv_nxt.is_some_and(|r| !lt(r, t.seq) && lt(r, end)) {
                    rcv_nxt = Some(end);
                }
            }
            (Direction::Out, false) => {}
        }
    }
    let (seq, window, at) = opened?;
    Some(format!(
        "after a window of 0 the peer opened it ({window}) only on segments wholly below its SND.NXT (SEQ {seq}, first at {at} us), which are not acceptable: their window is not read"
    ))
}

/// The peer said nothing more on the connection though three or more
/// segments that each owed an ACK reached it over more than 500 ms, and
/// the stack under test ended it (its user timeout, or its keep-alives).
/// Text at RCV.NXT inside the window is acknowledged within 0.5 s (RFC 9293
/// 3.8.6.3, MUST-40), and a segment below the window, a keep-alive or a
/// resending, is answered: "If an incoming segment is not acceptable, an
/// acknowledgment should be sent in reply" (3.10.7.4, first check; 3.8.4).
/// FreeRTOS-Plus-TCP 4.4.2 did neither once its own FIN was acknowledged
/// (1448500008172: nine keep-alives; 1448500005812: 655 octets three times
/// into a window of 655).
fn segments_unanswered(seen: &[Seen]) -> Option<String> {
    let mut peer: Option<(u32, u16)> = None;
    let mut owed: Vec<(i64, u32)> = Vec::new();
    for x in seen {
        let t = &x.tcp;
        if x.way == Direction::In && x.sent {
            owed.clear();
            if t.has(flag::RST) {
                return None;
            }
            if t.has(flag::ACK) {
                peer = Some((t.ack, t.window));
            }
        } else if x.way == Direction::Out
            && !x.sent
            && !t.has(flag::SYN)
            && !t.has(flag::RST)
            && let Some((nxt, window)) = peer
            && (lt(t.seq, nxt) || t.seq == nxt && !t.is_empty() && window > 0)
        {
            owed.push((x.at, t.seq));
        }
    }
    let (first, last) = (owed.first()?, owed.last()?);
    (owed.len() >= 3 && last.0 - first.0 > 500_000).then(|| {
        format!(
            "{} segments that owe an acknowledgment came between {} and {} us (SEQ {} first), and the peer sent nothing more",
            owed.len(),
            first.0,
            last.0,
            first.1
        )
    })
}

/// The peer answered the keep-alives of the stack under test (`<SEQ=SND.NXT-1>`,
/// at most one octet) only with empty segments below its RCV.NXT, which the
/// first check drops with their ACK unread, so the probes went unanswered
/// and the stack under test reset the connection, or ended it at `closed`
/// by its user timeout, which sends nothing. Linux does the same:
/// `tcp_validate_incoming` drops such a segment before `tcp_ack` clears
/// `icsk_probes_out` (`tcp_input.c`). An answer is
/// `<SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>` (RFC 9293 3.10.7.4). DST seed
/// 1420500002275 (ours>freertos).
fn keep_alive_answered_below(seen: &[Seen], closed: Option<i64>) -> Option<String> {
    let (mut rcv, mut nxt): (Option<u32>, Option<u32>) = (None, None);
    let (mut probes, mut below, mut waiting) = (0u32, 0u32, false);
    let mut first: Option<(u32, i64)> = None;
    let mut end = closed;
    for x in seen {
        let t = &x.tcp;
        if t.has(flag::RST) && (x.sent == (x.way == Direction::Out)) {
            // Ours ends it, and a reset that came to us is no timeout.
            end = (x.way == Direction::Out).then_some(x.at);
            break;
        }
        if x.way == Direction::Out && x.sent {
            if t.has(flag::ACK) {
                rcv = Some(t.ack);
            }
            let end = t.seq.wrapping_add(t.len());
            let probe = !t.has(flag::SYN)
                && !t.has(flag::FIN)
                && t.payload.len() <= 1
                && nxt.is_some_and(|n| t.seq == n.wrapping_sub(1));
            if probe {
                probes += 1;
                waiting = true;
            } else if nxt.is_none_or(|n| lt(n, end)) {
                nxt = Some(end);
            }
        } else if x.way == Direction::In && !x.sent {
            let Some(r) = rcv else { continue };
            if !(t.is_empty() && lt(t.seq, r)) {
                // The peer was heard: the count starts again (DST
                // 1427500003060: its FIN came after the first probe).
                (probes, below, waiting, first) = (0, 0, false, None);
            } else if waiting {
                below += 1;
                waiting = false;
                first.get_or_insert((t.seq, x.at));
            }
        }
    }
    // It answered at least one below, and so was there, and no probe
    // acceptably: the rest it left unanswered, where RFC 9293 3.10.7.4 has an
    // ACK sent (and Linux `tcp_validate_incoming` sends one,
    // `tcp_send_dupack`). DST 1427500003060: one answer below of nine probes.
    let end = end.filter(|_| below >= 1 && probes >= 2 && acknowledged_rightly(seen))?;
    let (seq, at) = first?;
    Some(format!(
        "the peer answered {below} of {probes} keep-alives, only with empty segments below RCV.NXT (SEQ {seq} first at {at} us), which the first check drops: an answer is <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>; the stack under test counted them unanswered and ended the connection at {end} us, as Linux does (tcp_validate_incoming drops them before tcp_ack clears icsk_probes_out)"
    ))
}

/// Whether the last ACK of the stack under test is of all that the peer's
/// segments brought it, and of no more: only then is an ACK that the peer
/// misses lost on the way. With its window shut it owes none.
pub(super) fn acknowledged_rightly(seen: &[Seen]) -> bool {
    let ours = |x: &Seen| x.way == Direction::Out && x.sent && x.tcp.has(flag::ACK);
    let Some(last) = seen.iter().rposition(ours) else {
        return true;
    };
    let ack = seen[last].tcp.ack;
    let past = |x: &Seen| lt(ack, x.tcp.seq.wrapping_add(x.tcp.len()));
    let (sent, came): (Vec<_>, Vec<_>) = seen[..last]
        .iter()
        .filter(|x| x.way == Direction::In && !x.tcp.has(flag::RST))
        .partition(|x| x.sent);
    let owed = came.iter().any(|x| !lt(ack, x.tcp.seq) && past(x));
    let below = |x: &&Seen| lt(x.tcp.seq.wrapping_add(x.tcp.len()), ack);
    let made_up = !sent.is_empty() && sent.iter().all(below);
    !made_up && (!owed || seen[last].tcp.window == 0)
}

/// Whether the peer may have closed by R2 before `until`, its `fin` not
/// acknowledged till then. It closes at a timeout, sending nothing (RFC 9293
/// 3.8.3 (b): at R2 "close the connection"; Linux `tcp_write_timeout` calls
/// `tcp_write_err`, no RST): by its timer, within `RTO_MAX_US` of its last
/// send. R2 may have passed by then (DST 1426500007688: ours by its R2 of
/// 180 s). Copies less than 200 ms apart are no timer's (300230160203).
fn fin_past_r2(seen: &[Seen], fin: &Seen, until: i64) -> bool {
    let mut again: Vec<i64> = seen
        .iter()
        .filter(|x| x.sent && x.way == Direction::In && x.at >= fin.at && !x.tcp.is_empty())
        .filter(|x| !x.tcp.has(flag::RST) && x.at < until)
        .map(|x| x.at)
        .collect();
    again.dedup_by(|later, kept| *later - *kept < 200_000);
    again.len() > 3
        && again.last().is_some_and(|last| {
            let closed_by = until.min(last.saturating_add(RTO_MAX_US));
            closed_by - again[0] >= R2_US
        })
}

/// The peer left its FIN unacknowledged, sent nothing for longer than any
/// retransmission timeout, and then knew the connection no more: it went on
/// with neither a retransmission nor the RST of an ABORT. One that sent
/// again for R2 first may close (RFC 9293 3.8.3).
fn fin_given_up(seen: &[Seen]) -> Option<String> {
    let fin = seen
        .iter()
        .find(|x| x.sent && x.way == Direction::In && x.tcp.has(flag::FIN))?;
    let end = fin.tcp.seq.wrapping_add(fin.tcp.len());
    let mut last = fin.at;
    for x in seen.iter().filter(|x| x.at >= fin.at) {
        let t = &x.tcp;
        if x.way == Direction::Out && !x.sent && t.has(flag::ACK) && !lt(t.ack, end) {
            // The peer heard its FIN acknowledged, after the silence or
            // before it.
            if x.at - last > SILENCE_US {
                break;
            }
            return None;
        }
        if x.way == Direction::In && x.sent {
            if t.has(flag::RST) {
                break;
            }
            last = x.at;
        }
    }
    let next = seen
        .iter()
        .filter(|x| x.sent && x.way == Direction::In && x.at > last)
        .map(|x| x.at)
        .next()?;
    let silent = next - last > SILENCE_US && !fin_past_r2(seen, fin, next);
    (silent && acknowledged_rightly(seen)).then(|| {
        format!(
            "the peer left its FIN at {} unacknowledged, sent nothing from {last} to {next} us, and then a reset",
            end.wrapping_sub(1)
        )
    })
}

/// The segment with the highest ACK that the peer read, the last of them: a
/// lower one that the link delivered late says nothing new (102874,
/// ours>smol). `open` says whether it read those that a right stack may read
/// or drop ([`AckRead::Open`]).
fn highest_ack_read(seen: &[Seen], open: bool) -> Option<&Seen> {
    let scale = |way: Direction, sent: bool| {
        seen.iter()
            .find(|x| x.way == way && x.sent == sent && x.tcp.has(flag::SYN))
            .and_then(|x| x.tcp.options.wscale)
    };
    let shift = match (scale(Direction::In, true), scale(Direction::Out, false)) {
        (Some(w), Some(_)) => u32::from(w.min(14)),
        _ => 0,
    };
    // The peer's RCV.NXT and right edge, by its last ACK.
    let mut offered: Option<(u32, u32)> = None;
    let mut high: Option<&Seen> = None;
    for x in seen.iter().filter(|x| x.tcp.has(flag::ACK)) {
        let t = &x.tcp;
        if x.way == Direction::In && x.sent && !t.has(flag::RST) {
            let shift = if t.has(flag::SYN) { 0 } else { shift };
            offered = Some((t.ack, t.ack.wrapping_add(u32::from(t.window) << shift)));
        } else if x.way == Direction::Out && !x.sent {
            let read = offered.map_or(AckRead::Yes, |(nxt, edge)| ack_read(t, nxt, edge));
            if (read == AckRead::Yes || open && read == AckRead::Open)
                && high.is_none_or(|h| !lt(t.ack, h.tcp.ack))
            {
                high = Some(x);
            }
        }
    }
    high
}

/// A fault of the peer by the highest ACK it read, if it is one whether it
/// read the ACKs that a right stack may read or drop, or not.
fn either_way(seen: &[Seen], fault: impl Fn(&Seen) -> Option<String>) -> Option<String> {
    let said = fault(highest_ack_read(seen, true)?)?;
    fault(highest_ack_read(seen, false)?).and(Some(said))
}

/// The octet (or FIN) the peer is owed an ACK for went once and never again, though
/// the window was open and the run went on for `wait` and more after it: many
/// times the first retransmission timeout (RFC 6298 2: 1 s, or what its
/// round trips made of it). A peer that sent anything twice before may be in
/// backoff, up to 60 s (RFC 6298 5.5, and 5.7: no new sample ends it), or
/// Linux's [`RTO_MAX_US`]: its silence is longer than that.
fn never_sent_again(seen: &[Seen], end: i64, wait: i64) -> Option<String> {
    either_way(seen, |heard| never_sent_after(heard, seen, end, wait))
}

/// [`never_sent_again`], by the highest ACK the peer read.
fn never_sent_after(ours: &Seen, seen: &[Seen], end: i64, wait: i64) -> Option<String> {
    // With later ACKs lost, it goes on with the text it knows no ACK of (RFC
    // 6298 5.4: the earliest first; 200003038924, smol>ours, and 469807,
    // ours>smol).
    let una = ours.tcp.ack;
    if ours.tcp.window == 0 || ours.tcp.has(flag::RST) {
        return None;
    }
    let mut sendings = seen.iter().filter(|x| {
        let t = &x.tcp;
        x.way == Direction::In
            && x.sent
            && (!t.payload.is_empty() || t.has(flag::FIN))
            && !lt(una, t.seq)
            && lt(una, t.seq.wrapping_add(t.len()))
    });
    let only = sendings.next()?;
    // The text of a SYN waits for the handshake: a client that got no SYN,ACK
    // sends the SYN again without it (RFC 7413 4.1.3; 896272, smol>linux).
    let since = if only.tcp.has(flag::SYN) {
        seen.iter()
            .find(|x| x.way == Direction::Out && !x.sent && x.tcp.has(flag::SYN))?
            .at
            .max(only.at)
    } else {
        only.at
    };
    if sendings.next().is_some() || end - since < wait {
        return None;
    }
    // Reset since: nothing is owed.
    let over = seen.iter().any(|x| x.tcp.has(flag::RST));
    let mut sent: Option<u32> = None;
    let backed_off = seen
        .iter()
        .filter(|x| x.way == Direction::In && x.sent && x.at < only.at && !x.tcp.is_empty())
        .any(|x| {
            let again = sent.is_some_and(|s| lt(x.tcp.seq, s));
            let end = x.tcp.seq.wrapping_add(x.tcp.len());
            if sent.is_none_or(|s| lt(s, end)) {
                sent = Some(end);
            }
            again
        });
    let silent = !backed_off || end - since >= wait.max(RTO_MAX_US);
    (!over && silent).then(|| {
        format!(
            "the peer sent the octet {una} once, at {} us, and never again in the {} ms to the end of the run; it was not acknowledged",
            only.at,
            (end - only.at) / 1000
        )
    })
}

/// Where the peer had closed the connection, its own octets unacknowledged
/// for R2 (RFC 9293 3.8.3 (b): "close the connection"): the first segment it
/// then answers with a reset (3.10.7.1).
fn closed_after_r2(seen: &[Seen]) -> Option<usize> {
    let reset = seen
        .iter()
        .position(|x| x.way == Direction::In && x.sent && x.tcp.has(flag::RST))?;
    let asked = (0..reset)
        .rev()
        .find(|k| seen[*k].way == Direction::Out && !seen[*k].sent)?;
    let una = seen[asked].tcp.ack;
    seen[..asked]
        .iter()
        .any(|x| {
            let end = x.tcp.seq.wrapping_add(x.tcp.len());
            x.way == Direction::In
                && x.sent
                && !lt(una, x.tcp.seq)
                && lt(una, end)
                && seen[asked].at - x.at >= R2_US
        })
        .then_some(asked)
}

/// Text of the stack under test's that reached the peer, which its
/// application read, and no segment at all came back for longer than 0.5 s,
/// until the same text came again: "The delay MUST be less than 0.5
/// seconds" (RFC 9293 3.8.6.3, MUST-40), and the copy is old, which gets an
/// ACK (3.10.7.4). DST 1427500001275 (ours>freertos): FreeRTOS-Plus-TCP,
/// after its FIN, read 30 octets at 274 ms and answered neither them nor
/// the copies at 475 and 877 ms.
pub fn text_never_acknowledged(read: u64, seen: &[Seen]) -> Option<String> {
    let iss = seen
        .iter()
        .find(|x| x.way == Direction::Out && x.tcp.has(flag::SYN))?
        .tcp
        .seq;
    seen.iter().enumerate().find_map(|(k, x)| {
        let t = &x.tcp;
        if x.way != Direction::Out || x.sent || t.payload.is_empty() || t.has(flag::RST) {
            return None;
        }
        let end = t.seq.wrapping_add(t.payload.len() as u32);
        if u64::from(end.wrapping_sub(iss).wrapping_sub(1)) > read {
            return None;
        }
        let again = seen[k + 1..].iter().find(|y| {
            y.way == Direction::Out
                && !y.sent
                && y.tcp.seq == t.seq
                && !y.tcp.payload.is_empty()
                && y.at > x.at + 500_000
        })?;
        let answered = seen[k..]
            .iter()
            .any(|y| y.way == Direction::In && y.sent && y.at >= x.at && y.at <= again.at);
        (!answered).then(|| {
            format!(
                "text {}..{end} reached the peer at {} us, and it read it; nothing came back before the copy at {} us",
                t.seq, x.at, again.at
            )
        })
    })
}

/// The stack under test gave up at `closed`, R2 after it first sent an octet
/// (RFC 9293 3.8.3), and the last copy that came to the peer, 10 s and more
/// before, drew nothing: "When the receiving TCP peer has a zero window and
/// a segment arrives, it must still send an acknowledgment" (3.8.6.1).
/// 128807 (ours>formal): the link lost seven probes of a shut window, and
/// the eighth, 60 s before the end, got its answer after 69 s.
pub fn last_copy_unanswered(closed: i64, seen: &[Seen]) -> Option<String> {
    let before = &seen[..seen.partition_point(|x| x.at < closed)];
    let last = before.iter().rposition(|x| {
        x.way == Direction::Out && !x.sent && !x.tcp.payload.is_empty() && !x.tcp.has(flag::RST)
    })?;
    let (at, seq) = (before[last].at, before[last].tcp.seq);
    let first = before
        .iter()
        .find(|x| x.way == Direction::Out && x.sent && x.tcp.seq == seq)?;
    let answered = before[last..]
        .iter()
        .any(|x| x.way == Direction::In && x.sent);
    (!answered && closed - at >= 10_000_000 && closed - first.at >= R2_US).then(|| {
        format!(
            "octets sent again from {seq} on reached the peer at {at} us, and it answered nothing in the {} ms to the end of R2",
            (closed - at) / 1000
        )
    })
}

/// The peer has more to send, every octet it sent was acknowledged, the last
/// window it heard is 0, and it sent nothing since for longer than any
/// retransmission timeout, nor asked the link for our address: "The sending
/// TCP peer must regularly transmit at least one octet of new data (if
/// available)" (RFC 9293 3.8.6.1). 2872 (ours>formal): the link lost the ACK
/// that opened the window. The window field of a reset is no window.
pub fn window_never_probed(asked: &[i64], seen: &[Seen], end: i64) -> Option<String> {
    let of = |way, sent| seen.iter().filter(move |x| (x.way, x.sent) == (way, sent));
    if of(Direction::In, true).any(|x| x.tcp.flags & (flag::FIN | flag::RST) != 0) {
        return None;
    }
    either_way(seen, |heard| {
        let ack = heard.tcp.ack;
        let unacknowledged =
            of(Direction::In, true).any(|x| lt(ack, x.tcp.seq.wrapping_add(x.tcp.len())));
        let spoke = of(Direction::In, true).any(|x| x.at > heard.at);
        (heard.tcp.window == 0
            && !heard.tcp.has(flag::RST)
            && !unacknowledged
            && !spoke
            && end - heard.at > SILENCE_US
            && asked.iter().all(|at| *at <= heard.at))
        .then(|| {
            format!(
                "the peer heard a window of 0 at {ack} at {} us and sent no probe in the {} ms to the end of the run",
                heard.at,
                (end - heard.at) / 1000
            )
        })
    })
}

/// The peer took the stack under test's FIN and every octet of its own was
/// acknowledged to it with a window open, and for longer than any
/// retransmission timeout it sent nothing more, not its FIN either, nor did
/// it ask the link for our address. Its application closes when it reads the
/// end, which it may begin `wait` late. 740781 (ours>smol): smoltcp asked for
/// another address, a duplicate, once a second, and its limit of one request a
/// second is for all of them.
pub fn never_closed(wait: i64, asked: &[i64], seen: &[Seen], end: i64) -> Option<String> {
    let of = |way, sent| seen.iter().filter(move |x| (x.way, x.sent) == (way, sent));
    if of(Direction::In, true).any(|x| x.tcp.flags & (flag::FIN | flag::RST) != 0) {
        return None;
    }
    let fin = fin_end(Direction::Out, seen)?;
    let last = of(Direction::In, true).next_back()?;
    either_way(seen, |heard| {
        let unacknowledged =
            of(Direction::In, true).any(|x| lt(heard.tcp.ack, x.tcp.seq.wrapping_add(x.tcp.len())));
        let since = last.at.max(heard.at);
        (last.tcp.ack == fin
            && !unacknowledged
            && heard.tcp.window > 0
            && end - since > wait.saturating_add(SILENCE_US)
            && asked.iter().all(|at| *at <= since))
        .then(|| {
            format!(
                "the peer acknowledged our FIN at {} us and sent neither its own nor anything else in the {} ms to the end of the run",
                last.at,
                (end - since) / 1000
            )
        })
    })
}

/// Data the stack under test sent again and again reached the peer, and
/// nothing came back: neither its ACK nor, where the peer had it already,
/// the ACK an old segment gets.
pub fn resent_unanswered(seen: &[Seen]) -> Option<String> {
    // Octets, or a keep-alive, whose number the peer has had (RFC 9293
    // 3.8.4): both call for an ACK. An empty segment from RCV.NXT, as the
    // peer's ACKs give it, to the right edge it offered is acceptable and
    // calls for none (3.10.7.4), the edge itself too as Linux takes it
    // (`tcp_sequence`: dropped only `if (after(seq, tp->rcv_nxt +
    // tcp_receive_window(tp)))`; rfc/tcp/DEVIATIONS.md "An empty segment at
    // the right window edge is acceptable"). DST 1449000017544 (smol>ours):
    // after a timeout smol resent from SND.UNA, and its empty segments at
    // its SND.NXT, the right edge ours offered, were below octets it had
    // sent before.
    let scale = |way: Direction| {
        seen.iter()
            .find(|x| x.way == way && x.sent && x.tcp.has(flag::SYN))
            .and_then(|x| x.tcp.options.wscale)
    };
    let shift = match (scale(Direction::In), scale(Direction::Out)) {
        (Some(w), Some(_)) => u32::from(w.min(14)),
        _ => 0,
    };
    let mut heard: Option<(u32, u32)> = None;
    let mut sent: Option<u32> = None;
    let mut calls = vec![false; seen.len()];
    for (x, calls) in seen.iter().zip(&mut calls) {
        let t = &x.tcp;
        if x.way == Direction::In && x.sent && t.has(flag::ACK) && !t.has(flag::RST) {
            let shift = if t.has(flag::SYN) { 0 } else { shift };
            let edge = t.ack.wrapping_add(u32::from(t.window) << shift);
            heard = Some(match heard {
                Some((ack, most)) => (
                    if lt(ack, t.ack) { t.ack } else { ack },
                    if lt(most, edge) { edge } else { most },
                ),
                None => (t.ack, edge),
            });
        }
        if x.way != Direction::Out || t.has(flag::RST) {
            continue;
        }
        let end = t.seq.wrapping_add(t.len());
        let in_window = heard.is_some_and(|(ack, edge)| !lt(t.seq, ack) && !lt(edge, t.seq));
        *calls = !x.sent
            && (!t.payload.is_empty()
                || t.is_empty() && sent.is_some_and(|s| lt(t.seq, s)) && !in_window);
        if sent.is_none_or(|s| lt(s, end)) {
            sent = Some(end);
        }
    }
    let seen = &seen[..closed_after_r2(seen).unwrap_or(seen.len())];
    // What was delivered to it between two segments of its own, and after
    // its last.
    let spoke: Vec<usize> = (0..seen.len())
        .filter(|k| {
            let x = &seen[*k];
            x.way == Direction::In && x.sent && !x.tcp.has(flag::RST)
        })
        .collect();
    spoke.iter().enumerate().find_map(|(k, from)| {
        let to = spoke.get(k + 1).copied().unwrap_or(seen.len());
        let data: Vec<&Seen> = seen[*from..to]
            .iter()
            .zip(&calls[*from..to])
            .filter(|(_, calls)| **calls)
            .map(|(x, _)| x)
            .collect();
        let seq = data.last()?.tcp.seq;
        let again = data.iter().filter(|x| x.tcp.seq == seq).count();
        let span = data.last()?.at - data.first()?.at;
        // What it sends soon after the last of them may be the answer.
        let answered = seen
            .get(to)
            .is_some_and(|x| x.at - data[data.len() - 1].at < 1_000_000);
        // "The delay MUST be less than 0.5 seconds" (RFC 9293 3.8.6.3).
        let silent = again >= 3 && span > 2_500_000 || again == 2 && span > 10_000_000;
        (silent && !answered).then(|| {
            format!(
                "{again} sendings of the octets from {seq} reached the peer over {} ms after its segment at {} us, and it answered none",
                span / 1000,
                seen[*from].at
            )
        })
    })
}

/// The peer reset our FIN, though it had sent its own, which we
/// acknowledged: it had forgotten a connection whose other half was open.
fn fin_wait_2_given_up(seen: &[Seen]) -> Option<String> {
    let at = seen
        .iter()
        .position(|x| x.sent && x.way == Direction::In && x.tcp.has(flag::FIN))?;
    let fin = &seen[at];
    let end = fin.tcp.seq.wrapping_add(fin.tcp.len());
    // One before the FIN was sent is a forged one (300230132398,
    // ours>freertos: 100000 octets on).
    let heard = at
        + seen[at..].iter().position(|x| {
            x.way == Direction::Out && !x.sent && x.tcp.has(flag::ACK) && !lt(x.tcp.ack, end)
        })?;
    // It gave its FIN up first (2818, formal>ours: every ACK of it was lost
    // or never sent, for 230 s).
    if fin_past_r2(seen, fin, seen[heard].at) {
        return None;
    }
    // It had acknowledged our FIN too: it was in LAST-ACK, which ends on
    // that ACK (RFC 9293 3.10.7.4 fifth step).
    if both_finished(seen) {
        return None;
    }
    let ours = seen[heard..].iter().position(|x| {
        // An old SYN,ACK the link delivers late is not our going on
        // (300210330680, ours>freertos).
        let t = &x.tcp;
        x.way == Direction::Out && !x.sent && !t.is_empty() && !t.has(flag::SYN)
    })?;
    // A reset of ours that reached it first ended the connection (RFC 9293
    // 3.10.7.4; 1400000151017: our user timeout's ABORT, then a SYN), but
    // not one outside every window: "silently drop the segment" (there;
    // 300230299234: a forged one).
    if seen[heard..heard + ours].iter().any(|x| {
        let past = x.tcp.seq.wrapping_sub(fin.tcp.ack);
        x.way == Direction::Out && !x.sent && x.tcp.has(flag::RST) && past < WINDOW_MAX
    }) {
        return None;
    }
    let answer = seen[heard + ours..]
        .iter()
        .find(|x| x.way == Direction::In && x.sent)?;
    (answer.tcp.has(flag::RST)).then(|| {
        format!(
            "the peer heard its FIN acknowledged at {} us, and reset the connection when we sent on at {} us",
            seen[heard].at,
            seen[heard + ours].at
        )
    })
}

/// Whether the peer, in SYN-SENT, went on from a SYN,ACK that does not
/// acknowledge its SYN, where RFC 9293 3.10.7.3 has it send a reset: the
/// streams' octets are then out of step by its fault. So too in
/// SYN-RECEIVED ([`wrong_ack_of_its_syn`]).
pub(super) fn took_a_wrong_syn_ack(s: &Scenario, out: &Outcome, i: usize) -> bool {
    let seen = read(s, out, i).0;
    wrong_syn_ack(&seen) || wrong_ack_of_its_syn(&seen)
}

/// Whether `ack` takes a SYN that reached the stack under test before `seen`
/// ends and that the peer never sent, so the run forged it. An ACK of any
/// other number is the stack under test's own fault.
fn takes_a_forged_syn(seen: &[Seen], ack: u32) -> bool {
    let syn = |x: &&Seen| {
        x.way == Direction::In && x.tcp.has(flag::SYN) && x.tcp.seq.wrapping_add(x.tcp.len()) == ack
    };
    let (sent, came): (Vec<_>, Vec<_>) = seen.iter().filter(syn).partition(|x| x.sent);
    sent.is_empty() && !came.is_empty()
}

/// Whether the peer, in SYN-RECEIVED with only its SYN sent, went on from
/// an ACK under its RCV.NXT of what it never sent. RFC 9293 3.10.7.4, fifth
/// step: "If the segment acknowledgment is not acceptable, form a reset
/// segment <SEQ=SEG.ACK><CTL=RST> and send it." 300230015300, 300230125911
/// (ours>freertos): a forged SYN came to us before its SYN,ACK, and it took
/// our ACK of the forged one.
fn wrong_ack_of_its_syn(seen: &[Seen]) -> bool {
    let mut syn: Option<(u32, u32)> = None;
    for (k, x) in seen.iter().enumerate() {
        let t = &x.tcp;
        match (x.way, x.sent) {
            (Direction::In, true) if t.has(flag::SYN) && t.has(flag::ACK) => {
                syn = Some((t.seq, t.ack));
            }
            (Direction::In, true) => return false,
            (Direction::Out, false) if t.has(flag::ACK) && !t.has(flag::SYN) => {
                let Some((iss, rcv)) = syn else { continue };
                if t.has(flag::RST) || t.seq != rcv {
                    continue;
                }
                return t.ack != iss.wrapping_add(1)
                    && takes_a_forged_syn(&seen[..k], t.ack)
                    && seen[k..]
                        .iter()
                        .find(|y| y.way == Direction::In && y.sent)
                        .is_some_and(|y| !y.tcp.has(flag::RST) && !y.tcp.has(flag::SYN));
            }
            _ => {}
        }
    }
    false
}

fn wrong_syn_ack(seen: &[Seen]) -> bool {
    let syn = |x: &&Seen| x.way == Direction::In && x.sent && x.tcp.has(flag::SYN);
    let Some(first) = seen.iter().find(syn) else {
        return false;
    };
    let wrong = seen.iter().position(|x| {
        x.way == Direction::Out
            && !x.sent
            && x.tcp.has(flag::SYN)
            && x.tcp.has(flag::ACK)
            && x.tcp.ack != first.tcp.seq.wrapping_add(1)
    });
    wrong.is_some_and(|at| {
        let answer = seen[at..].iter().find(|x| x.way == Direction::In && x.sent);
        takes_a_forged_syn(&seen[..at], seen[at].tcp.ack)
            && answer.is_some_and(|x| !x.tcp.has(flag::RST) && x.tcp.has(flag::ACK))
            && !seen[..at]
                .iter()
                .any(|x| x.way == Direction::In && x.sent && x.tcp.has(flag::ACK))
    })
}

/// Whether the stack under test, a listener, took its IRS from a SYN the
/// peer never sent: the SYN,ACK it sent last before ESTABLISHED does not
/// acknowledge the peer's SYN. A SYN in LISTEN sets IRS to SEG.SEQ (RFC
/// 9293 3.10.7.2), whoever sent it, and the peer's text that overlaps
/// RCV.NXT then is trimmed as old (3.10.7.4); Linux's `tcp_check_req`
/// takes it the same way, by `tcp_in_window` against the request's
/// `rcv_nxt`. Not so when it had answered the peer's SYN under the same
/// number: then the peer's ACK of that answer opened the other connection,
/// and two choices of an ISN must differ (3.4.1). DST 1427000035373: a
/// forged SYN ten octets on, and the first ten octets were lost to the read.
pub(super) fn irs_not_the_peers(s: &Scenario, out: &Outcome, i: usize) -> bool {
    synchronized_at(&out.subject[i].states)
        .is_some_and(|at| irs_from_another_syn(&read(s, out, i).0, at))
}

/// When the listener's SYN was acknowledged: it entered ESTABLISHED, or
/// CLOSE-WAIT at once when the ACK came with the peer's FIN (RFC 9293
/// 3.10.7.4, fifth and eighth steps, in one segment). DST 1449000026711
/// (ours>smol): SYN-RECEIVED, then CLOSE-WAIT on a FIN of 152 octets.
fn synchronized_at(states: &[(i64, TcpState)]) -> Option<i64> {
    states
        .iter()
        .find(|(_, st)| matches!(st, TcpState::Established | TcpState::CloseWait))
        .map(|(at, _)| *at)
}

fn irs_from_another_syn(seen: &[Seen], established: i64) -> bool {
    let Some(syn) = seen.iter().find(|x| {
        x.way == Direction::In && x.sent && x.tcp.has(flag::SYN) && !x.tcp.has(flag::ACK)
    }) else {
        return false;
    };
    let peers = syn.tcp.seq.wrapping_add(1);
    let mut answers = seen.iter().filter(|x| {
        x.way == Direction::Out
            && x.sent
            && x.at <= established
            && x.tcp.has(flag::SYN)
            && x.tcp.has(flag::ACK)
    });
    answers.clone().next_back().is_some_and(|last| {
        last.tcp.ack != peers && !answers.any(|x| x.tcp.ack == peers && x.tcp.seq == last.tcp.seq)
    })
}

/// The peer sent a FIN under the number of an octet it had sent before: it
/// is old wherever it arrives, every one is answered with an ACK, and a peer
/// that answers that with the same FIN never stops.
fn misplaced_fin(seen: &[Seen]) -> Option<String> {
    let mut end: Option<u32> = None;
    for x in seen.iter().filter(|x| x.sent && x.way == Direction::In) {
        let t = &x.tcp;
        let last = t.seq.wrapping_add(t.payload.len() as u32);
        if t.has(flag::FIN)
            && let Some(end) = end.filter(|end| lt(last, *end))
        {
            return Some(format!(
                "the peer sent a FIN under {last} at {} us, after octets up to {end}",
                x.at
            ));
        }
        if !t.payload.is_empty() && end.is_none_or(|e| lt(e, last)) {
            end = Some(last);
        }
    }
    None
}

/// The faults of the peer behind a connection whose frames went round and
/// round.
pub(super) fn loops(s: &Scenario, out: &Outcome, i: usize) -> Vec<Finding> {
    let seen = read(s, out, i).0;
    let found = [
        (
            "fin-misplaced",
            "RFC 9293 3.4 (each octet, and the FIN after them, has a number of its own)",
            misplaced_fin(&seen),
        ),
        (
            "fin-resent-at-once",
            "RFC 6298 5 (\"a segment is never retransmitted too early, i.e., less than one RTO after the previous transmission of that segment\")",
            fin_resent_at_once(&seen),
        ),
    ];
    found
        .into_iter()
        .filter_map(|(rule, rfc, detail)| Some((rule, rfc, detail?)))
        .map(|(rule, rfc, detail)| Finding {
            rule,
            rfc,
            level: Level::Must,
            who: Who::Peer,
            item: format!("conn {i}"),
            detail,
            first_window: None,
        })
        .collect()
}

/// The peer sent one FIN a hundred times, each within 10 ms of the one
/// before: it answers an ACK with the FIN, not with its timer, and a side
/// that answers every segment outside its window with an ACK (RFC 9293
/// 3.10.7.4, first step) gets it back for ever. 300210112242
/// (ours>freertos): a forged SYN had opened the stack under test at another
/// sequence number, and `FreeRTOS` sent its FIN 50000 times in 2.7 s.
fn fin_resent_at_once(seen: &[Seen]) -> Option<String> {
    let (mut last, mut times) = (None::<(u32, i64)>, 0);
    for x in seen.iter().filter(|x| x.sent && x.way == Direction::In) {
        if !x.tcp.has(flag::FIN) {
            continue;
        }
        let again = last.is_some_and(|(seq, at)| seq == x.tcp.seq && x.at - at < 10_000);
        times = if again { times + 1 } else { 1 };
        last = Some((x.tcp.seq, x.at));
        if times == 100 {
            return acknowledged_rightly(seen).then(|| {
                format!(
                    "the peer sent the FIN at {} a hundred times to {} us, each less than 10 ms after the one before",
                    x.tcp.seq, x.at
                )
            });
        }
    }
    None
}

/// The peer's application was told of a reset though none reached it and
/// both FINs were acknowledged: the connection had ended as it should. (One
/// that ended before that may have been given up, which the harness's
/// applications call a reset too.)
fn reset_out_of_nothing(out: &Outcome, i: usize, seen: &[Seen]) -> Option<String> {
    let told = out.peer[i].as_ref().is_some_and(|r| r.err == "reset");
    let reached = seen
        .iter()
        .any(|x| x.way == Direction::Out && !x.sent && x.tcp.has(flag::RST));
    (told && !reached && both_finished(seen)).then(|| {
        "the peer's application was told of a reset, though none reached it and both FINs were acknowledged".into()
    })
}

/// Whether each side's FIN was acknowledged by a segment its sender was
/// given, and the other side had sent (300230169016: a forged one had not).
fn both_finished(seen: &[Seen]) -> bool {
    [Direction::In, Direction::Out].into_iter().all(|way| {
        fin_end(way, seen).is_some_and(|end| {
            seen.iter()
                .any(|x| !x.sent && x.way != way && x.tcp.has(flag::ACK) && !lt(x.tcp.ack, end))
                && seen
                    .iter()
                    .any(|x| x.sent && x.way != way && x.tcp.has(flag::ACK) && !lt(x.tcp.ack, end))
        })
    })
}

/// The number past the FIN of the end that sends `way`. A FIN on the number
/// its sender's SYN took is no FIN the other end can take: that number is
/// behind RCV.NXT (RFC 9293 3.4; smoltcp closing in SYN-RECEIVED,
/// 1400000078352). The ACK that seems to cover it covers the SYN.
fn fin_end(way: Direction, seen: &[Seen]) -> Option<u32> {
    let first = |f: u8| seen.iter().find(|x| x.sent && x.way == way && x.tcp.has(f));
    let fin = &first(flag::FIN)?.tcp;
    let syn = first(flag::SYN).map(|x| x.tcp.seq);
    (syn != Some(fin.seq)).then(|| fin.seq.wrapping_add(fin.len()))
}

/// The peer reset a connection that was good: its application asked for no
/// reset and set no timeout, nothing told it of an error, and no R2 had run.
/// `quiet` says that the plan gives it none of these.
fn reset_for_nothing(quiet: bool, told: bool, seen: &[Seen]) -> Option<String> {
    let reached = seen
        .iter()
        .any(|x| x.way == Direction::Out && !x.sent && x.tcp.has(flag::RST));
    if !quiet || !told || reached {
        return None;
    }
    let up = seen.iter().position(|x| {
        x.way == Direction::In && x.sent && x.tcp.has(flag::ACK) && !x.tcp.has(flag::SYN)
    })?;
    let reset = up
        + seen[up..]
            .iter()
            .position(|x| x.way == Direction::In && x.sent && x.tcp.has(flag::RST))?;
    // Text right at its RCV.NXT brought it.
    let next = seen[up].tcp.ack;
    let text = seen[up..reset]
        .iter()
        .rev()
        .find(|x| x.way == Direction::Out && !x.sent)?;
    (text.tcp.seq == next && !text.tcp.payload.is_empty() && seen[reset].at - seen[0].at < R2_US)
        .then(|| {
            format!(
                "the peer, ESTABLISHED, reset the connection at {} us for {} octets right at its RCV.NXT",
                seen[reset].at,
                text.tcp.payload.len()
            )
        })
}

/// The peer, whose application reads all that comes `wait` us after the
/// first octets reach it (`None`: it does not read), keeps its window shut:
/// for longer than R2 after that it answered each probe with a window of 0,
/// with all it was given acknowledged. A window of 0 the link wrote over
/// the peer's (`cut`, when the edge's [`Shrink`](super::plan::Shrink) cut
/// one) is not the peer's: DST seed 1421500000157 (gvisor>ours), where
/// every window of 0 was the link's. An application that waits, then reads
/// (`app::Mode::Hold`, `Idle`), reads from then on: DST 1432500003849
/// (ours>gvisor, `Idle(52)`): from 1.2 s on, gVisor answered every probe
/// with a window of 0, the last at 207 s.
pub fn window_shut_for_good(
    wait: Option<i64>,
    seen: &[Seen],
    cut: &[i64],
    end: i64,
) -> Option<String> {
    let from = seen
        .iter()
        .find(|x| x.way == Direction::Out && !x.sent && !x.tcp.payload.is_empty())?
        .at
        .saturating_add(wait?);
    let mut cut = cut.to_vec();
    let acks: Vec<&Seen> = seen
        .iter()
        .filter(|x| x.way == Direction::In && x.sent && x.tcp.has(flag::ACK))
        .filter(|x| {
            let written = x.tcp.window == 0
                && cut
                    .iter()
                    .position(|t| *t == x.at)
                    .map(|k| cut.swap_remove(k))
                    .is_some();
            !written
        })
        .collect();
    let shut = acks
        .iter()
        .rev()
        .take_while(|x| x.tcp.window == 0 && !x.tcp.has(flag::RST) && x.at >= from)
        .collect::<Vec<_>>();
    let (last, first) = (shut.first()?, shut.last()?);
    (shut.len() > 4 && end - first.at > R2_US && last.tcp.ack == first.tcp.ack).then(|| {
        format!(
            "the peer offered a window of 0 in {} segments from {} to {} us and to the end of the run, though its application reads",
            shut.len(),
            first.at,
            last.at
        )
    })
}

/// How long after the first octets reach the peer an application that writes
/// all it has, closes, and then reads (`app::Mode::Source`, `Trickle`) reads
/// for certain: its FIN was sent (300202001050, ours>gvisor: gVisor sent its
/// FIN at 1.01 s and answered every probe to 425 s with a window of 0).
fn reads_after_its_fin(seen: &[Seen]) -> Option<i64> {
    let octets = |x: &&Seen| x.way == Direction::Out && !x.sent && !x.tcp.payload.is_empty();
    let fin = |x: &&Seen| x.way == Direction::In && x.sent && x.tcp.has(flag::FIN);
    let first = seen.iter().find(octets)?.at;
    Some((seen.iter().find(fin)?.at - first).max(0))
}

/// The peer's FIN is numbered before the end of the `tx` octets its stack
/// took from its application: a CLOSE has the FIN wait "until all preceding
/// SENDs have been segmentized" (RFC 9293 3.10.4). 300203000347 (ours>lwip):
/// of 3000 octets lwIP sent 2772 and a FIN after them, into a window of 24
/// octets, and never the other 228.
fn fin_before_text(tx: u64, seen: &[Seen]) -> Option<String> {
    let sent = || seen.iter().filter(|x| x.sent && x.way == Direction::In);
    let first = sent()
        .find(|x| x.tcp.has(flag::SYN))?
        .tcp
        .seq
        .wrapping_add(1);
    let fin = sent().find(|x| x.tcp.has(flag::FIN))?;
    let end = fin.tcp.seq.wrapping_add(fin.tcp.payload.len() as u32);
    let before = u64::from(end.wrapping_sub(first));
    (before < tx).then(|| {
        format!(
            "the peer sent its FIN at {} us after {before} of the {tx} octets its application wrote",
            fin.at
        )
    })
}

/// The peer has more to send (`all` octets, of which the stack under test
/// `read` some), the window is open, nothing is outstanding, and it sends
/// nothing to the `end` of the run: a sender that holds a small segment back
/// sends it after an override timeout of 0.1 to 1 s.
/// The octets past the subject's SYN that the peer acknowledged (with the
/// subject's FIN, one more).
fn taken(seen: &[Seen]) -> u64 {
    let Some(isn) = seen
        .iter()
        .find(|x| x.way == Direction::Out && x.tcp.has(flag::SYN))
        .map(|x| x.tcp.seq.wrapping_add(1))
    else {
        return 0;
    };
    let mut top = isn;
    for x in seen {
        if x.way == Direction::In && x.sent && x.tcp.has(flag::ACK) && lt(top, x.tcp.ack) {
            top = x.tcp.ack;
        }
    }
    u64::from(top.wrapping_sub(isn))
}

///
/// The window is the one RFC 9293 3.10.7.4 leaves: a segment whose SEG.SEQ is
/// below SND.WL1 moves SND.UNA but does not set SND.WND, so the right edge
/// stays (seeds 617 and 953 of `--plans two-falls`, smol>ours: smoltcp's
/// resends carried an old SEG.SEQ, a new ACK and a window of 1088, and its
/// newer ACKs lay past our window). When only that rule shuts the window,
/// the finding is `held-back-rfc-window` (`true`), an allowed choice, not
/// this one: Linux takes the window of any segment that acknowledges new
/// data (`tcp_may_update_window`).
#[allow(
    clippy::too_many_lines,
    reason = "the window both rules leave, segment by segment"
)]
fn held_back(all: u64, read: u64, seen: &[Seen], end: i64) -> Option<(bool, String)> {
    const WAIT: i64 = 10_000_000;
    let scale = |way: Direction| {
        seen.iter()
            .find(|x| x.way == way && x.sent && x.tcp.has(flag::SYN))
            .and_then(|x| x.tcp.options.wscale)
    };
    // Each side's windows are scaled by the shift it sent (RFC 7323 2.3).
    let (shift, out_shift) = match (scale(Direction::In), scale(Direction::Out)) {
        (Some(w), Some(v)) => (u32::from(w.min(14)), u32::from(v.min(14))),
        _ => (0, 0),
    };
    // Whether a SYN reached it, the right edge it offered, the window of the
    // last segment it could read, and that one's ACK.
    let (mut synchronized, mut edge) = (false, None);
    let mut rcv_nxt: Option<u32> = None;
    let mut heard: Option<(u32, u16)> = None;
    // SND.WL1 and SND.WL2, SND.WND as RFC 9293 3.10.7.4 leaves it, and
    // whether a new ACK came whose window that rule did not take.
    let mut wl: Option<(u32, u32)> = None;
    let mut window_now = 0u64;
    let mut kept = false;
    let mut sent: Option<u32> = None;
    let mut last = 0;
    for x in seen {
        let t = &x.tcp;
        match (x.way, x.sent) {
            (Direction::In, true) => {
                if t.has(flag::FIN) || t.has(flag::RST) {
                    return None;
                }
                let next = t.seq.wrapping_add(t.len());
                if sent.is_none_or(|e| lt(e, next)) {
                    sent = Some(next);
                }
                if t.has(flag::ACK) {
                    let shift = if t.has(flag::SYN) { 0 } else { shift };
                    let to = t.ack.wrapping_add(u32::from(t.window) << shift);
                    if edge.is_none_or(|e| lt(e, to)) {
                        edge = Some(to);
                    }
                    rcv_nxt = Some(t.ack);
                }
                // An answer to a keep-alive sends nothing (DST
                // 1427500004154: FreeRTOS-Plus-TCP answered every 11 s and
                // held 4557 octets back from a window of 33).
                if !t.is_empty() {
                    last = x.at;
                }
            }
            (Direction::Out, false) => {
                synchronized |= t.has(flag::SYN);
                // Past its window a segment is not acceptable, its ACK not
                // read (RFC 9293 3.10.7.4 first check), and text or a FIN on
                // the edge is past it (300017648265, smol>ours: a FIN after
                // text that never came). With a window of 0 "special
                // allowance should be made to accept valid ACKs".
                let past = edge.is_some_and(|e| {
                    lt(e, t.seq) || e == t.seq && !t.is_empty() && rcv_nxt.is_some_and(|n| lt(n, e))
                });
                // "If the ACK acks something not yet sent (SEG.ACK >
                // SND.NXT), then send an ACK, drop the segment" (3.10.7.4).
                let unsent = sent.is_some_and(|n| lt(n, t.ack));
                // A reset is dropped, or ends the connection before its ACK
                // is looked at (second step).
                // The same window again, as a keep-alive's, is no news.
                if t.has(flag::ACK) && !t.has(flag::RST) && synchronized && !past && !unsent {
                    let shift = if t.has(flag::SYN) { 0 } else { out_shift };
                    let offered = u64::from(t.window) << shift;
                    let newer = wl.is_none_or(|(wl1, wl2)| {
                        lt(wl1, t.seq) || (wl1 == t.seq && !lt(t.ack, wl2))
                    });
                    let moved = heard.is_some_and(|(a, _)| lt(a, t.ack));
                    if newer {
                        wl = Some((t.seq, t.ack));
                        window_now = offered;
                        kept = false;
                    } else if moved {
                        let (old, _) = heard?;
                        window_now = window_now.saturating_sub(u64::from(t.ack.wrapping_sub(old)));
                        kept = true;
                    }
                    if heard != Some((t.ack, t.window)) && (newer || moved) {
                        heard = Some((t.ack, t.window));
                        last = x.at;
                    }
                }
            }
            _ => {}
        }
    }
    let (ack, window) = heard?;
    if sent != Some(ack) || read >= all || end - last <= WAIT {
        return None;
    }
    let quiet = (end - last) / 1000;
    if window_now > 0 {
        Some((
            false,
            format!(
                "the peer has sent {read} of {all} octets, all acknowledged, the window is {window_now} and it sent nothing for {quiet} ms"
            ),
        ))
    } else {
        (kept && window > 0).then(|| {
            (
                true,
                format!(
                    "the peer has sent {read} of {all} octets, all acknowledged, and sent nothing but probes for {quiet} ms: the last ACK offered a window of {window}, but its SEG.SEQ was below SND.WL1, so by RFC 9293 3.10.7.4 SND.WND stayed 0 (Linux takes it, tcp_may_update_window)"
                ),
            )
        })
    }
}

/// What [`rfc_window_gap`] found, in words.
fn gap_said((times, below, held): (u32, i64, i64)) -> String {
    format!(
        "the right edge by the RFC's rule fell below Linux's {times} times, for {below} us in all, {held} us of it with the window full to the RFC's edge"
    )
}

/// How much a sender's right edge (SND.UNA + SND.WND) under
/// RFC 9293 3.10.7.4's update rule lies below the one Linux 6.12's
/// `tcp_may_update_window` gives (any ACK of new data sets the window; an
/// equal SEG.SEQ with a larger or zero window too), on the windows the
/// sender read. Answers the number of times the RFC's edge fell below
/// Linux's, the time it stayed below (µs), and the time of that in which
/// the sender had sent to the RFC's edge and was held by it (µs); `None`
/// when it never fell below. The sender's segments go `way`: `In` for the
/// peer's, `Out` for the stack under test's.
#[allow(clippy::too_many_lines, reason = "both edges, segment by segment")]
fn rfc_window_gap(seen: &[Seen], way: Direction) -> Option<(u32, i64, i64)> {
    let scale = |way: Direction| {
        seen.iter()
            .find(|x| x.way == way && x.sent && x.tcp.has(flag::SYN))
            .and_then(|x| x.tcp.options.wscale)
    };
    let (shift, out_shift) = match (scale(way), scale(other(way))) {
        (Some(w), Some(v)) => (u32::from(w.min(14)), u32::from(v.min(14))),
        _ => (0, 0),
    };
    let mut synchronized = false;
    let mut edge: Option<u32> = None;
    let mut sent: Option<u32> = None;
    // SND.UNA; the RFC's SND.WL1, SND.WL2 and right edge; Linux's SND.WL1,
    // SND.WND and right edge.
    let mut una: Option<u32> = None;
    let mut rfc: Option<(u32, u32, u32)> = None;
    let mut linux: Option<(u32, u64, u32)> = None;
    let (mut times, mut below, mut held) = (0u32, 0i64, 0i64);
    let mut was_below = false;
    let mut since = 0i64;
    for x in seen {
        let t = &x.tcp;
        // The time since the last segment, counted in the state it left.
        if was_below {
            below += x.at - since;
            if let (Some(s), Some((_, _, e))) = (sent, rfc)
                && !lt(s, e)
            {
                held += x.at - since;
            }
        }
        since = x.at;
        match (x.way == way, x.sent) {
            (true, true) => {
                let next = t.seq.wrapping_add(t.len());
                if sent.is_none_or(|e| lt(e, next)) {
                    sent = Some(next);
                }
                if t.has(flag::ACK) {
                    let shift = if t.has(flag::SYN) { 0 } else { shift };
                    let to = t.ack.wrapping_add(u32::from(t.window) << shift);
                    if edge.is_none_or(|e| lt(e, to)) {
                        edge = Some(to);
                    }
                }
            }
            (false, false) => {
                synchronized |= t.has(flag::SYN);
                let past = edge.is_some_and(|e| lt(e, t.seq));
                if t.has(flag::ACK) && synchronized && !past && !t.has(flag::RST) {
                    let shift = if t.has(flag::SYN) { 0 } else { out_shift };
                    let offered = (u64::from(t.window) << shift).min(u64::from(u32::MAX >> 1));
                    let right = t.ack.wrapping_add(offered as u32);
                    let new_ack = una.is_none_or(|u| lt(u, t.ack));
                    if rfc.is_none_or(|(wl1, wl2, _)| {
                        lt(wl1, t.seq) || (wl1 == t.seq && !lt(t.ack, wl2))
                    }) {
                        rfc = Some((t.seq, t.ack, right));
                    }
                    if linux.is_none_or(|(wl1, wnd, _)| {
                        new_ack
                            || lt(wl1, t.seq)
                            || (wl1 == t.seq && (offered > wnd || offered == 0))
                    }) {
                        linux = Some((t.seq, offered, right));
                    }
                    if new_ack {
                        una = Some(t.ack);
                    }
                }
            }
            _ => {}
        }
        let now_below = matches!((rfc, linux), (Some((_, _, r)), Some((_, _, l))) if lt(r, l));
        times += u32::from(now_below && !was_below);
        was_below = now_below;
    }
    (times > 0).then_some((times, below, held))
}

/// Whether the peer's application reads all that comes, to the end, at
/// some time in the run: a sink, a duplex or an echo; a source or trickle
/// after its last write (`app::Mode`; the guest's `source`, then `sink`:
/// DST 1427800012123, ours>linux, Linux 6.8.0 with MPTCP fallen back to
/// TCP, a source of 62095 octets, acknowledged 39116 octets and the FIN;
/// its application read 5784 and then the end); a hold after its wait (the
/// guest's `hold`: a sleep of `hold_ms`, then `sink`; DST 1448800009288,
/// ours>linux, `mptcp=1`: a hold of 1289 ms acknowledged 322596 octets and
/// the FIN, and its application read 2920 and then the end).
const fn reads_to_the_end(mode: Mode) -> bool {
    matches!(
        mode,
        Mode::Sink
            | Mode::Duplex(_)
            | Mode::Echo
            | Mode::Source(_)
            | Mode::Trickle(..)
            | Mode::Hold(_)
    )
}

/// Whether the peer's application closes its sending side when it has no
/// more to send, whatever came, and reads to the end (`app::Mode::Shut`,
/// `Idle` after its wait, `Source`, `Trickle` and `Duplex` after their last
/// write; the guest's `shutdown(Shutdown::Write)`, then `sink`): its FIN says nothing of what
/// it has still to read (RFC 9293 3.6: "The user who CLOSEs may continue to
/// RECEIVE until the TCP receiver is told that the remote peer has CLOSED
/// also").
const fn shuts_then_reads(mode: Mode) -> bool {
    matches!(
        mode,
        Mode::Shut | Mode::Idle(_) | Mode::Source(_) | Mode::Trickle(..) | Mode::Duplex(_)
    )
}

/// The peer's TCP acknowledged more of the stack under test's `tx` octets
/// than its application read (`rx`) before it was told of the end, and only
/// then sent its own FIN: it took responsibility for octets it never
/// delivered (RFC 9293 3.10.7.4 seventh step; eighth: "FIN implies PUSH for
/// any segment text not yet delivered to the user"). DST seed 1422800001891
/// (ours>linux, Linux 6.8.0 with an MPTCP socket fallen back to TCP): after
/// a retransmission that repacketized 458 lost octets with part of a selectively acknowledged
/// segment, its application read nothing past that retransmission's end,
/// though its TCP acknowledged every octet and the FIN.
///
/// Octets the urgent marks on what was sent (`marks`) account for are
/// `urgent-octets-lost`'s: with `SO_OOBINLINE` off, Linux's `tcp_recvmsg`
/// skips the octet at `urg_seq` (`if (!sock_flag(sk, SOCK_URGINLINE))`,
/// then `urg_hole++`), one for each urgent mark at most, as many as the
/// timing lets it hold (DST round 514, 300002952316, smol>linux: 65 marks,
/// 3 to 19 octets not read).
///
/// With `shuts` ([`shuts_then_reads`]) the peer's own FIN may come first
/// (DST 1449800005727, ours>linux, Linux 6.8.0 with `mptcp=1`, `Idle(456)`:
/// its FIN, then the lost octet of a window probe sent again in a segment
/// of 720 over what it had selectively acknowledged; it acknowledged 44514
/// octets and the FIN, and its application read 2880, to that segment's
/// end, and then the end; 1449800013079, `Source(10)`: 1394 octets and the
/// FIN acknowledged, 730 read, to the end of such a segment).
///
/// A reset may take octets not yet read with it, so a run with one is left
/// out, unless it came after the peer had acknowledged every octet and the
/// FIN (1449800013079: at 222 ms, 6 ms after, answering an ACK of
/// TIME-WAIT's) and the application was told of an end and no error.
fn acknowledged_not_read(
    tx: u64,
    rx: u64,
    marks: u64,
    shuts: bool,
    seen: &[Seen],
) -> Option<String> {
    let isn = seen
        .iter()
        .find(|x| x.way == Direction::Out && x.sent && x.tcp.has(flag::SYN))?
        .tcp
        .seq;
    // The SYN, the octets and the FIN, modulo 2^32 (RFC 9293 3.4).
    let whole = isn.wrapping_add(tx as u32).wrapping_add(2);
    let whole_acked =
        |x: &Seen| x.way == Direction::In && x.sent && x.tcp.has(flag::ACK) && x.tcp.ack == whole;
    if seen
        .iter()
        .take_while(|x| !whole_acked(x))
        .any(|x| x.tcp.has(flag::RST))
    {
        return None;
    }
    let end_told = seen
        .iter()
        .find(|x| x.way == Direction::Out && !x.sent && x.tcp.has(flag::FIN))?
        .at;
    let own_fin = seen
        .iter()
        .find(|x| x.way == Direction::In && x.sent && x.tcp.has(flag::FIN))?;
    if own_fin.at < end_told && !shuts {
        return None;
    }
    let mut ack: Option<u32> = None;
    for x in seen {
        if x.way == Direction::In && x.sent && x.tcp.has(flag::ACK) && !x.tcp.has(flag::SYN) {
            let a = x.tcp.ack;
            if ack.is_none_or(|k| lt(k, a)) {
                ack = Some(a);
            }
        }
    }
    let acked = u64::from(ack?.wrapping_sub(isn.wrapping_add(1))).min(tx);
    (rx.saturating_add(marks) < acked).then(|| {
        format!(
            "the peer acknowledged {acked} of the {tx} octets sent, its application read {rx}; it sent its FIN at {} us, and the stack under test's came at {end_told} us",
            own_fin.at
        )
    })
}

/// Whether the peer's TCP acknowledged every octet and the FIN of the
/// stack under test, and the stack under test read all the peer's and its
/// FIN. What the peer's application then missed is the peer's (RFC 9293
/// 3.10.7.4: "Once the TCP endpoint takes responsibility for the data, it
/// advances RCV.NXT over the data accepted").
pub(super) fn took_everything(s: &Scenario, out: &Outcome, i: usize) -> bool {
    let side = &out.subject[i];
    let read_all = side.fin && out.peer[i].as_ref().is_some_and(|r| r.tx == side.rx);
    read_all && whole_acknowledged(side.tx, &read(s, out, i).0)
}

/// Whether the peer acknowledged `tx` octets and a FIN after one of the
/// SYNs sent to it.
fn whole_acknowledged(tx: u64, seen: &[Seen]) -> bool {
    seen.iter().enumerate().any(|(at, syn)| {
        // The SYN, the octets and the FIN, modulo 2^32 (RFC 9293 3.4).
        let whole = syn.tcp.seq.wrapping_add(tx as u32).wrapping_add(2);
        syn.way == Direction::Out
            && syn.sent
            && syn.tcp.has(flag::SYN)
            && seen[at..].iter().any(|x| {
                x.way == Direction::In
                    && x.sent
                    && x.tcp.has(flag::ACK)
                    && !x.tcp.has(flag::RST)
                    && x.tcp.ack == whole
            })
    })
}

/// The peer's application read every octet sent and the end, every octet
/// it wrote was read with its FIN, and yet its `shutdown` was refused as
/// not connected (`os:107`, ENOTCONN): its TCP sent the FIN all the same.
/// RFC 9293 3.10.4: a CLOSE in ESTABLISHED or CLOSE-WAIT is no error. Linux
/// 6.8 `inet_shutdown` gives `-ENOTCONN` for a socket in `TCP_CLOSE` and
/// then calls `sk->sk_prot->shutdown`, which for an MPTCP socket fallen
/// back to TCP sent the FIN (DST 1432800004341, ours>linux, `mptcp=1`).
fn shutdown_refused(err: &str, done: bool, seen: &[Seen]) -> Option<String> {
    let fin = seen
        .iter()
        .find(|x| x.way == Direction::In && x.sent && x.tcp.has(flag::FIN))?;
    (err == "os:107" && done).then(|| {
        format!(
            "every octet went both ways, its FIN went at {} us, and its shutdown gave ENOTCONN",
            fin.at
        )
    })
}

/// The peer's TCP, in SYN-RECEIVED, answered the first segment of the stack
/// under test's to reach it, a FIN whose ACK acknowledges its SYN, with a
/// reset. RFC 9293 3.10.7.4, fifth: "If SND.UNA < SEG.ACK =< SND.NXT, then
/// enter ESTABLISHED state and continue processing"; eighth, the FIN.
/// FreeRTOS-Plus-TCP 4.4.2 `prvHandleSynReceived` takes a bare ACK only
/// ("Either expect a ACK or a SYN+ACK"), and resets on any other flags
/// (DST 1432500001180 and 1431500001275, ours>freertos: the ACK of the
/// handshake lost, the stack's FIN came next).
///
/// The FIN may lie past octets that were lost, in the window of the SYN,ACK:
/// it is acceptable (first check), its ACK is the same, and "Segments with
/// higher beginning sequence numbers SHOULD be held for later processing"
/// (DST 1450500000839, ours>freertos: the 1063 octets with the handshake's
/// ACK lost, then the FIN, reset 1 ms later).
fn syn_received_fin_reset(seen: &[Seen]) -> Option<String> {
    let k = seen.iter().position(|x| {
        x.way == Direction::In && x.sent && x.tcp.has(flag::SYN) && x.tcp.has(flag::ACK)
    })?;
    let syn_ack = &seen[k].tcp;
    let rest = &seen[k + 1..];
    // The SYN it answered may come again (300210001728: the link sent two).
    let again = |t: &Tcp| t.has(flag::SYN) && t.seq.wrapping_add(1) == syn_ack.ack;
    let n = rest
        .iter()
        .position(|x| x.way == Direction::Out && !x.sent && !again(&x.tcp))?;
    let t = &rest[n].tcp;
    let fin = t.has(flag::FIN) && t.has(flag::ACK) && !t.has(flag::SYN) && !t.has(flag::RST);
    // A SYN,ACK's window is never scaled (RFC 7323 2.2).
    let in_window = t.seq.wrapping_sub(syn_ack.ack) < u32::from(syn_ack.window).max(1);
    if !fin || t.ack != syn_ack.seq.wrapping_add(1) || !in_window {
        return None;
    }
    let answer = rest[n + 1..]
        .iter()
        .find(|x| x.way == Direction::In && x.sent)?;
    answer.tcp.has(flag::RST).then(|| {
        format!(
            "in SYN-RECEIVED, it answered the FIN at {} us, which acknowledged its SYN, with a reset at {} us",
            rest[n].at, answer.at
        )
    })
}

/// The peer, in SYN-RECEIVED, heard nothing, sent its SYN,ACK no more for
/// longer than any retransmission timeout, and then knew the connection no
/// more, before "at least 3 minutes" of sending it again (RFC 9293 3.8.3,
/// MUST-23). 300210112146 (ours>freertos): the handshake's ACK lost, two
/// SYN,ACKs, one for each SYN, and 224 s later a reset for our FIN. So too
/// when its next SYN,ACK was due (RFC 6298 2.1 and 5.7: a first timeout of
/// one second, or three; 5.5: each twice the last) and our segment that
/// acknowledges its SYN is reset (300230064721: one SYN,ACK, no other for
/// 45 s). `unmeddled`: it set no timeout of its own and nothing forged or
/// ICMP came to it.
fn syn_ack_given_up(unmeddled: bool, seen: &[Seen]) -> Option<String> {
    let syn_ack = |x: &&Seen| {
        x.way == Direction::In && x.sent && x.tcp.has(flag::SYN) && x.tcp.has(flag::ACK)
    };
    let first = seen.iter().find(syn_ack)?;
    let heard = seen
        .iter()
        .position(|x| x.way == Direction::Out && !x.sent && !x.tcp.has(flag::SYN))?;
    let last = seen[..heard].iter().rfind(syn_ack)?;
    let answer = seen[heard..]
        .iter()
        .find(|x| x.way == Direction::In && x.sent)?;
    let early = last.at - first.at + SILENCE_US < SYN_R2_US;
    let before = seen.iter().filter(syn_ack).rfind(|x| x.at < last.at);
    let due = before.map_or(0, |x| 2 * (last.at - x.at)).max(3_000_000);
    let silent = seen[heard].at - last.at;
    let forgot = unmeddled
        && silent > due
        && seen[heard].at - first.at < SYN_R2_US
        && seen[heard].tcp.ack == first.tcp.seq.wrapping_add(1);
    ((early && silent > SILENCE_US || forgot) && answer.tcp.has(flag::RST)).then(|| {
        format!(
            "the peer's SYN,ACK was never acknowledged; it sent it from {} to {} us and no more, and answered our segment at {} us with a reset",
            first.at, last.at, seen[heard].at
        )
    })
}

/// The user timeout of the stack under test, `timeout` us, ended the
/// connection at `closed`, and its last segment below the peer's RCV.NXT, a
/// keep-alive or a resending, had reached the peer at least 500 ms before
/// and got no answer. The peer had sent nothing in the 500 ms before that
/// segment either, so no limit on its ACKs (Linux's is one in 500 ms) held
/// the answer back. 300230378697 (ours>freertos).
fn timed_out_unanswered(seen: &[Seen], timeout: i64, closed: i64) -> Option<String> {
    let mut nxt: Option<u32> = None;
    let mut heard: Option<i64> = None;
    let mut asked: Option<(i64, u32, i64)> = None;
    for x in seen.iter().take_while(|x| x.at <= closed) {
        let t = &x.tcp;
        if x.way == Direction::In && x.sent {
            if t.has(flag::RST) {
                return None;
            }
            if t.has(flag::ACK) && nxt.is_none_or(|n| lt(n, t.ack)) {
                nxt = Some(t.ack);
            }
            heard = Some(x.at);
            asked = None;
        } else if x.way == Direction::Out
            && !x.sent
            && !t.has(flag::SYN)
            && !t.has(flag::RST)
            && nxt.is_some_and(|n| lt(t.seq, n))
            && let Some(heard) = heard
            && x.at - heard >= 500_000
        {
            asked = Some((x.at, t.seq, heard));
        }
    }
    let (at, seq, heard) = asked?;
    (closed - at >= 500_000 && closed - heard >= timeout).then(|| {
        format!(
            "the peer, silent since {heard} us, did not answer SEQ {seq} below its RCV.NXT, which reached it at {at} us; the user timeout of {timeout} us ended the connection at {closed} us"
        )
    })
}

/// Three segments or more of ours, below the peer's RCV.NXT or text at it,
/// reached it, and it sent nothing within 0.5 s of most of them: a keep-alive
/// of its own may follow one by chance (300230110900). Each is owed an ACK,
/// a probe of a closed window too, and text it takes within 0.5 s (MUST-40).
/// A peer may limit its ACKs of segments it drops (RFC 5961 7; Linux one in
/// 500 ms), so none counts as unanswered in the 500 ms after the peer sent
/// anything or after another that counts.
/// gVisor left 128 octets at RCV.NXT, the window it offered, without one
/// (300202061320). 300210330184 (ours>freertos): `FreeRTOS` opened its
/// window only on segments on its FIN's own number, which are below RCV.NXT
/// once the FIN came, so their window is not read; and it answered no probe.
fn probes_unanswered(seen: &[Seen]) -> Option<String> {
    let mut nxt: Option<u32> = None;
    let mut heard: Option<i64> = None;
    let mut answers = 0;
    let mut asked: Vec<i64> = Vec::new();
    for (k, x) in seen.iter().enumerate() {
        let t = &x.tcp;
        if x.way == Direction::In && x.sent {
            if t.has(flag::RST) {
                break;
            }
            if t.has(flag::ACK) && nxt.is_none_or(|n| lt(n, t.ack)) {
                nxt = Some(t.ack);
            }
            heard = Some(x.at);
        } else if x.way == Direction::Out
            && !x.sent
            && !t.has(flag::SYN)
            && !t.has(flag::RST)
            && nxt.is_some_and(|n| {
                lt(t.seq, n) && !lt(n, t.seq.wrapping_add(t.len()))
                    || t.seq == n && !t.payload.is_empty()
            })
        {
            let answered = seen[k + 1..]
                .iter()
                .take_while(|a| a.at - x.at <= 500_000)
                .any(|a| a.way == Direction::In && a.sent);
            if answered {
                answers += 1;
            } else if heard
                .max(asked.last().copied())
                .is_none_or(|at| x.at - at >= 500_000)
            {
                asked.push(x.at);
            }
        }
    }
    let (first, last) = (asked.first()?, asked.last()?);
    (asked.len() >= 3 && asked.len() > 2 * answers && last - first > 1_000_000).then(|| {
        format!(
            "{} segments below its RCV.NXT or with text at it, the first at {first} us and the last at {last} us, got no answer of the peer's within 0.5 s; {answers} did",
            asked.len()
        )
    })
}

/// The peer's application was told of the end, and closed, before the peer
/// had taken all the text and the FIN after it: it read `read` of `sent`
/// octets, and no ACK of the peer's covers our FIN. 300210220816
/// (ours>freertos): of a FIN with 749 octets, `FreeRTOS` took 62, told its
/// application of the end, and reset the connection when the rest came.
fn end_told_early(read: u64, sent: u64, seen: &[Seen]) -> Option<String> {
    let end = fin_end(Direction::Out, seen)?;
    let acknowledged = seen
        .iter()
        .any(|x| x.way == Direction::In && x.sent && x.tcp.has(flag::ACK) && !lt(x.tcp.ack, end));
    let came = seen
        .iter()
        .any(|x| x.way == Direction::Out && !x.sent && x.tcp.has(flag::FIN));
    (read < sent && came && !acknowledged).then(|| {
        format!(
            "the peer's application read {read} of {sent} octets and the end, and the peer never acknowledged our FIN"
        )
    })
}

/// The peer, whose application was `told` of a reset though none reached it,
/// had a FIN out that was never acknowledged, and answers a segment of ours
/// with a reset less than R2 after that FIN: it gave the connection up early.
fn fin_reset_early(told: bool, seen: &[Seen]) -> Option<String> {
    let ours = |x: &&Seen| x.way == Direction::Out && !x.sent;
    let fin = seen
        .iter()
        .find(|x| x.sent && x.way == Direction::In && x.tcp.has(flag::FIN))?;
    let end = fin.tcp.seq.wrapping_add(fin.tcp.len());
    let k = seen
        .iter()
        .position(|x| x.way == Direction::In && x.sent && x.tcp.has(flag::RST))?;
    let before = &seen[..k];
    let reset = before.iter().filter(ours).any(|x| x.tcp.has(flag::RST));
    let acknowledged = before
        .iter()
        .filter(ours)
        .any(|x| x.tcp.has(flag::ACK) && !lt(x.tcp.ack, end));
    let answers = before
        .last()
        .is_some_and(|x| x.way == Direction::Out && !x.sent);
    let after = seen[k].at - fin.at;
    let early = !reset && !acknowledged && answers && (0..R2_US).contains(&after);
    (told && early && acknowledged_rightly(before)).then(|| {
        format!(
            "the peer's FIN at {} was never acknowledged, and {} ms after it the peer answers a segment with a reset: the connection was given up before R2",
            end.wrapping_sub(1),
            after / 1000
        )
    })
}

const ADDRESS_UNANSWERED: &str = "RFC 4861 7.2.4 (\"A node sends a Neighbor Advertisement in response to a valid Neighbor Solicitation targeting one of the node's assigned addresses\"); RFC 826";

/// The stack under test asked the link for the peer's address at least
/// three times over two seconds and more, and the peer, which was up (it
/// sent other frames, or is a guest, whose program answered the harness),
/// never answered for it: a node "sends a Neighbor
/// Advertisement in response to a valid Neighbor Solicitation targeting one
/// of the node's assigned addresses" (RFC 4861 7.2.4), and ARP's reply is
/// RFC 826's. 1901177 (ours>netbsd): `NetBSD`, after a Fragmentation Needed
/// from a host on its link, sends that host nothing ("vioif0: can't handle
/// af18"). In 1901276 that guest sent no frame in the whole run. Asks are
/// counted from its last answer: in 300230000447 (ours>freertos) `FreeRTOS`
/// answered at first, and from 1.084 s on sent no frame at all, for a SYN or
/// for an ask.
fn address_unanswered(s: &Scenario, out: &Outcome, i: usize) -> Option<String> {
    let peer = crate::scenarios::peer_ip(s.conns[i].v6);
    let target = |body: &[u8]| {
        body.get(4..20)
            .and_then(|a| <[u8; 16]>::try_from(a).ok())
            .is_some_and(|a| std::net::IpAddr::from(a) == peer)
    };
    let (mut asks, mut answered, mut other) = (Vec::new(), false, false);
    let mut answer = |asks: &mut Vec<i64>| {
        asks.clear();
        answered = true;
    };
    // What reached the peer, and what it sent.
    for e in out
        .events
        .iter()
        .filter(|e| e.sent == (e.direction == Direction::In))
    {
        let from_peer = e.sent;
        match wire::parse(&e.frame).map(|f| f.packet) {
            Some(Packet::Arp {
                op: 1, target: t, ..
            }) if !from_peer && t == peer => {
                asks.push(e.time_us);
            }
            Some(Packet::Arp { op: 2, sender, .. }) if from_peer && sender == peer => {
                answer(&mut asks);
            }
            Some(Packet::Ip(ip)) => match ip.transport {
                Transport::Icmp {
                    kind: 135, body, ..
                } if !from_peer && target(&body) => {
                    asks.push(e.time_us);
                }
                Transport::Icmp {
                    kind: 136, body, ..
                } if from_peer && target(&body) => {
                    answer(&mut asks);
                }
                _ if from_peer && !asks.is_empty() => other = true,
                _ => {}
            },
            _ => {}
        }
    }
    let span = asks.last()? - asks.first()?;
    let up = other || answered || out.real_time;
    (asks.len() >= 3 && span >= 2_000_000 && up).then(
        || {
            format!(
                "the stack under test asked {} times for {peer} from {} to {} us; the peer {} and answered none of them",
                asks.len(),
                asks[0],
                asks[asks.len() - 1],
                if other {
                    "sent other frames"
                } else if answered {
                    "had answered before"
                } else {
                    "sent nothing in the run"
                }
            )
        },
    )
}

/// [`address_unanswered`] for connection `i`, asked of every connection that
/// never opened, also one some other event of the run excuses.
pub(super) fn no_address(s: &Scenario, out: &Outcome, i: usize) -> Option<Finding> {
    address_unanswered(s, out, i).map(|detail| Finding {
        rule: "address-unanswered",
        rfc: ADDRESS_UNANSWERED,
        level: Level::Must,
        who: Who::Peer,
        item: format!("conn {i}"),
        detail,
        first_window: None,
    })
}

/// The faults of the peer behind connection `i`, which ended as `class`.
#[allow(clippy::too_many_lines, reason = "a fault after another")]
pub(super) fn faults(s: &Scenario, out: &Outcome, i: usize, class: Class) -> Vec<Finding> {
    let (seen, asked) = read(s, out, i);
    let peer = &s.conns[i].peer;
    let reads = matches!(peer.mode, Mode::Sink | Mode::Duplex(_) | Mode::Echo);
    let quiet = !peer.close_rst
        && !matches!(peer.mode, Mode::Rst)
        && peer.tcp.timeout_ms.is_none()
        && peer.tcp.keep_alive_ms.is_none()
        && !out
            .injected
            .iter()
            .any(|e| matches!(e.net, Net::Icmp(k, ..) | Net::Forge(k, ..) if k == i));
    // What was forged towards us alone did not reach it (300230252081).
    // An ICMP error's direction names whose packet it is about.
    let unmeddled = !peer.close_rst
        && !matches!(peer.mode, Mode::Rst)
        && peer.tcp.timeout_ms.is_none()
        && peer.tcp.keep_alive_ms.is_none()
        && !out.injected.iter().any(|e| {
            matches!(e.net, Net::Icmp(k, Direction::In, ..) | Net::Forge(k, Direction::Out, ..) if k == i)
        });
    let told = out.peer[i].as_ref().is_some_and(|r| r.err == "reset");
    // What its application has for us; an echo's is what its stack took.
    let all = match peer.mode {
        Mode::Source(all) | Mode::Duplex(all) | Mode::Trickle(all, _) => Some(all),
        // With no report (its application never ended), what its stack
        // acknowledged: the echo reads all it can at once (`app::Mode::Echo`)
        // and writes it back (DST 1439500000047: FreeRTOS-Plus-TCP took
        // 30009 octets and sent back 162 into a window of 252).
        Mode::Echo => out.peer[i].as_ref().map(|r| r.tx).or_else(|| {
            let taken = taken(&seen).min(out.subject[i].tx);
            let echo = super::echo::without_urgent(s, out, i);
            Some(echo.map_or(taken, |echo| echo.owed(taken)))
        }),
        _ => None,
    };
    let held = (class == Class::Stuck)
        .then(|| held_back(all.unwrap_or(0), out.subject[i].rx, &seen, out.elapsed))
        .flatten();
    let found = [
        (
            "open-given-up",
            "RFC 9293 3.8.3 MUST-23 (R2 for a SYN: at least 3 minutes)",
            // Behind a listener with a backlog the connection is never one
            // at all, which reads as stuck.
            matches!(class, Class::Never | Class::Stuck)
                .then(|| open_given_up(s, out, i, &seen, &asked))
                .flatten(),
        ),
        (
            "ack-below-its-sequence",
            "RFC 9293 3.10.7.4 first check, 3.4 (an ACK's SEQ is SND.NXT)",
            matches!(class, Class::Stuck | Class::Broken)
                .then(|| acks_below_its_sequence(&seen))
                .flatten(),
        ),
        (
            "window-below-its-sequence",
            "RFC 9293 3.10.7.4 first check (a segment not acceptable is dropped), 3.4 (an ACK's SEQ is SND.NXT)",
            matches!(class, Class::Stuck | Class::Broken)
                .then(|| {
                    let last = out.subject[i].states.last();
                    let closed = last.filter(|(_, state)| *state == TcpState::Closed);
                    window_below_its_sequence(&seen, closed.map_or(i64::MAX, |(at, _)| *at))
                })
                .flatten(),
        ),
        (
            "timed-out-unanswered",
            "RFC 9293 3.10.7.4 first check (a segment not acceptable is answered with an ACK), 3.8.4",
            (class == Class::Broken)
                .then(|| {
                    let timeout = i64::try_from(s.conns[i].tcp.timeout_ms?).ok()? * 1000;
                    let last = out.subject[i].states.last();
                    let (closed, _) = last.filter(|(_, state)| *state == TcpState::Closed)?;
                    timed_out_unanswered(&seen, timeout, *closed)
                })
                .flatten(),
        ),
        (
            "segments-unanswered",
            "RFC 9293 3.8.6.3 (MUST-40: an ACK within 0.5 s), 3.10.7.4 first check (a segment not acceptable is answered with an ACK), 3.8.4",
            (class == Class::Broken)
                .then(|| segments_unanswered(&seen))
                .flatten(),
        ),
        (
            "end-not-told",
            "RFC 9293 3.10.7.4 eighth step (a FIN: signal the user \"connection closing\"), 3.9.1",
            (class == Class::Stuck
                && out.subject[i].done_at.is_some()
                && !out.peer_ended[i]
                && both_finished(&seen))
            .then(|| {
                "both FINs were acknowledged, and the peer's application is told of no end".into()
            }),
        ),
        (
            "window-shut-for-good",
            "RFC 9293 3.8.6.2.2 (the window opens once min(Fr * RCV.BUFF, Eff.snd.MSS) is free)",
            (class == Class::Stuck)
                .then(|| {
                    let cut = out.edge.get(i).map_or(&[][..], |l| &l.shrunk_at);
                    let wait = match peer.mode {
                        Mode::Hold(ms) | Mode::Idle(ms) => {
                            Some(i64::try_from(ms).unwrap_or(i64::MAX).saturating_mul(1000))
                        }
                        Mode::Shut => Some(0),
                        Mode::Source(_) | Mode::Trickle(..) => reads_after_its_fin(&seen),
                        _ => reads.then_some(0),
                    };
                    window_shut_for_good(wait, &seen, cut, out.elapsed)
                })
                .flatten(),
        ),
        (
            "fin-before-text",
            "RFC 9293 3.10.4 (CLOSE: the FIN waits until all preceding SENDs have been segmentized)",
            matches!(class, Class::Stuck | Class::Broken)
                .then(|| fin_before_text(out.peer[i].as_ref()?.tx, &seen))
                .flatten(),
        ),
        (
            "reset-for-nothing",
            "RFC 9293 3.10.7.4 (acceptable text in ESTABLISHED is taken), 3.5.2 (what calls for a reset)",
            (class == Class::Broken)
                .then(|| reset_for_nothing(quiet, told, &seen))
                .flatten(),
        ),
        (
            "keep-alive-answered-below",
            "RFC 9293 3.10.7.4 first check (an unacceptable segment gets <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>), 3.8.4",
            matches!(class, Class::Stuck | Class::Broken)
                .then(|| {
                    let last = out.subject[i].states.last();
                    let closed = last.filter(|(_, state)| {
                        *state == TcpState::Closed && s.conns[i].tcp.timeout_ms.is_some()
                    });
                    keep_alive_answered_below(&seen, closed.map(|(at, _)| *at))
                })
                .flatten(),
        ),
        (
            "acknowledged-not-read",
            "RFC 9293 3.10.7.4 seventh step (data acknowledged is the TCP's to deliver), eighth step (FIN implies PUSH)",
            (class == Class::Broken
                && (reads_to_the_end(peer.mode) || shuts_then_reads(peer.mode)))
            .then(|| {
                let r = out.peer[i].as_ref().filter(|r| r.err == "none")?;
                let marks = out.edge.get(i).map_or(0, |e| e.urgent_marks[0]);
                acknowledged_not_read(
                    out.subject[i].tx,
                    r.rx,
                    u64::from(marks),
                    shuts_then_reads(peer.mode),
                    &seen,
                )
            })
            .flatten(),
        ),
        (
            "syn-received-fin-reset",
            "RFC 9293 3.10.7.4 fifth step (SYN-RECEIVED: an acceptable ACK enters ESTABLISHED and processing goes on), eighth step (FIN)",
            (class == Class::Broken)
                .then(|| syn_received_fin_reset(&seen))
                .flatten(),
        ),
        (
            "syn-ack-given-up",
            "RFC 9293 3.8.3 MUST-23 (R2 for a SYN: at least 3 minutes), RFC 6298 5 (the SYN,ACK is sent again)",
            (class == Class::Broken)
                .then(|| syn_ack_given_up(unmeddled, &seen))
                .flatten(),
        ),
        (
            "probes-unanswered",
            "RFC 9293 3.10.7.4 first check (a segment not acceptable is answered with an ACK), 3.8.6.3 (MUST-40: an ACK within 0.5 s), 3.8.6.1 (\"When the receiving TCP peer has a zero window and a segment arrives, it must still send an acknowledgment showing its next expected sequence number and current window\")",
            matches!(class, Class::Stuck | Class::Broken)
                .then(|| probes_unanswered(&seen))
                .flatten(),
        ),
        (
            "end-told-early",
            "RFC 9293 3.10.7.4 eighth step (the FIN is processed after the text before it)",
            (class == Class::Broken && quiet && reads_to_the_end(peer.mode))
                .then(|| {
                    let r = out.peer[i].as_ref().filter(|r| r.err == "none")?;
                    end_told_early(r.rx, out.subject[i].tx, &seen)
                })
                .flatten(),
        ),
        (
            "fin-given-up",
            "RFC 9293 3.8.1 (retransmission), 3.10.5 (an ABORT sends a RST), RFC 6298 2.5 (RTO at most 60 s)",
            (class == Class::Broken)
                .then(|| fin_given_up(&seen))
                .flatten(),
        ),
        (
            "reset-out-of-nothing",
            "RFC 9293 3.9.1 (the user is told of a reset when one came)",
            (class == Class::Broken)
                .then(|| reset_out_of_nothing(out, i, &seen))
                .flatten(),
        ),
        (
            "held-back",
            "RFC 9293 3.8.6.2.1 (MUST-38; rule 4, the override timeout)",
            held.clone().filter(|h| !h.0).map(|h| h.1),
        ),
        (
            "held-back-rfc-window",
            "RFC 9293 3.10.7.4 (SND.WND is set only when SND.WL1 < SEG.SEQ, or SND.WL1 = SEG.SEQ and SND.WL2 =< SEG.ACK); Linux tcp_may_update_window takes it from any ACK of new data",
            held.filter(|h| h.0).map(|h| h.1),
        ),
        (
            "smaller-rfc-window",
            "RFC 9293 3.10.7.4 (SND.WND is set only when SND.WL1 < SEG.SEQ, or SND.WL1 = SEG.SEQ and SND.WL2 =< SEG.ACK); Linux tcp_may_update_window takes it from any ACK of new data (measured)",
            rfc_window_gap(&seen, Direction::In)
                .filter(|g| g.2 > 0)
                .map(gap_said),
        ),
        (
            "smaller-rfc-window-subject",
            "RFC 9293 3.10.7.4 (SND.WND is set only when SND.WL1 < SEG.SEQ, or SND.WL1 = SEG.SEQ and SND.WL2 =< SEG.ACK); Linux tcp_may_update_window takes it from any ACK of new data (measured)",
            rfc_window_gap(&seen, Direction::Out)
                .filter(|g| g.2 > 0)
                .map(gap_said),
        ),
        (
            "shutdown-refused",
            "RFC 9293 3.10.4 (CLOSE in ESTABLISHED or CLOSE-WAIT sends a FIN; it is no error)",
            (class == Class::Broken)
                .then(|| {
                    let r = out.peer[i].as_ref()?;
                    let side = &out.subject[i];
                    let done = side.fin && r.rx == side.tx && r.tx == side.rx && r.bad.is_none();
                    shutdown_refused(&r.err, done, &seen)
                })
                .flatten(),
        ),
        (
            "fin-reset-early",
            "RFC 9293 3.8.3 (R2: at least 100 seconds)",
            (class == Class::Broken)
                .then(|| fin_reset_early(told && unmeddled, &seen))
                .flatten(),
        ),
        (
            "never-sent-again",
            "RFC 9293 3.8.1 (retransmission), RFC 6298 2 and 5",
            (class == Class::Stuck)
                .then(|| never_sent_again(&seen, out.elapsed, 10_000_000 + 40 * s.chaos.delay_us))
                .flatten(),
        ),
        (
            "fin-wait-2-given-up",
            "RFC 9293 3.6 (the side that closed goes on receiving), 3.10.7.4 eighth step (a FIN in FIN-WAIT-2 is acknowledged)",
            (class == Class::Broken)
                .then(|| fin_wait_2_given_up(&seen))
                .flatten(),
        ),
        (
            "text-never-acknowledged",
            "RFC 9293 3.8.6.3 (MUST-40: an ACK's delay is less than 0.5 s), 3.10.7.4",
            (matches!(class, Class::Stuck | Class::Broken) && reads)
                .then(|| {
                    let r = out.peer[i].as_ref()?;
                    text_never_acknowledged(r.rx, &seen)
                })
                .flatten(),
        ),
        (
            "resent-unanswered",
            "RFC 9293 3.10.7.4 (a segment that is not acceptable gets an ACK; one that is, is acknowledged), 3.8.6.3",
            matches!(class, Class::Stuck | Class::Broken)
                .then(|| {
                    resent_unanswered(&seen).or_else(|| {
                        let (closed, _) = *out.subject[i]
                            .states
                            .last()
                            .filter(|(_, state)| *state == TcpState::Closed)?;
                        last_copy_unanswered(closed, &seen)
                    })
                })
                .flatten(),
        ),
        (
            "never-closed",
            "RFC 9293 3.6 (Case 2: the user of the side that gets the FIN closes, and its TCP sends a FIN)",
            (class == Class::Stuck && !out.peer_ended[i] && reads_to_the_end(peer.mode))
                .then(|| {
                    let wait = match peer.mode {
                        Mode::Hold(ms) => {
                            i64::try_from(ms).unwrap_or(i64::MAX).saturating_mul(1000)
                        }
                        _ => 0,
                    };
                    never_closed(wait, &asked, &seen, out.elapsed)
                })
                .flatten(),
        ),
        (
            "window-never-probed",
            "RFC 9293 3.8.6.1 (MUST-36: zero-window probing)",
            (class == Class::Stuck && all.is_some_and(|all| out.subject[i].rx < all))
                .then(|| window_never_probed(&asked, &seen, out.elapsed))
                .flatten(),
        ),
    ];
    found
        .into_iter()
        .filter_map(|(rule, rfc, detail)| {
            Some(Finding {
                rule,
                rfc,
                // A measure is no failure, and explains none of the
                // subject's ([`super::peer_must`] takes only MUSTs).
                level: if rule.starts_with("smaller-rfc-window") {
                    Level::Should
                } else {
                    Level::Must
                },
                who: Who::Peer,
                item: format!("conn {i}"),
                detail: detail?,
                first_window: None,
            })
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::{
        Seen, acknowledged_not_read, acks_below_its_sequence, both_finished, end_told_early,
        fin_before_text, fin_given_up, fin_resent_at_once, fin_reset_early, fin_wait_2_given_up,
        held_back, irs_from_another_syn, keep_alive_answered_below, last_copy_unanswered,
        misplaced_fin, never_closed, never_sent_again, probes_unanswered, reads_after_its_fin,
        resent_unanswered, reset_for_nothing, shutdown_refused, syn_ack_given_up,
        syn_received_fin_reset, taken, text_never_acknowledged, window_below_its_sequence,
        window_never_probed, window_shut_for_good, wrong_ack_of_its_syn, wrong_syn_ack,
    };
    use crate::link::Direction::{self, In, Out};
    use crate::wire::{Tcp, TcpOptions, flag};

    fn seen(at_ms: i64, way: Direction, sent: bool, what: (u32, u32, u8, usize)) -> Seen {
        let (seq, ack, flags, len) = what;
        Seen {
            at: at_ms * 1000,
            way,
            sent,
            tcp: Tcp {
                sport: 1,
                dport: 2,
                seq,
                ack,
                flags,
                window: 100,
                options: TcpOptions::default(),
                options_len: 0,
                payload: vec![0; len],
                checksum_ok: true,
            },
        }
    }

    #[test]
    fn an_ack_one_below_its_sequence_is_the_peers_fault_and_a_right_one_is_not() {
        // 300016 (ours>freertos): FreeRTOS-Plus-TCP acknowledges 29 octets
        // with SEQ one below its SND.NXT, every time they are sent again.
        let run = |seq: u32| {
            vec![
                seen(1, Out, true, (500, 101, flag::ACK, 29)),
                seen(2, In, false, (seq, 529, flag::ACK, 0)),
            ]
        };
        assert!(acks_below_its_sequence(&run(100)).is_some());
        assert!(acks_below_its_sequence(&run(101)).is_none());
        // 300210332046: a forged ACK past all that was sent is not taken.
        let mut forged = run(100);
        forged.insert(1, seen(1, In, false, (101, 100_529, flag::ACK, 0)));
        assert!(acks_below_its_sequence(&forged).is_some());
        // 300230330913: a FIN and its copies in an instant, each with a newer
        // ACK, and our ACK of the FIN after them.
        let fins = |second: u32| {
            let fin = flag::FIN | flag::ACK;
            vec![
                seen(1, Out, true, (500, 101, flag::ACK, 30)),
                seen(2, In, false, (101, 500, fin, 0)),
                seen(2, In, false, (second, 530, fin, 0)),
                seen(2, Out, true, (530, 102, flag::ACK, 0)),
            ]
        };
        assert!(acks_below_its_sequence(&fins(101)).is_some());
        assert!(acks_below_its_sequence(&fins(102)).is_none(), "control");
        // A keep-alive below the window, the octets acknowledged before it.
        let mut kept = run(101);
        kept.push(seen(3, In, false, (100, 529, flag::ACK, 0)));
        assert!(acks_below_its_sequence(&kept).is_none());
    }

    #[test]
    fn a_window_opened_below_its_sequence_is_not_read() {
        // 300230002267 (ours>freertos): a FIN with a window of 0, then the
        // window of 327 on the FIN's own number.
        let run = |seq: u32, window: u16| {
            let fin = (83, 989, flag::FIN | flag::ACK, 0);
            let mut shut = [seen(2, In, true, fin), seen(6, In, false, fin)];
            for x in &mut shut {
                x.tcp.window = 0;
            }
            let [sent, came] = shut;
            let mut open = [(2, true), (6, false)]
                .map(|(at, sent)| seen(at, In, sent, (seq, 989, flag::ACK, 0)));
            for x in &mut open {
                x.tcp.window = window;
            }
            let [open_sent, open_came] = open;
            let first = seen(1, Out, true, (662, 83, flag::ACK, 327));
            let ours = seen(6, Out, true, (989, 84, flag::ACK, 0));
            vec![first, sent, open_sent, came, open_came, ours]
        };
        assert!(window_below_its_sequence(&run(83, 327), i64::MAX).is_some());
        // 300230243809: the window on a second FIN.
        let mut again = run(83, 327);
        for k in [2, 4] {
            again[k].tcp.flags |= flag::FIN;
        }
        assert!(window_below_its_sequence(&again, i64::MAX).is_some());
        // And a right one, 18 s later.
        again.push(seen(18_000, In, false, (84, 989, flag::ACK, 0)));
        assert!(window_below_its_sequence(&again, 2_000_000).is_some());
        assert!(
            window_below_its_sequence(&again, i64::MAX).is_none(),
            "control: still open"
        );
        // The first seed: a forged ACK of octets never sent, later.
        let mut forged = run(83, 327);
        forged.push(seen(9, In, false, (84, 100_989, flag::ACK, 0)));
        assert!(window_below_its_sequence(&forged, i64::MAX).is_some());
        assert!(
            window_below_its_sequence(&run(84, 327), i64::MAX).is_none(),
            "control: SND.NXT"
        );
        assert!(
            window_below_its_sequence(&run(83, 0), i64::MAX).is_none(),
            "control: still 0"
        );
        // An old segment the network held back was right when it was sent.
        let mut old = run(83, 327);
        old.swap(1, 2);
        assert!(
            window_below_its_sequence(&old, i64::MAX).is_none(),
            "control: late"
        );
    }

    #[test]
    fn an_ack_of_another_syn_taken_in_syn_received_is_the_peers_fault() {
        // 300230015300 (ours>freertos). `run` with no forged SYN is a stack
        // under test that acknowledges a wrong number by itself.
        let with = |forged: u32, ack: u32, seq: u32, answer: u8| {
            vec![
                seen(1, In, false, (forged, 0, flag::SYN, 0)),
                seen(1, Out, true, (241, 0, flag::SYN, 0)),
                seen(1, Out, false, (241, 0, flag::SYN, 0)),
                seen(1, In, true, (886, 242, flag::SYN | flag::ACK, 0)),
                seen(3, Out, false, (seq, ack, flag::ACK, 0)),
                seen(3, In, true, (887, 242, answer, 1460)),
            ]
        };
        let run = |ack: u32, seq: u32, answer: u8| with(3_655, ack, seq, answer);
        assert!(wrong_ack_of_its_syn(&run(3_656, 242, flag::ACK)));
        assert!(
            !wrong_ack_of_its_syn(&with(5_000, 3_656, 242, flag::ACK)),
            "control: no forged SYN has that number"
        );
        assert!(
            !wrong_ack_of_its_syn(&run(887, 242, flag::ACK)),
            "control: its SYN"
        );
        assert!(
            !wrong_ack_of_its_syn(&run(3_656, 242, flag::RST)),
            "control: a reset"
        );
        assert!(
            !wrong_ack_of_its_syn(&run(3_656, 241, flag::ACK)),
            "control: dropped first"
        );
    }

    #[test]
    fn an_ack_on_text_wholly_below_the_window_is_not_heard() {
        // 300020000118 (ours>smol): smoltcp's timer sets its SND.NXT back,
        // and every ACK of our octets comes on empty segments or on resends
        // below our RCV.NXT 4286342668.
        let run = |len: usize| {
            vec![
                seen(
                    1,
                    Out,
                    true,
                    (3_218_777_951, 4_286_342_668, flag::ACK, 3912),
                ),
                seen(2, In, false, (4_286_342_589, 3_218_781_863, flag::ACK, 0)),
                seen(3, In, false, (4_286_342_589, 3_218_781_863, flag::ACK, len)),
            ]
        };
        assert!(acks_below_its_sequence(&run(79)).is_some());
        // One octet past RCV.NXT is acceptable: its ACK is heard.
        assert!(acks_below_its_sequence(&run(80)).is_none());
    }

    #[test]
    fn a_syn_ack_sent_twice_acknowledged_the_syn_the_first_time() {
        // 300019693977 (smol>ours): two copies of the SYN,ACK arrive, and the
        // path refuses all the text, so the peer has nothing more to say.
        let run = |first: u8| {
            let syn_ack = flag::SYN | flag::ACK;
            vec![
                seen(1, Out, true, (500, 0, flag::SYN, 0)),
                seen(2, In, false, (100, 501, first, 0)),
                seen(3, Out, true, (501, 101, flag::ACK, 0)),
                seen(4, In, false, (100, 501, syn_ack, 0)),
            ]
        };
        assert!(acks_below_its_sequence(&run(flag::SYN | flag::ACK)).is_none());
        // Without a SYN, SYN-SENT drops a segment, its ACK unread.
        assert!(acks_below_its_sequence(&run(flag::ACK)).is_some());
        // 1447500000296: each SYN,ACK of ours is answered with <SEQ=ISS>.
        let answered = [
            seen(1, Out, true, (500, 101, flag::SYN | flag::ACK, 0)),
            seen(2, In, false, (100, 501, flag::ACK, 0)),
        ];
        assert!(acks_below_its_sequence(&answered).is_some());
    }

    #[test]
    fn a_hold_reads_to_the_end_after_its_wait() {
        use crate::app::Mode;
        // DST 1448800009288: the guest's `hold` sleeps, then reads to the end.
        assert!(super::reads_to_the_end(Mode::Hold(1289)));
        assert!(super::reads_to_the_end(Mode::Sink));
        assert!(super::reads_to_the_end(Mode::Source(4)));
        assert!(!super::reads_to_the_end(Mode::Rst));
    }

    /// 1422800001891 (ours>linux): Linux 6.8.0's MPTCP socket, fallen back
    /// to TCP, acknowledged 99593 octets and the FIN; its application read
    /// 4838 and then the end.
    #[test]
    fn a_peer_silent_under_segments_that_owe_an_ack_is_at_fault() {
        let run = |seq: u32, len: usize, times: &[i64], came: bool, tail: Option<Seen>| {
            let mut all = vec![
                seen(0, In, true, (500, 0, flag::SYN, 0)),
                seen(1, Out, true, (100, 501, flag::SYN | flag::ACK, 0)),
                seen(2, In, true, (501, 101, flag::FIN | flag::ACK, 0)),
            ];
            all.extend(
                times
                    .iter()
                    .map(|at| seen(*at, Out, !came, (seq, 502, flag::ACK, len))),
            );
            all.extend(tail);
            super::segments_unanswered(&all).is_some()
        };
        let alive = [291, 582, 873];
        assert!(run(100, 0, &alive, true, None), "keep-alives");
        assert!(run(101, 655, &alive, true, None), "text in the window");
        assert!(!run(101, 0, &alive, true, None), "control: owes nothing");
        assert!(!run(100, 0, &alive, false, None), "control: none arrived");
        assert!(
            !run(100, 0, &[291, 300, 310], true, None),
            "control: too soon"
        );
        let answer = seen(900, In, true, (502, 101, flag::ACK, 0));
        assert!(
            !run(100, 0, &alive, true, Some(answer)),
            "control: answered"
        );
    }

    #[test]
    fn a_peer_took_everything_when_it_acknowledged_the_fin() {
        let run = |last: u32, flags: u8| {
            super::whole_acknowledged(
                1000,
                &[
                    seen(0, In, true, (500, 0, flag::SYN, 0)),
                    seen(1, Out, true, (100, 501, flag::SYN | flag::ACK, 0)),
                    seen(3, Out, true, (101, 501, flag::ACK, 1000)),
                    seen(4, In, true, (501, last, flags, 0)),
                ],
            )
        };
        assert!(run(1102, flag::ACK));
        assert!(!run(1101, flag::ACK), "the octets and no FIN");
        assert!(!run(1102, flag::RST | flag::ACK));
    }

    #[test]
    fn octets_acknowledged_and_never_read_before_the_end_are_the_peers_fault() {
        let shut = |rx: u64, own_fin_ms: i64, marks: u64, shuts: bool| {
            let seen = vec![
                seen(0, In, true, (500, 0, flag::SYN, 0)),
                seen(1, Out, true, (100, 501, flag::SYN | flag::ACK, 0)),
                seen(2, In, true, (501, 101, flag::ACK, 0)),
                seen(3, Out, true, (101, 501, flag::ACK, 1000)),
                seen(4, In, true, (501, 1101, flag::ACK, 0)),
                seen(5, Out, true, (1101, 501, flag::FIN | flag::ACK, 0)),
                seen(6, Out, false, (1101, 501, flag::FIN | flag::ACK, 0)),
                seen(own_fin_ms, In, true, (501, 1102, flag::FIN | flag::ACK, 0)),
            ];
            acknowledged_not_read(1000, rx, marks, shuts, &seen)
        };
        let run = |rx, own_fin_ms, marks| shut(rx, own_fin_ms, marks, false);
        assert!(run(400, 7, 0).is_some());
        assert!(run(1000, 7, 0).is_none(), "control: every octet read");
        assert!(run(400, 5, 0).is_none(), "control: the peer closed first");
        // 1449800005727: it shut its sending side first, and read on.
        assert!(shut(400, 5, 0, true).is_some());
        assert!(shut(1000, 5, 0, true).is_none(), "control: all read");
        assert!(super::shuts_then_reads(crate::app::Mode::Idle(456)));
        assert!(!super::shuts_then_reads(crate::app::Mode::Rst));
        // 1449800013079: a reset after the whole was acknowledged took
        // nothing; one before may have.
        let reset = |acked_first: bool| {
            let mut run = vec![
                seen(0, In, true, (500, 0, flag::SYN, 0)),
                seen(1, Out, true, (100, 501, flag::SYN | flag::ACK, 0)),
                seen(2, In, true, (501, 101, flag::FIN | flag::ACK, 0)),
                seen(3, Out, true, (101, 502, flag::FIN | flag::ACK, 1000)),
                seen(4, Out, false, (101, 502, flag::FIN | flag::ACK, 1000)),
                seen(5, In, true, (502, 1102, flag::ACK, 0)),
            ];
            let at = if acked_first { 6 } else { 5 };
            run.insert(at, seen(5, Out, true, (1102, 0, flag::RST, 0)));
            acknowledged_not_read(1000, 400, 0, true, &run)
        };
        assert!(reset(true).is_some());
        assert!(reset(false).is_none(), "control: the reset came first");
        assert!(super::shuts_then_reads(crate::app::Mode::Source(10)));
        assert!(!super::shuts_then_reads(crate::app::Mode::Sink));
        // 300002952316 (smol>linux, round 514): urgent marks, and Linux with
        // SO_OOBINLINE off skips one octet each at most.
        assert!(run(990, 7, 65).is_none());
        assert!(
            run(400, 7, 65).is_some(),
            "control: more missing than marks"
        );
    }

    /// DST 1432800004341 (ours>linux 6.8, MPTCP fallen back to TCP).
    #[test]
    fn a_shutdown_refused_after_a_whole_exchange_is_the_peers_fault() {
        let run = vec![
            seen(0, In, true, (500, 0, flag::SYN, 0)),
            seen(1, Out, true, (100, 501, flag::SYN | flag::ACK, 0)),
            seen(2, In, true, (501, 101, flag::FIN | flag::ACK, 0)),
        ];
        assert!(shutdown_refused("os:107", true, &run).is_some());
        assert!(
            shutdown_refused("none", true, &run).is_none(),
            "control: no error"
        );
        assert!(
            shutdown_refused("os:107", false, &run).is_none(),
            "control: octets missing"
        );
        assert!(
            shutdown_refused("os:107", true, &run[..2]).is_none(),
            "control: no FIN"
        );
    }

    /// DST 1432500001180 (ours>freertos): the handshake's ACK was lost, and
    /// FreeRTOS-Plus-TCP reset the FIN that came next.
    #[test]
    fn a_fin_that_acknowledges_the_syn_reset_in_syn_received_is_the_peers_fault() {
        let fin_at = |fin_seq: u32, acked_first: bool, fin_ack: u32| {
            let mut run = vec![
                seen(0, Out, true, (100, 0, flag::SYN, 0)),
                seen(1, In, true, (500, 101, flag::SYN | flag::ACK, 0)),
                seen(2, Out, true, (101, 501, flag::ACK, 0)),
            ];
            if acked_first {
                run.push(seen(2, Out, false, (101, 501, flag::ACK, 0)));
            }
            run.push(seen(
                3,
                Out,
                true,
                (fin_seq, fin_ack, flag::FIN | flag::ACK, 0),
            ));
            run.push(seen(
                3,
                Out,
                false,
                (fin_seq, fin_ack, flag::FIN | flag::ACK, 0),
            ));
            run.push(seen(4, In, true, (501, 101, flag::RST | flag::ACK, 0)));
            run[1].tcp.window = 2000;
            // 300210001728: the SYN came twice.
            run.insert(2, seen(1, Out, false, (100, 0, flag::SYN, 0)));
            syn_received_fin_reset(&run)
        };
        let run = |acked_first, fin_ack| fin_at(101, acked_first, fin_ack);
        // 1450500000839: the FIN past 1063 octets that were lost.
        assert!(fin_at(1164, false, 501).is_some());
        assert!(
            fin_at(2101, false, 501).is_none(),
            "control: past the window"
        );
        assert!(fin_at(100, false, 501).is_none(), "control: below RCV.NXT");
        assert!(run(false, 501).is_some());
        assert!(run(true, 501).is_none(), "control: ESTABLISHED by the ACK");
        assert!(run(false, 502).is_none(), "control: an ACK past SND.NXT");
    }

    #[test]
    fn keep_alives_answered_only_below_the_window_are_the_peers_fault() {
        // 1420500002275 (ours>freertos): FreeRTOS-Plus-TCP answers each
        // keep-alive with SEQ one below its SND.NXT; the stack under test
        // drops each answer and, after its probes, resets.
        let run = |answer_seq: u32| {
            let mut run = vec![
                seen(0, Out, true, (100, 0, flag::SYN, 0)),
                seen(1, In, true, (500, 101, flag::SYN | flag::ACK, 0)),
                seen(2, Out, true, (101, 501, flag::ACK, 0)),
            ];
            for k in 0..3 {
                let at = 300 + k * 300;
                run.push(seen(at, Out, true, (100, 501, flag::ACK, 0)));
                run.push(seen(at + 1, In, false, (answer_seq, 101, flag::ACK, 0)));
            }
            run.push(seen(1200, Out, true, (101, 0, flag::RST, 0)));
            run
        };
        assert!(keep_alive_answered_below(&run(500), None).is_some());
        // 1427500003060 (ours>freertos): one answer below, then silence.
        let mut one = run(500);
        one.retain(|x| !(x.way == In && !x.sent && x.at > 400_000));
        assert!(keep_alive_answered_below(&one, None).is_some());
        // 1427500003060 again: the peer's FIN after the first probe, then
        // the probes as above.
        let mut fin = run(500);
        fin.retain(|x| !(x.way == In && !x.sent && x.at > 400_000));
        fin.insert(
            3,
            seen(201, In, false, (500, 101, flag::ACK | flag::FIN, 0)),
        );
        fin.insert(3, seen(200, Out, true, (100, 501, flag::ACK, 0)));
        assert!(keep_alive_answered_below(&fin, None).is_some());
        let mut none = run(500);
        none.retain(|x| !(x.way == In && !x.sent && x.at > 100_000));
        assert!(
            keep_alive_answered_below(&none, None).is_none(),
            "control: no answer at all"
        );
        assert!(
            keep_alive_answered_below(&run(501), None).is_none(),
            "control: answers at RCV.NXT"
        );
        // 300230390311 (ours>freertos): the user timeout ends the connection
        // after the probes, and sends nothing.
        let silent = |answer_seq: u32| {
            let mut run = run(answer_seq);
            run.pop();
            run
        };
        assert!(keep_alive_answered_below(&silent(500), Some(1_200_000)).is_some());
        assert!(
            keep_alive_answered_below(&silent(501), Some(1_200_000)).is_none(),
            "control: answers at RCV.NXT"
        );
        let mut text = silent(500);
        text.push(seen(1_000, In, false, (501, 101, flag::ACK, 10)));
        assert!(
            keep_alive_answered_below(&text, Some(1_200_000)).is_none(),
            "control: then text in order"
        );
        // Our ACKs past what the peer sent: its right answers only look low.
        for wrong in [3..9, 3..4] {
            let mut past = run(501);
            for x in past[wrong].iter_mut().filter(|x| x.way == Out) {
                x.tcp.ack = 502;
            }
            assert!(keep_alive_answered_below(&past, None).is_none());
        }
    }

    #[test]
    fn a_peer_past_r2_answers_octets_with_a_reset() {
        // 1413000001965 (smol>ours): a Destination Options header came before
        // every second segment, which smoltcp knows none of (RFC 8200 4), so
        // it took none of the peer's 872 octets from 2 s on. The peer closed
        // after R2 and reset what smoltcp sent again.
        let run = |first: i64, reset: bool| {
            let mut run = vec![
                seen(first, In, true, (833, 397, flag::ACK, 872)),
                seen(125_000, Out, true, (397, 833, flag::ACK, 0)),
                seen(125_000, In, true, (1705, 397, flag::ACK, 0)),
            ];
            for at in [185_000, 245_000] {
                run.push(seen(at, Out, true, (300, 833, flag::ACK, 97)));
                run.push(seen(at, Out, false, (300, 833, flag::ACK, 97)));
                if reset {
                    run.push(seen(at, In, true, (833, 0, flag::RST, 0)));
                }
            }
            run
        };
        assert!(resent_unanswered(&run(2000, true)).is_none());
        assert!(resent_unanswered(&run(2000, false)).is_some(), "silence");
        assert!(resent_unanswered(&run(120_000, true)).is_some(), "under R2");
    }

    #[test]
    fn a_fin_on_the_syns_number_finishes_nothing() {
        // 1400000078352 (smol>ours): smoltcp, closing in SYN-RECEIVED, sends
        // its FIN at its ISS; ours's ACK of ISS + 1 covers the SYN only.
        let run = |fin_seq: u32| {
            vec![
                seen(1, Out, true, (99, 0, flag::SYN, 0)),
                seen(2, In, true, (499, 100, flag::SYN | flag::ACK, 0)),
                seen(3, Out, true, (100, 500, flag::ACK, 0)),
                seen(4, In, true, (fin_seq, 100, flag::FIN | flag::ACK, 0)),
                seen(5, In, false, (fin_seq, 100, flag::FIN | flag::ACK, 0)),
                seen(6, Out, true, (100, 501, flag::FIN | flag::ACK, 0)),
                seen(7, Out, false, (100, 501, flag::FIN | flag::ACK, 0)),
                seen(8, In, true, (501, 101, flag::ACK, 0)),
                seen(9, In, false, (501, 101, flag::ACK, 0)),
            ]
        };
        assert!(both_finished(&run(500)));
        assert!(!both_finished(&run(499)));
    }

    #[test]
    fn a_reset_of_text_at_rcv_nxt_is_the_peers_fault() {
        // 1100200003806 (ours>freertos): the SYN,ACK comes twice, FreeRTOS
        // acknowledges it, and resets the first text.
        let run = |seq: u32, by_us: bool| {
            let mut run = vec![
                seen(1, In, true, (77, 0, flag::SYN, 0)),
                seen(2, Out, false, (499, 78, flag::SYN | flag::ACK, 0)),
                seen(3, In, true, (78, 500, flag::ACK, 0)),
                seen(4, Out, false, (seq, 78, flag::ACK, 1460)),
            ];
            if by_us {
                run.push(seen(5, Out, false, (500, 78, flag::RST, 0)));
            }
            run.push(seen(6, In, true, (78, 500, flag::RST | flag::ACK, 0)));
            run
        };
        assert!(reset_for_nothing(true, true, &run(500, false)).is_some());
        assert!(reset_for_nothing(false, true, &run(500, false)).is_none());
        assert!(reset_for_nothing(true, false, &run(500, false)).is_none());
        assert!(reset_for_nothing(true, true, &run(500, true)).is_none());
        assert!(reset_for_nothing(true, true, &run(99_500, false)).is_none());
    }

    #[test]
    fn a_window_shut_on_every_probe_is_the_fault_of_a_peer_that_reads() {
        // 1100200001129, 1100200001902 (ours>gvisor): one octet taken, and
        // a window of 0 to every probe for 240 s.
        let run = |opens: bool| {
            let mut run = Vec::new();
            for k in 0..7 {
                run.push(seen(1_000 << k, Out, false, (500, 78, flag::ACK, 1)));
                let mut answer = seen((1_000 << k) + 1, In, true, (78, 500, flag::ACK, 0));
                answer.tcp.window = u16::from(opens && k == 6);
                run.push(answer);
            }
            run
        };
        let end = 240_000_000;
        let reads = Some(0);
        assert!(window_shut_for_good(reads, &run(false), &[], end).is_some());
        assert!(window_shut_for_good(None, &run(false), &[], end).is_none());
        assert!(window_shut_for_good(reads, &run(true), &[], end).is_none());
        assert!(window_shut_for_good(reads, &run(false), &[], 90_000_000).is_none());
        // 1421500000157 (gvisor>ours): the link wrote every window of 0.
        let cut: Vec<i64> = (0..7).map(|k| (1_000i64 << k) * 1000 + 1000).collect();
        assert!(window_shut_for_good(reads, &run(false), &cut, end).is_none());
        // Control: the link cut only the first two; the peer kept the rest shut.
        assert!(window_shut_for_good(reads, &run(false), &cut[..2], end).is_some());
        // 1432500003849 (ours>gvisor): an application that waits, then
        // reads; with fewer than five probes after it reads, nothing is said.
        assert!(window_shut_for_good(Some(1_000), &run(false), &[], end).is_some());
        assert!(window_shut_for_good(Some(5_000_000), &run(false), &[], end).is_none());
    }

    #[test]
    fn a_source_reads_once_its_fin_is_sent() {
        let run = |last: u8| {
            vec![
                seen(5, Out, false, (500, 78, flag::ACK, 1)),
                seen(9, In, true, (78, 501, last, 20)),
            ]
        };
        assert_eq!(
            reads_after_its_fin(&run(flag::FIN | flag::ACK)),
            Some(4_000)
        );
        assert_eq!(
            reads_after_its_fin(&run(flag::ACK)),
            None,
            "it may still write"
        );
        // Its FIN went before the first octets came.
        let mut first = run(flag::FIN | flag::ACK);
        first.swap(0, 1);
        first[0].at = 0;
        assert_eq!(reads_after_its_fin(&first), Some(0));
    }

    #[test]
    fn a_fin_numbered_before_the_last_octet_written_is_the_peers_fault() {
        let run = [
            seen(1, In, true, (99, 500, flag::SYN | flag::ACK, 0)),
            seen(2, In, true, (100, 500, flag::ACK, 2748)),
            seen(3, In, true, (2848, 500, flag::FIN | flag::ACK, 24)),
        ];
        assert!(fin_before_text(3000, &run).is_some());
        assert!(fin_before_text(2772, &run).is_none());
        assert!(fin_before_text(3000, &run[..2]).is_none(), "no FIN");
    }

    #[test]
    fn a_fin_in_answer_to_every_ack_is_the_peers_fault() {
        let run = |gap_ms: i64| {
            let fin = |k| seen(k * gap_ms, In, true, (100, 500, flag::FIN | flag::ACK, 0));
            (0..120).map(fin).collect::<Vec<_>>()
        };
        assert!(fin_resent_at_once(&run(1)).is_some());
        assert!(fin_resent_at_once(&run(200)).is_none(), "a timer's");
        // Planted faults of the stack under test: each FIN that came is
        // answered with an ACK of another number.
        let answered = |ack: u32| {
            let fin = (100, 500, flag::FIN | flag::ACK, 0);
            let all = (0..120).flat_map(|at| {
                let ours = seen(at, Out, true, (500, ack, flag::ACK, 0));
                [seen(at, In, true, fin), seen(at, In, false, fin), ours]
            });
            fin_resent_at_once(&all.collect::<Vec<_>>()).is_some()
        };
        assert!(answered(101));
        assert!(!answered(100), "control: the FIN not acknowledged");
        assert!(!answered(102), "control: an ACK past the FIN");
    }

    #[test]
    fn a_silence_the_peer_ends_itself_is_one_too() {
        // 1100200005098 (ours>gvisor): 7 sendings unanswered over 122 s, and
        // a segment of gVisor's own after 241 s.
        let run = |times: i64| {
            let mut run = vec![seen(1, In, true, (100, 500, flag::ACK, 0))];
            for k in 0..times {
                for sent in [true, false] {
                    run.push(seen(1000 << k, Out, sent, (500, 100, flag::ACK, 12)));
                }
            }
            run.push(seen(241_000, In, true, (100, 500, flag::ACK, 0)));
            run
        };
        assert!(resent_unanswered(&run(7)).is_some());
        // 1410200001230 (ours>freertos): three over 3 s before our user
        // timeout; an ACK MUST come within 0.5 s (RFC 9293 3.8.6.3).
        assert!(resent_unanswered(&run(3)).is_some());
        assert!(resent_unanswered(&run(2)).is_none());
        // 1410200000129 (ours>gvisor): two probes of its shut window, 60 s
        // apart, and no word before we give up.
        let mut probes = vec![seen(4_203, In, true, (100, 500, flag::ACK, 0))];
        for at in [68_204, 128_204] {
            probes.push(seen(at, Out, true, (500, 100, flag::ACK, 1)));
            probes.push(seen(at, Out, false, (500, 100, flag::ACK, 1)));
        }
        assert!(resent_unanswered(&probes).is_some());
    }

    #[test]
    fn an_empty_segment_at_the_right_edge_calls_for_no_ack() {
        // DST 1449000017544 (smol>ours): the peer acknowledged 1000 with a
        // window to 1400; the sender had sent to 1403, resent from 1000
        // after a timeout, and sent empty segments at 1400 twice, 17 s apart.
        let run = |at: u32| {
            let mut ack = seen(1, In, true, (100, 1000, flag::ACK, 0));
            ack.tcp.window = 400;
            let mut run = vec![seen(0, Out, false, (997, 100, flag::ACK, 406)), ack];
            for ms in [31_027, 48_425] {
                for sent in [true, false] {
                    run.push(seen(ms, Out, sent, (at, 100, flag::ACK, 0)));
                }
            }
            run
        };
        assert!(resent_unanswered(&run(1400)).is_none());
        assert!(resent_unanswered(&run(1200)).is_none());
        // Control: below RCV.NXT, as a keep-alive, it calls for an ACK.
        assert!(resent_unanswered(&run(999)).is_some());
    }

    #[test]
    fn a_listener_synchronized_by_the_peer_s_fin_is_synchronized() {
        use crate::stack::TcpState;
        // DST 1449000026711 (ours>smol): a forged SYN set the IRS two
        // octets on, and the peer's FIN of 152 octets took SYN-RECEIVED to
        // CLOSE-WAIT.
        let states = [
            (886_886, TcpState::Listen),
            (1_118_512, TcpState::SynReceived),
            (1_123_626, TcpState::CloseWait),
        ];
        assert_eq!(super::synchronized_at(&states), Some(1_123_626));
        assert_eq!(super::synchronized_at(&states[..2]), None);
    }

    #[test]
    fn a_peer_that_keeps_octets_behind_an_open_window_holds_them_back() {
        // 1410200003440 (ours>freertos): 576 of 3000 echoed octets, all
        // acknowledged, a window of 639, and nothing more.
        let run = |ack: u32, seq: u32| {
            vec![
                seen(1, In, true, (99, 0, flag::SYN, 0)),
                seen(2, Out, false, (499, 100, flag::SYN | flag::ACK, 0)),
                seen(3, In, true, (100, 500, flag::ACK, 576)),
                seen(4, Out, false, (seq, ack, flag::ACK, 0)),
            ]
        };
        let end = 60_000_000;
        assert!(held_back(3000, 576, &run(676, 500), end).is_some());
        assert!(held_back(576, 576, &run(676, 500), end).is_none());
        assert!(held_back(3000, 576, &run(100, 500), end).is_none());
        // 1410300007811 (smol>ours): the ACK of its octets comes past the
        // window it offered (100), so the peer does not read it.
        assert!(held_back(3000, 576, &run(676, 99_500), end).is_none());
        // 300020201942 (smol>ours): its octets were never acknowledged; a
        // forged reset carries an ACK of them.
        let mut forged = run(100, 500);
        forged.push(seen(5, Out, false, (400, 676, flag::RST | flag::ACK, 0)));
        assert!(held_back(3000, 576, &forged, end).is_none());
        forged[4].tcp.flags = flag::ACK;
        assert!(held_back(3000, 576, &forged, end).is_some(), "control");
        // 1410300004813 (smol>ours): its SYN drew no SYN (smoltcp sends a
        // FIN in its place): the peer is in SYN-SENT.
        let mut no_syn = run(100, 500);
        no_syn[1].tcp.flags = flag::FIN | flag::ACK;
        no_syn.truncate(2);
        assert!(held_back(3000, 0, &no_syn, end).is_none());
        // 1427500004154 (ours>freertos): keep-alives every 11 s, each
        // answered with the same ACK and no octets.
        let mut alive = run(676, 500);
        for k in 1..6 {
            alive.push(seen(k * 11_000, Out, false, (499, 676, flag::ACK, 0)));
            alive.push(seen(k * 11_000, In, true, (676, 500, flag::ACK, 0)));
        }
        assert!(held_back(3000, 576, &alive, end).is_some());
        // 300230394568 (ours>freertos): a forged ACK of octets it has not
        // sent, which it drops with its window (RFC 9293 3.10.7.4 fifth
        // check).
        let mut unsent = run(676, 500);
        unsent.push(seen(5, Out, false, (500, 100_676, flag::ACK, 0)));
        assert!(held_back(3000, 576, &unsent, end).is_some());
        // 300017648265 (smol>ours): text of the whole window is lost each
        // time, and the FIN after it lies on the right edge.
        let at_edge = |fin: u32| {
            let mut run = run(676, 500);
            run.push(seen(5, In, true, (676, 500, flag::ACK, 10)));
            run.push(seen(6, Out, false, (fin, 686, flag::FIN | flag::ACK, 0)));
            run
        };
        assert!(held_back(3000, 576, &at_edge(600), end).is_none());
        assert!(
            held_back(3000, 576, &at_edge(599), end).is_some(),
            "control: the window's last number"
        );
    }

    #[test]
    fn a_window_the_rfcs_update_rule_leaves_shut_is_allowed_and_shown_apart() {
        // Seeds 617 and 953 of `--plans two-falls` (smol>ours): an old
        // segment with a new ACK and an open window; by RFC 9293 3.10.7.4
        // SND.WND stays 0, so the peer only probes.
        let run = |old_seq: u32| {
            let mut shut = seen(4, Out, false, (550, 150, flag::ACK, 0));
            shut.tcp.window = 0;
            vec![
                seen(1, In, true, (99, 0, flag::SYN, 0)),
                seen(2, Out, false, (499, 100, flag::SYN | flag::ACK, 0)),
                seen(3, In, true, (100, 500, flag::ACK, 100)),
                shut,
                seen(5, Out, false, (old_seq, 200, flag::ACK, 10)),
            ]
        };
        let end = 60_000_000;
        let allowed = held_back(3000, 100, &run(500), end).expect("a finding");
        assert!(allowed.0, "{}", allowed.1);
        // Control: SEG.SEQ past SND.WL1 sets the window, so the hold is the
        // peer's fault.
        let wrong = held_back(3000, 100, &run(560), end).expect("a finding");
        assert!(!wrong.0, "{}", wrong.1);
    }

    #[test]
    fn an_echo_that_never_ended_took_what_its_stack_acknowledged() {
        // 1439500000047 (ours>freertos): FreeRTOS-Plus-TCP acknowledged
        // 30009 octets and ours's FIN, echoed 162 into a window of 252, and
        // its application never ended, so it made no report.
        let run = vec![
            seen(1, In, true, (99, 0, flag::SYN, 0)),
            seen(2, Out, false, (499, 100, flag::SYN | flag::ACK, 0)),
            seen(3, In, true, (100, 500, flag::ACK, 162)),
            seen(4, Out, false, (500, 262, flag::ACK, 495)),
            seen(5, In, true, (262, 995, flag::ACK, 0)),
            seen(6, Out, false, (995, 262, flag::FIN | flag::ACK, 0)),
            seen(7, In, true, (262, 996, flag::ACK, 0)),
        ];
        assert_eq!(taken(&run), 496);
        assert!(held_back(taken(&run).min(495), 162, &run, 60_000_000).is_some());
        assert_eq!(taken(&run[..1]), 0);
    }

    #[test]
    fn a_fin_given_up_with_a_reset_before_r2_is_the_peers_fault() {
        // 1410200006888 (ours>lwip): our window is shut to its FIN; lwIP
        // sends it again for 8 s, forgets the connection, and resets it when
        // the window opens.
        let run = |reset_at: i64, by_us: bool| {
            let fin = (100, 500, flag::FIN | flag::ACK, 0);
            let mut run: Vec<Seen> = [1, 1_500, 3_000, 8_000]
                .map(|at| seen(at, In, true, fin))
                .into();
            if by_us {
                run.push(seen(9_000, Out, false, (500, 100, flag::RST, 0)));
            }
            run.push(seen(reset_at - 1, Out, false, (500, 100, flag::ACK, 0)));
            run.push(seen(
                reset_at,
                In,
                true,
                (101, 500, flag::RST | flag::ACK, 0),
            ));
            run
        };
        assert!(fin_reset_early(true, &run(25_000, false)).is_some());
        assert!(fin_reset_early(false, &run(25_000, false)).is_none());
        assert!(fin_reset_early(true, &run(25_000, true)).is_none());
        assert!(fin_reset_early(true, &run(125_000, false)).is_none());
        let mut ours = run(25_000, false);
        ours.insert(1, seen(2, In, false, (100, 500, flag::FIN | flag::ACK, 0)));
        ours.insert(2, seen(2, Out, true, (500, 100, flag::ACK, 0)));
        assert!(
            fin_reset_early(true, &ours).is_none(),
            "control: the FIN came and we did not acknowledge it"
        );
    }

    #[test]
    fn a_fin_given_up_after_r2_is_not_forgotten() {
        // 2818 (formal>ours): the first ACK of its FIN comes with text, 107 s
        // after it sent the FIN for the last time; it answers with a reset.
        let run = |sent: &[i64], heard: i64| {
            let fin = (100, 500, flag::FIN | flag::ACK, 0);
            let mut run: Vec<Seen> = sent.iter().map(|at| seen(*at, In, true, fin)).collect();
            run.push(seen(heard, Out, true, (500, 101, flag::ACK, 9)));
            run.push(seen(heard, Out, false, (500, 101, flag::ACK, 9)));
            run.push(seen(heard, In, true, (101, 0, flag::RST, 0)));
            fin_wait_2_given_up(&run).is_some()
        };
        let sent = [8, 1_008, 3_008, 7_008, 15_008, 31_008, 63_009, 123_009];
        assert!(!run(&sent, 230_369));
        assert!(run(&sent[..6], 40_000), "control: before R2");
        assert!(run(&sent[..2], 230_369), "control: sent again only once");
    }

    #[test]
    fn a_syn_ack_given_up_before_r2_is_the_peers_fault() {
        // 300210112146 (ours>freertos).
        let run = |sent: &[i64], ours: i64| {
            let mut run: Vec<Seen> = sent
                .iter()
                .map(|&at| seen(at, In, true, (500, 101, flag::SYN | flag::ACK, 0)))
                .collect();
            let fin = (101, 501, flag::FIN | flag::ACK, 0);
            run.push(seen(ours, Out, false, fin));
            run.push(seen(ours, In, true, (501, 101, flag::RST | flag::ACK, 0)));
            syn_ack_given_up(true, &run).is_some()
        };
        assert!(run(&[1_012, 2_012], 226_746));
        assert!(run(&[1_012, 2_012], 30_000), "the next was due by 5 s");
        assert!(!run(&[1_012, 2_012], 4_000), "control: no silence");
        let to_r2 = [0, 1_000, 3_000, 7_000, 15_000, 31_000, 63_000, 123_000];
        assert!(!run(&to_r2, 226_746), "control: sent for three minutes");
        // 300230064721: one SYN,ACK, no other for 45 s, where RFC 6298 2.1
        // and 5.5 have the next go a second later.
        let run = |unmeddled: bool, reset: i64, acknowledges: u32| {
            let run = [
                seen(1_034, In, true, (500, 101, flag::SYN | flag::ACK, 0)),
                seen(reset, Out, false, (101, acknowledges, flag::ACK, 10)),
                seen(reset, In, true, (501, 101, flag::RST | flag::ACK, 0)),
            ];
            syn_ack_given_up(unmeddled, &run).is_some()
        };
        let one = |reset, acknowledges| run(true, reset, acknowledges);
        assert!(one(46_057, 501));
        assert!(!run(false, 46_057, 501), "control: its own timeout, say");
        assert!(!one(46_057, 508), "control: our ACK has another number");
        assert!(!one(3_500, 501), "control: its timer had yet to run out");
    }

    #[test]
    fn probes_a_peer_answers_with_nothing_are_its_fault() {
        // 300210330184 (ours>freertos): our probes, one below RCV.NXT, and
        // FreeRTOS's own keep-alives between them.
        let run = |after: i64| {
            let mut run = vec![seen(1, In, true, (100, 500, flag::ACK, 0))];
            for at in [1_000, 3_000, 7_000, 15_000] {
                run.push(seen(at, Out, false, (499, 101, flag::ACK, 0)));
                run.push(seen(at + after, In, true, (100, 500, flag::ACK, 0)));
            }
            probes_unanswered(&run).is_some()
        };
        assert!(run(900));
        assert!(!run(10), "control: each answered");
        // 300230110900: its own keep-alive, 410 ms after one of them.
        let mut by_chance = vec![seen(1, In, true, (100, 500, flag::ACK, 0))];
        let probe = |at| seen(at, Out, false, (499, 101, flag::ACK, 0));
        by_chance.extend([2_000, 5_000, 9_000, 17_000].map(probe));
        by_chance.push(seen(17_410, In, true, (100, 500, flag::ACK, 0)));
        assert!(probes_unanswered(&by_chance).is_some());
        // A stack under test that sends below RCV.NXT 120 times in 1.2 s: a
        // peer that limits its ACKs owes two or three of them.
        let mut storm = vec![seen(1, In, true, (100, 500, flag::ACK, 0))];
        storm.extend((600..1_800).step_by(10).map(probe));
        assert!(probes_unanswered(&storm).is_none());
    }

    #[test]
    fn text_at_rcv_nxt_a_peer_never_answers_is_its_fault() {
        // 300202061320 (ours>gvisor): 128 octets at RCV.NXT, the window
        // gVisor offers, come again and again. Its own text goes on between
        // them, twice by chance soon after one.
        let run = |after: i64| {
            let mut run = vec![seen(1, In, true, (100, 500, flag::ACK, 0))];
            for (at, soon) in [
                (1_000, true),
                (3_000, true),
                (7_000, false),
                (15_000, false),
                (31_000, false),
                (63_000, false),
                (123_000, false),
            ] {
                run.push(seen(at, Out, false, (500, 101, flag::ACK, 128)));
                let wait = if soon { 16 } else { after };
                run.push(seen(at + wait, In, true, (100, 500, flag::ACK, 924)));
            }
            probes_unanswered(&run).is_some()
        };
        assert!(run(2_016));
        assert!(!run(10), "control: each answered");
    }

    #[test]
    fn a_window_on_an_ack_below_snd_una_opens_nothing() {
        // 300230051810 (ours>freertos): a window of 0, a forged ACK 2^30
        // below SND.UNA with a window of 1024, then windows of 319 only on
        // the number below FreeRTOS's SND.NXT.
        let run = |forged: u32| {
            let window = |at, way, sent, what, window| {
                let mut x = seen(at, way, sent, what);
                x.tcp.window = window;
                x
            };
            let mut all = vec![
                seen(0, Out, true, (500, 100, flag::ACK, 319)),
                window(1, In, true, (100, 819, flag::ACK, 0), 0),
                window(2, In, false, (100, 819, flag::ACK, 0), 0),
                window(1_000, In, false, (100, forged, flag::ACK, 0), 1024),
            ];
            for at in [1_100, 2_100, 4_100] {
                all.push(window(at, In, true, (99, 819, flag::ACK, 0), 319));
                all.push(window(at + 1, In, false, (99, 819, flag::ACK, 0), 319));
            }
            window_below_its_sequence(&all, i64::MAX).is_some()
        };
        assert!(run(819_u32.wrapping_sub(1 << 30)));
        assert!(!run(819), "control: an ACK at SND.UNA opens it");
    }

    #[test]
    fn an_end_told_before_the_text_is_taken_is_the_peers_fault() {
        // 300210220816 (ours>freertos): 62 of 749 octets taken.
        let run = |ack: u32, read: u64| {
            let fin = flag::FIN | flag::ACK;
            let run = vec![
                seen(1, Out, true, (500, 100, fin, 749)),
                seen(2, Out, false, (500, 100, fin, 749)),
                seen(3, In, true, (100, ack, flag::ACK, 0)),
            ];
            end_told_early(read, 749, &run).is_some()
        };
        assert!(run(562, 62));
        assert!(!run(1250, 62), "control: the FIN is acknowledged");
        assert!(!run(562, 749), "control: all was read");
    }

    #[test]
    fn a_fin_sent_twice_and_never_again_is_the_peers_fault() {
        // 300053 (ours>freertos): both ACKs of its FIN are lost; it sends
        // the FIN again once, and 96 s later answers ours with a reset.
        let run = |again_at: Option<i64>, heard: bool| {
            let fin = (100, 500, flag::FIN | flag::ACK, 0);
            let mut run = vec![
                seen(1, In, true, fin),
                seen(2, Out, true, (500, 101, flag::ACK, 0)),
                seen(30, In, true, fin),
            ];
            if heard {
                run.push(seen(40, Out, false, (500, 101, flag::ACK, 0)));
            }
            run.extend(again_at.map(|at| seen(at, In, true, fin)));
            run.push(seen(96_000, In, true, (101, 0, flag::RST, 0)));
            run
        };
        assert!(fin_given_up(&run(None, false)).is_some());
        assert!(fin_given_up(&run(None, true)).is_none());
        assert!(fin_given_up(&run(Some(50_000), false)).is_none());
        // 1100000017881 (smol>ours): never acknowledged, it sends again by
        // its timer for more than 100 s, and closes (RFC 9293 3.8.3).
        let until = |sent: &[i64], reset: i64| {
            let mut r: Vec<Seen> = sent
                .iter()
                .map(|&at| seen(at, In, true, (100, 500, flag::FIN | flag::ACK, 0)))
                .collect();
            r.push(seen(reset, In, true, (101, 0, flag::RST, 0)));
            r
        };
        let backoff = [1, 1_000, 4_000, 16_000, 64_000];
        assert!(fin_given_up(&until(&[&backoff[..], &[124_000]].concat(), 211_000)).is_none());
        // 300230160203 (ours>freertos): 25 copies within 0.2 ms, then none
        // for 192 s, which no retransmission timer does.
        assert!(fin_given_up(&until(&[1; 25], 192_000)).is_some());
        let mut ours = until(&[1; 25], 192_000);
        ours.insert(25, seen(2, In, false, (100, 500, flag::FIN | flag::ACK, 0)));
        ours.insert(26, seen(2, Out, true, (500, 100, flag::ACK, 0)));
        assert!(
            fin_given_up(&ours).is_none(),
            "control: the FIN came and we did not acknowledge it"
        );
        // 1426500007688 (gvisor>ours): the last send at 95 s, the reset at
        // 195 s: its timer may have closed it past R2.
        assert!(fin_given_up(&until(&[&backoff[..], &[90_000]].concat(), 177_000)).is_none());
        assert!(
            fin_given_up(&until(&backoff[..4], 90_000)).is_some(),
            "the reset at 90 s, before R2"
        );
    }

    #[test]
    fn data_sent_again_to_a_silent_peer_is_the_peers_fault() {
        // 300066 (ours>freertos): three FINs, each with a newer ACK; the two
        // after the first are old when they arrive, so their ACKs are not
        // read; FreeRTOS never answers the octets sent again.
        let run = |answered: bool, delivered: bool| {
            let data = (500, 101, flag::ACK, 100);
            let mut run = vec![seen(1, In, true, (100, 500, flag::FIN | flag::ACK, 0))];
            for at in [1_000, 3_000, 7_000, 15_000] {
                run.push(seen(at, Out, true, data));
                if delivered {
                    run.push(seen(at + 1, Out, false, data));
                }
            }
            if answered {
                run.push(seen(15_002, In, true, (101, 500, flag::ACK, 0)));
            }
            run
        };
        assert!(resent_unanswered(&run(false, true)).is_some());
        assert!(resent_unanswered(&run(true, true)).is_none());
        assert!(resent_unanswered(&run(false, false)).is_none());
    }

    #[test]
    fn a_reset_in_fin_wait_2_is_the_peers_fault_and_an_ack_is_not() {
        // 400033 (ours>freertos): its FIN acknowledged, FreeRTOS-Plus-TCP
        // forgets the connection, and resets our FIN 58 s later.
        let run = |answer: u8| {
            vec![
                seen(1, In, true, (100, 500, flag::FIN | flag::ACK, 0)),
                seen(2, Out, true, (500, 101, flag::ACK, 0)),
                seen(3, Out, false, (500, 101, flag::ACK, 0)),
                seen(58_000, Out, true, (500, 101, flag::FIN | flag::ACK, 0)),
                seen(58_001, Out, false, (500, 101, flag::FIN | flag::ACK, 0)),
                seen(58_002, In, true, (101, 501, answer, 0)),
            ]
        };
        assert!(fin_wait_2_given_up(&run(flag::RST)).is_some());
        assert!(fin_wait_2_given_up(&run(flag::ACK)).is_none());
        // 300210330680: a second SYN,ACK comes first.
        let mut late = run(flag::RST);
        late.insert(3, seen(4, Out, false, (499, 100, flag::SYN | flag::ACK, 0)));
        assert!(fin_wait_2_given_up(&late).is_some());
        // 300230132398: a forged ACK past the FIN, before the FIN.
        let mut forged = run(flag::RST);
        forged.insert(0, seen(0, Out, false, (500, 100_101, flag::ACK, 0)));
        assert!(fin_wait_2_given_up(&forged).is_some());
        // 300230169016: a forged ACK past our FIN, after the reset.
        let mut forged_to_us = run(flag::RST);
        forged_to_us.push(seen(70_000, In, false, (101, 100_502, flag::ACK, 0)));
        assert!(fin_wait_2_given_up(&forged_to_us).is_some());
        // 1400000151017 (smol>ours): our reset reached it first (a user
        // timeout's ABORT); then a SYN, which it resets.
        let mut ours_first = run(flag::RST);
        ours_first.insert(
            4,
            seen(57_000, Out, false, (500, 101, flag::RST | flag::ACK, 0)),
        );
        assert!(fin_wait_2_given_up(&ours_first).is_none());
        // 300230299234 (ours>freertos): a forged reset no window reaches.
        let mut far = run(flag::RST);
        let reset = (1_610_613_236, 101, flag::RST | flag::ACK, 0);
        far.insert(3, seen(4, Out, false, reset));
        assert!(fin_wait_2_given_up(&far).is_some());
    }

    #[test]
    fn a_syn_ack_of_another_syn_must_be_reset() {
        // 401440 (ours>freertos): a forged SYN two octets on opens our
        // listener; FreeRTOS-Plus-TCP goes on from the SYN,ACK of it.
        let with = |forged: u32, ack: u32, answer: u8| {
            vec![
                seen(1, In, true, (100, 0, flag::SYN, 0)),
                seen(1, In, false, (forged, 0, flag::SYN, 0)),
                seen(2, Out, true, (500, ack, flag::SYN | flag::ACK, 0)),
                seen(3, Out, false, (500, ack, flag::SYN | flag::ACK, 0)),
                seen(4, In, true, (101, 501, answer, 0)),
            ]
        };
        let run = |ack: u32, answer: u8| with(102, ack, answer);
        assert!(wrong_syn_ack(&run(103, flag::ACK)));
        assert!(
            !wrong_syn_ack(&with(100, 103, flag::ACK)),
            "control: no forged SYN has that number"
        );
        assert!(!wrong_syn_ack(&run(103, flag::RST)));
        assert!(!wrong_syn_ack(&run(101, flag::ACK)));
    }

    #[test]
    fn text_read_and_never_acknowledged_is_the_peers_fault() {
        // 1427500001275 (ours>freertos): 30 octets at 274 ms, copies at 475
        // and 877 ms, and nothing back.
        let run = |answer: Option<i64>, read: u64| {
            let mut v = vec![
                seen(1, Out, true, (100, 0, flag::SYN, 0)),
                seen(2, In, true, (500, 101, flag::SYN | flag::ACK, 0)),
                seen(274, Out, false, (101, 501, flag::ACK | flag::PSH, 30)),
                seen(475, Out, false, (101, 501, flag::ACK | flag::PSH, 30)),
                seen(877, Out, false, (101, 501, flag::ACK | flag::PSH, 30)),
            ];
            if let Some(at) = answer {
                v.push(seen(at, In, true, (501, 131, flag::ACK, 0)));
                v.sort_by_key(|x| x.at);
            }
            text_never_acknowledged(read, &v)
        };
        assert!(run(None, 30).is_some());
        assert!(run(Some(700), 30).is_none(), "control: an ACK came");
        assert!(run(None, 0).is_none(), "control: the peer never read it");
    }

    #[test]
    fn a_listener_whose_irs_came_from_another_syn_is_known() {
        // A forged SYN ten octets on opens the listener after the peer's
        // own; the peer's text is trimmed by ten.
        let run = |seq: u32, ack: u32| {
            vec![
                seen(1, In, true, (100, 0, flag::SYN, 0)),
                seen(2, Out, true, (500, 101, flag::SYN | flag::ACK, 0)),
                seen(3, Out, true, (seq, ack, flag::SYN | flag::ACK, 0)),
                seen(4, In, true, (101, seq + 1, flag::ACK, 17)),
            ]
        };
        assert!(irs_from_another_syn(&run(600, 111), 4_000));
        assert!(!irs_from_another_syn(&run(600, 101), 4_000), "control");
        assert!(
            !irs_from_another_syn(&run(600, 111), 2_000),
            "control: the later SYN,ACK came after ESTABLISHED"
        );
        // 1427000035373 (ours>smol): both answers under one number, so the
        // ACK of the first opened the connection of the second.
        assert!(!irs_from_another_syn(&run(500, 111), 4_000));
    }

    #[test]
    fn a_fin_under_an_octets_number_is_the_peers_fault() {
        // 400847 (ours>freertos): after 54,340 octets FreeRTOS-Plus-TCP
        // answers each ACK with a FIN under the number of the first one.
        let run = |fin: u32| {
            vec![
                seen(1, In, true, (101, 500, flag::ACK, 1000)),
                seen(2, In, true, (fin, 500, flag::FIN | flag::ACK, 0)),
            ]
        };
        assert!(misplaced_fin(&run(101)).is_some());
        assert!(misplaced_fin(&run(1101)).is_none());
    }

    #[test]
    fn the_text_of_a_syn_waits_for_the_handshake() {
        // 896272 (smol>linux, Fast Open): Linux's SYN carries 496 octets and
        // the ones after it none. All it hears is a FIN, so it is still in
        // SYN-SENT and may not send the text again.
        let run = |answer: u8| {
            let mut run = vec![
                seen(1, In, true, (100, 0, flag::SYN, 496)),
                seen(500, Out, false, (500, 101, answer | flag::ACK, 0)),
            ];
            run.extend([1_030, 2_060, 3_080].map(|at| seen(at, In, true, (100, 0, flag::SYN, 0))));
            run
        };
        let silent = |answer, end| never_sent_again(&run(answer), end, 10_000_000).is_some();
        assert!(!silent(flag::FIN, 60_000_000));
        // Control: a SYN,ACK of the SYN alone opens it, and the text is due.
        assert!(silent(flag::SYN, 60_000_000));
        // From then on, not from the SYN.
        assert!(!silent(flag::SYN, 10_400_000));
    }

    #[test]
    fn a_segment_lost_once_and_never_sent_again_is_the_peers_fault() {
        // 500086 and 500279 (ours>freebsd): a segment lost in overlapping
        // fragments, and FreeBSD 15.2 silent on it for 25 s and more.
        let run = |again: bool| {
            let data = (101, 500, flag::ACK, 356);
            let mut run = vec![
                seen(1, In, true, data),
                seen(190, Out, true, (500, 101, flag::FIN | flag::ACK, 0)),
                seen(190, Out, false, (500, 101, flag::FIN | flag::ACK, 0)),
                seen(191, In, true, (457, 501, flag::ACK, 0)),
            ];
            if again {
                run.push(seen(1_200, In, true, data));
            }
            run
        };
        let end = 26_000_000;
        assert!(never_sent_again(&run(false), end, 10_000_000).is_some());
        // 300210001976 (ours>freertos): the FIN lost, and never sent again.
        let fin = |times: i64| {
            let mut run = vec![seen(0, Out, false, (500, 101, flag::ACK, 0))];
            let fin = (101, 500, flag::FIN | flag::ACK, 0);
            run.extend((0..times).map(|k| seen(1 + 1_000 * k, In, true, fin)));
            never_sent_again(&run, end, 10_000_000).is_some()
        };
        assert!(fin(1));
        assert!(!fin(2), "control: sent again");
        assert!(never_sent_again(&run(true), end, 10_000_000).is_none());
        assert!(never_sent_again(&run(false), 5_000_000, 10_000_000).is_none());
        // 700142 (smol>ours): each segment lost the first time, so ours is in
        // backoff, 16 s by then.
        let mut slow = vec![
            seen(-9_000, In, true, (1, 500, flag::ACK, 100)),
            seen(-8_000, In, true, (1, 500, flag::ACK, 100)),
        ];
        slow.extend(run(false));
        assert!(never_sent_again(&slow, end, 10_000_000).is_none());
        // 300210330184 (ours>freertos): silent for longer than any timeout.
        assert!(never_sent_again(&slow, 130_000_000, 10_000_000).is_some());
        // 200003038924 (smol>ours): the ACK of the first text is lost, so
        // the peer sends that again and not yet the text after it.
        let earlier = |came: bool| {
            let mut run = vec![
                seen(0, Out, false, (500, 101, flag::ACK, 0)),
                seen(1, In, true, (101, 500, flag::ACK, 100)),
                seen(1, In, true, (201, 500, flag::ACK, 100)),
                seen(2, Out, true, (500, 201, flag::ACK, 0)),
                seen(2, Out, false, (500, 201, flag::ACK, 0)),
                seen(1_001, In, true, (101, 500, flag::ACK, 100)),
            ];
            if !came {
                run.remove(4);
            }
            run
        };
        assert!(never_sent_again(&earlier(false), end, 10_000_000).is_none());
        // Control: it came, and the text after it is never sent again.
        let mut told = earlier(true);
        told.pop();
        assert!(never_sent_again(&told, end, 10_000_000).is_some());
        // 102874 (ours>smol): a higher ACK came before it.
        told.insert(4, seen(2, Out, false, (500, 301, flag::ACK, 0)));
        assert!(never_sent_again(&told, end, 10_000_000).is_none());
    }

    #[test]
    fn an_ack_a_right_peer_may_not_read_is_held_against_none() {
        // The peer's RCV.NXT is 500 and its window 100. Two segments of it
        // are out, and the ACK of the first comes on an empty segment at
        // `seq`. Then it sends the first again and again, or nothing.
        let held = |seq: u32, again: bool| {
            let first = (101, 500, flag::ACK, 100);
            let mut run = vec![
                seen(0, Out, false, (500, 101, flag::ACK, 0)),
                seen(1, In, true, first),
                seen(1, In, true, (201, 500, flag::ACK, 100)),
                seen(2, Out, false, (seq, 201, flag::ACK, 0)),
            ];
            if again {
                run.extend([1_001, 3_001, 7_001, 15_001].map(|at| seen(at, In, true, first)));
            }
            never_sent_again(&run, 150_000_000, 10_000_000).is_some()
        };
        // Inside the window it is read, and the second segment is due.
        assert!(held(599, true));
        // Below it, at its edge, and past it (300022128561, smol>ours: smoltcp
        // had taken a forged ACK of octets it never sent): the first is due.
        for seq in [499, 600, 601] {
            assert!(!held(seq, true), "{seq}");
        }
        // Silence is a fault whether the ACK was read or not.
        for seq in [499, 599, 600, 601] {
            assert!(held(seq, false), "{seq}");
        }
    }

    #[test]
    fn a_peer_that_answers_no_copy_until_r2_is_at_fault() {
        // 128807 (ours>formal): the link loses each probe of a shut window
        // but the last.
        let run = |came_ms: i64, answer_ms: i64| {
            vec![
                seen(1_000, Out, false, (500, 101, flag::ACK, 100)),
                seen(1_500, In, true, (101, 600, flag::ACK, 0)),
                seen(2_500, Out, true, (600, 101, flag::ACK, 1)),
                seen(came_ms, Out, true, (600, 101, flag::ACK, 1)),
                seen(came_ms, Out, false, (600, 101, flag::ACK, 1)),
                seen(answer_ms, In, true, (101, 600, flag::ACK, 0)),
            ]
        };
        let closed = 185_000_000;
        assert!(last_copy_unanswered(closed, &run(125_000, 194_000)).is_some());
        // Controls: an answer, a copy that came just before the end, and an
        // end before R2.
        assert!(last_copy_unanswered(closed, &run(125_000, 125_001)).is_none());
        assert!(last_copy_unanswered(closed, &run(180_000, 194_000)).is_none());
        assert!(last_copy_unanswered(60_000_000, &run(40_000, 194_000)).is_none());
    }

    #[test]
    fn a_peer_that_never_probes_a_shut_window_is_at_fault() {
        // 2872 (ours>formal): the ACK that shuts the window comes, and the
        // one that opens it does not.
        let run = |window: u16, probe: bool| {
            let mut shut = seen(3, Out, false, (500, 201, flag::ACK, 0));
            shut.tcp.window = window;
            let mut run = vec![
                seen(2, In, true, (101, 500, flag::ACK, 100)),
                shut,
                seen(3, Out, true, (500, 201, flag::ACK, 0)),
            ];
            if probe {
                run.push(seen(1_000, In, true, (201, 500, flag::ACK, 1)));
            }
            run
        };
        let end = 300_000_000;
        assert!(window_never_probed(&[], &run(0, false), end).is_some());
        // Controls: a reset (301000001272), a probe, an open window, a run
        // that ends too soon, and a peer that asks for our address and gets no
        // answer.
        let mut refused = run(0, false);
        refused[1].tcp.flags |= flag::RST;
        assert!(window_never_probed(&[], &refused, end).is_none());
        assert!(window_never_probed(&[], &run(0, true), end).is_none());
        assert!(window_never_probed(&[], &run(100, false), end).is_none());
        assert!(window_never_probed(&[], &run(0, false), 60_000_000).is_none());
        assert!(window_never_probed(&[1_000_000], &run(0, false), end).is_none());
    }

    #[test]
    fn a_peer_that_never_sends_its_fin_is_at_fault() {
        // 740781 (ours>smol): smoltcp acknowledges our FIN and never asks the
        // link for our address again.
        let run = |ack: u32, flags: u8| {
            vec![
                seen(1, Out, true, (500, 101, flag::ACK | flag::FIN, 0)),
                seen(2, Out, false, (500, 101, flag::ACK | flag::FIN, 0)),
                seen(2, In, true, (101, ack, flags, 0)),
            ]
        };
        let end = 300_000_000;
        assert!(never_closed(0, &[], &run(501, flag::ACK), end).is_some());
        // Controls: our FIN not acknowledged, its FIN sent, a run that ends
        // too soon, and a peer that asks for our address in vain.
        assert!(never_closed(0, &[], &run(500, flag::ACK), end).is_none());
        assert!(never_closed(0, &[], &run(501, flag::ACK | flag::FIN), end).is_none());
        assert!(never_closed(0, &[], &run(501, flag::ACK), 60_000_000).is_none());
        assert!(never_closed(0, &[1_000_000], &run(501, flag::ACK), end).is_none());
        // Controls: a program that waits longer before it reads, and a FIN
        // on the number our SYN,ACK took (300017862322, smol>smol).
        assert!(never_closed(250_000_000, &[], &run(501, flag::ACK), end).is_none());
        let mut on_syn = run(501, flag::ACK);
        on_syn.insert(0, seen(0, Out, true, (500, 101, flag::SYN | flag::ACK, 0)));
        assert!(never_closed(0, &[], &on_syn, end).is_none());
    }

    #[test]
    fn a_keep_alive_unanswered_until_the_user_timeout_is_the_peers_fault() {
        // 300230378697 (ours>freertos): a user timeout of 990 ms, FreeRTOS in
        // FIN-WAIT-2, a keep-alive at 1160 ms, and the end at 2161 ms.
        let run = |before: i64, answer: Option<i64>, closed: i64, came: bool| {
            let mut all = vec![
                seen(12, In, true, (100, 501, flag::FIN | flag::ACK, 0)),
                seen(13, Out, false, (501, 101, flag::ACK, 0)),
                seen(before, In, true, (100, 501, flag::ACK, 0)),
                seen(1_160, Out, !came, (500, 101, flag::ACK, 0)),
            ];
            all.extend(answer.map(|at| seen(at, In, true, (101, 501, flag::ACK, 0))));
            super::timed_out_unanswered(&all, 990_000, closed * 1000).is_some()
        };
        assert!(run(499, None, 2_161, true));
        assert!(!run(499, Some(1_170), 2_161, true), "control: answered");
        assert!(!run(499, None, 2_161, false), "control: it never came");
        assert!(
            !run(700, None, 2_161, true),
            "control: an ACK 460 ms before may hold the next one back"
        );
        assert!(
            !run(499, None, 1_400, true),
            "control: ended before the user timeout"
        );
    }

    #[test]
    fn a_keep_alive_never_answered_is_the_peers_fault() {
        // 400564 (ours>freertos): FreeRTOS-Plus-TCP forgets a half-closed
        // connection and answers none of our keep-alives.
        let run = |number: u32| {
            let mut run = vec![
                seen(1, Out, true, (500, 101, flag::ACK, 100)),
                seen(2, In, true, (100, 600, flag::FIN | flag::ACK, 0)),
            ];
            for at in [1_000, 2_000, 3_000, 4_000, 9_000] {
                run.push(seen(at, Out, true, (number, 101, flag::ACK, 0)));
                run.push(seen(at + 1, Out, false, (number, 101, flag::ACK, 0)));
            }
            run
        };
        assert!(resent_unanswered(&run(599)).is_some());
        // A plain ACK asks for nothing.
        assert!(resent_unanswered(&run(600)).is_none());
    }

    #[test]
    fn a_connection_is_over_once_both_fins_were_acknowledged_to_their_senders() {
        // 400829 (ours>freertos): over on the wire, and FreeRTOS-Plus-TCP
        // tells its application of a reset.
        let fin = flag::FIN | flag::ACK;
        let run = |last: bool| {
            let mut run = vec![
                seen(1, Out, true, (500, 100, fin, 0)),
                seen(3, In, true, (100, 501, fin, 0)),
                seen(4, In, false, (100, 501, fin, 0)),
                seen(4, Out, true, (501, 101, flag::ACK, 0)),
            ];
            if last {
                run.push(seen(6, Out, false, (501, 101, flag::ACK, 0)));
            }
            run
        };
        assert!(both_finished(&run(true)));
        assert!(!both_finished(&run(false)));
    }

    #[test]
    #[allow(clippy::too_many_lines, reason = "the rule and each control")]
    fn a_peer_that_never_answers_for_its_address_is_at_fault() {
        use crate::dst::frames::{Checksum, Ip4, ethernet, ip_packet, udp};
        use crate::scenarios::{peer_ip, subject_ip};
        let mut s =
            crate::dst::plan::generate(1_901_177, 300, &crate::dst::plan::DrawSettings::default());
        s.conns.truncate(1);
        s.conns[0].v6 = false;
        s.chaos.loss_ppm = 0;
        let (peer, us) = (peer_ip(false), subject_ip(false));
        let v4 = |a: std::net::IpAddr| match a {
            std::net::IpAddr::V4(a) => a.octets(),
            std::net::IpAddr::V6(_) => [0; 4],
        };
        let ask = |at: i64| {
            let mut arp = vec![0xff; 6];
            arp.extend_from_slice(&[2, 0, 0, 0, 0, 1, 0x08, 0x06, 0, 1, 0x08, 0, 6, 4, 0, 1]);
            arp.extend_from_slice(&[2, 0, 0, 0, 0, 1]);
            arp.extend_from_slice(&v4(us));
            arp.extend_from_slice(&[0; 6]);
            arp.extend_from_slice(&v4(peer));
            arp.resize(60, 0);
            crate::monitor::Event {
                time_us: at,
                direction: Out,
                sent: false,
                frame: arp,
                dropped: false,
            }
        };
        let datagram = |at: i64| {
            let packet = ip_packet(
                peer,
                us,
                17,
                &udp((peer, 9), (us, 9), &[1; 8], Checksum::Right),
                Ip4::default(),
            );
            crate::monitor::Event {
                time_us: at,
                direction: In,
                sent: true,
                frame: ethernet([2, 0, 0, 0, 0, 2], [2, 0, 0, 0, 0, 1], &packet),
                dropped: false,
            }
        };
        let reply = |at: i64| crate::monitor::Event {
            time_us: at,
            direction: In,
            sent: true,
            frame: crate::wire::build_arp_reply(
                [2, 0, 0, 0, 0, 2],
                v4(peer),
                [2, 0, 0, 0, 0, 1],
                v4(us),
            ),
            dropped: false,
        };
        let outcome = |events: Vec<crate::monitor::Event>| super::Outcome {
            events,
            ..super::Outcome::default()
        };
        let asked = vec![
            ask(1_000_000),
            datagram(1_500_000),
            ask(2_000_000),
            ask(3_000_000),
        ];
        assert!(super::address_unanswered(&s, &outcome(asked.clone()), 0).is_some());
        // Controls: an answer; no other frame from the peer; asks over a
        // shorter time.
        let mut answered = asked.clone();
        answered.push(reply(3_100_000));
        assert!(super::address_unanswered(&s, &outcome(answered), 0).is_none());
        // 300230000447: answered once, and then never again.
        let mut once = vec![ask(100), reply(200)];
        once.extend(asked.clone());
        assert!(super::address_unanswered(&s, &outcome(once), 0).is_some());
        let silent = vec![ask(1_000_000), ask(2_000_000), ask(3_000_000)];
        assert!(super::address_unanswered(&s, &outcome(silent.clone()), 0).is_none());
        // A guest is up without a frame: its program answered the harness.
        let guest = super::Outcome {
            real_time: true,
            ..outcome(silent)
        };
        assert!(super::address_unanswered(&s, &guest, 0).is_some());
        // Asks the link lost reached no peer.
        let mut lost = asked;
        for e in &mut lost {
            e.sent = true;
        }
        assert!(super::address_unanswered(&s, &outcome(lost), 0).is_none());
        let quick = vec![
            ask(1_000_000),
            datagram(1_100_000),
            ask(1_500_000),
            ask(2_000_000),
        ];
        assert!(super::address_unanswered(&s, &outcome(quick), 0).is_none());
    }
}
