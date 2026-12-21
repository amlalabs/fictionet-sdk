//! Round 14: rules on what the proof gaps leave unchecked
//! (plans/proof-gaps-20261130.md), on the stack under test's side of each
//! connection, as the wire shows it.
//!
//! Each rule is the wire form of a spec definition no top theorem reaches:
//! `ReceiverSwsOk` (`receiver-sws`), `WindowKeptOk` (`window-shrunk`),
//! `SenderSwsOk` (`sender-sws`), `MssOfferedOk` (`mss-not-offered`),
//! `MssFromSmallestMtuOk` (`mss-not-from-mtu`), `NewReno.Equation2Ok` and the
//! CUBIC step rules' common bound (`cwnd-growth`), `AckPromptOk`
//! (`ack-not-prompt`). Where the wire cannot tell (the application's queue,
//! the override timer), a rule judges only what no allowed behavior
//! explains.

#![allow(
    clippy::many_single_char_names,
    reason = "sequence arithmetic: a segment t, the agreed options a, edges e"
)]

use super::judge::{Finding, Level, Who};
use super::plan::{Act, Icmp, Net, Scenario, When};
use super::world::Outcome;
use crate::link::Direction;
use crate::stack::{TcpSetting, TcpState};
use crate::wire::{self, Packet, Tcp, Transport, flag};

const fn lt(a: u32, b: u32) -> bool {
    (a.wrapping_sub(b) as i32) < 0
}

/// One TCP segment of a connection, in log order.
struct Seg {
    at: i64,
    /// Sent by the stack under test (else delivered to it).
    out: bool,
    t: Tcp,
}

/// The segments the stack under test sent on connection `i` and those
/// delivered to it, in log order.
fn conn_segments(s: &Scenario, out: &Outcome, i: usize) -> Vec<Seg> {
    let c = &s.conns[i];
    out.events
        .iter()
        .filter(|e| !super::world::of_other_ports(&e.frame, c))
        .filter_map(|e| {
            let f = wire::parse(&e.frame)?;
            let Packet::Ip(ip) = f.packet else {
                return None;
            };
            let Transport::Tcp(t) = ip.transport else {
                return None;
            };
            let sent = e.sent && e.direction == Direction::Out;
            let got = !e.sent && e.direction == Direction::In;
            let ours = (t.sport, t.dport) == (c.subject_port, c.peer_port);
            let theirs = (t.sport, t.dport) == (c.peer_port, c.subject_port);
            if (sent && ours) || (got && theirs) {
                Some(Seg {
                    at: e.time_us,
                    out: sent,
                    t,
                })
            } else {
                None
            }
        })
        .collect()
}

/// The incarnations of a connection: each starts at a SYN of the stack
/// under test with a new ISN (a TIME-WAIT reopen, a new answer).
fn incarnations(segs: &[Seg]) -> Vec<&[Seg]> {
    let mut cuts = vec![0];
    let mut isn: Option<u32> = None;
    for (k, g) in segs.iter().enumerate() {
        if g.out && g.t.has(flag::SYN) {
            if isn.is_some_and(|x| x != g.t.seq) {
                cuts.push(k);
            }
            isn = Some(g.t.seq);
        }
    }
    cuts.push(segs.len());
    cuts.windows(2).map(|w| &segs[w[0]..w[1]]).collect()
}

/// What both SYNs of an incarnation agreed.
#[derive(Default, Clone, Copy)]
struct Agreed {
    /// The stack under test's window shift, when both sent Window Scale.
    own_shift: Option<u8>,
    /// The peer's.
    peer_shift: Option<u8>,
    /// The peer's MSS option.
    peer_mss: Option<u16>,
    /// The stack under test's MSS option.
    own_mss: Option<u16>,
    /// The peer's ISN.
    peer_isn: Option<u32>,
    /// Both SYNs carried SACK-permitted.
    sack: bool,
    timestamps: bool,
}

fn agreed(segs: &[Seg]) -> Agreed {
    let own_seg = segs.iter().find(|g| g.out && g.t.has(flag::SYN));
    let own_syn_ack = segs
        .iter()
        .find(|g| g.out && g.t.has(flag::SYN) && g.t.has(flag::ACK));
    let own = own_seg.map(|g| &g.t.options);
    // Match the handshake peer SYN rather than a later forged SYN or an
    // earlier SYN-flood probe: for passive open, the SYN whose SEQ + 1 our
    // SYN,ACK acknowledged; for active open, the peer SYN,ACK acknowledging
    // our ISN; for simultaneous open, the peer SYN our first ACK answered.
    let peer = own_syn_ack
        .and_then(|sa| {
            segs.iter()
                .find(|g| !g.out && g.t.has(flag::SYN) && g.t.seq.wrapping_add(1) == sa.t.ack)
        })
        .or_else(|| {
            own_seg.and_then(|os| {
                segs.iter().find(|g| {
                    !g.out
                        && g.t.has(flag::SYN)
                        && g.t.has(flag::ACK)
                        && g.t.ack == os.t.seq.wrapping_add(1)
                })
            })
        })
        .or_else(|| {
            let first_ack = segs.iter().find(|g| g.out && g.t.has(flag::ACK))?;
            segs.iter().find(|g| {
                !g.out && g.t.has(flag::SYN) && g.t.seq.wrapping_add(1) == first_ack.t.ack
            })
        })
        .or_else(|| segs.iter().find(|g| !g.out && g.t.has(flag::SYN)))
        .map(|g| (&g.t.options, g.t.seq));
    let both =
        own.is_some_and(|o| o.wscale.is_some()) && peer.is_some_and(|(o, _)| o.wscale.is_some());
    Agreed {
        own_shift: own.and_then(|o| o.wscale).filter(|_| both),
        peer_shift: peer.and_then(|(o, _)| o.wscale).filter(|_| both),
        peer_mss: peer.and_then(|(o, _)| o.mss),
        own_mss: own.and_then(|o| o.mss),
        peer_isn: peer.map(|(_, isn)| isn),
        sack: own.is_some_and(|o| o.sack_permitted) && peer.is_some_and(|(o, _)| o.sack_permitted),
        timestamps: own.is_some_and(|o| o.timestamps.is_some())
            && peer.is_some_and(|(o, _)| o.timestamps.is_some()),
    }
}

fn scaled(window: u16, shift: Option<u8>) -> u32 {
    u32::from(window) << shift.unwrap_or(0).min(14)
}

/// The fixed IP header length on connection `c`.
const fn ip_header(v6: bool) -> u64 {
    if v6 { 40 } else { 20 }
}

/// RFC 9293 3.7.1's default send MSS.
const fn default_mss(v6: bool) -> u64 {
    if v6 { 1220 } else { 536 }
}

/// `Eff.snd.MSS` (RFC 9293 3.7.1: `min(SendMSS+20, MMS_S) - TCPhdrsize -
/// IPoptionsize`) for a segment with `options` octets of TCP options.
fn eff_snd_mss(mtu: u16, v6: bool, peer_mss: Option<u16>, options: usize) -> u64 {
    let send_mss = peer_mss.map_or_else(|| default_mss(v6), u64::from);
    let mms_s = u64::from(mtu) - ip_header(v6);
    (send_mss + 20)
        .min(mms_s)
        .saturating_sub(20 + options as u64)
}

/// The least `Eff.snd.MSS` the stack may hold without a Packet Too Big: an
/// IPv6 sender may start a path at the IPv6 minimum MTU, 1280.
fn eff_snd_mss_low(s: &Scenario, v6: bool, peer_mss: Option<u16>, options: usize) -> u64 {
    let mtu = if v6 { s.mtu.min(1280) } else { s.mtu };
    eff_snd_mss(mtu, v6, peer_mss, options)
}

/// Whether the path's MTU may have fallen below the device MTU on this
/// run (an MTU event or a Packet Too Big for any connection on the same
/// destination IP path, RFC 1191 5.2 / RFC 8201 5.2): the stack's
/// Eff.snd.MSS is then not the device's.
fn path_fell(s: &Scenario, out: &Outcome, i: usize) -> bool {
    let v6 = s.conns[i].v6;
    out.mtu_changes.iter().any(|(_, m)| *m < s.mtu)
        || s.events.iter().any(|e| match e.net {
            Net::Mtu(m) => m < s.mtu,
            Net::Icmp(k, _, Icmp::TooBig(_)) => s.conns.get(k).is_some_and(|o| o.v6 == v6),
            _ => false,
        })
}

/// Whether a middlebox changes the sequence or window fields the stack
/// under test sends or sees (round 11-13 extras), or may drop what is
/// delivered.
fn rewritten(s: &Scenario, i: usize) -> bool {
    let x = &s.conns[i].extra;
    x.wrap.iter().any(Option::is_some)
        || x.renege.is_some()
        || x.urgent.iter().any(Option::is_some)
        || x.ts_strip.is_some()
        || x.ts_jump.is_some()
        || x.carry
            .is_some_and(|c| !matches!(c.carry, super::plan::Carry::RouterAlert))
}

fn push(
    j: &mut Vec<Finding>,
    rule: &'static str,
    rfc: &'static str,
    level: Level,
    i: usize,
    detail: String,
) {
    if j.iter().filter(|f| f.rule == rule).count() < 3 {
        j.push(Finding {
            rule,
            rfc,
            level,
            who: Who::Subject,
            item: format!("conn {i}"),
            detail,
            first_window: None,
        });
    }
}

/// `ReceiverSwsOk` and `WindowKeptOk` on the stack under test's ACKs.
fn window_rules(s: &Scenario, i: usize, segs: &[Seg], a: Agreed, found: &mut Vec<Finding>) {
    let c = &s.conns[i];
    let gran = 1u32 << a.own_shift.unwrap_or(0).min(14);
    let buff = c.tcp.rx_bytes as u64;
    let mut prev: Option<u32> = None;
    let mut most: Option<u32> = None;
    for g in segs.iter().filter(|g| g.out) {
        let t = &g.t;
        if t.has(flag::RST) {
            return;
        }
        if t.has(flag::SYN) || !t.has(flag::ACK) {
            continue;
        }
        let e = t.ack.wrapping_add(scaled(t.window, a.own_shift));
        if let Some(e0) = prev
            && lt(e0, e)
        {
            let d = e.wrapping_sub(e0);
            let mss = eff_snd_mss_low(s, c.v6, a.peer_mss, t.options_len);
            let need = (buff / 2).min(mss);
            // The window that kept the edge where it was, and the most the
            // reduction RCV.BUFF - RCV.USER - RCV.WND can be (RCV.USER >=
            // 0): under the step, the edge stays.
            let kept = if lt(t.ack, e0) {
                e0.wrapping_sub(t.ack)
            } else {
                0
            };
            let reduction = buff.saturating_sub(u64::from(kept));
            // An edge moved by less than the scale's granularity is the
            // rounding RFC 7323 2.4 describes: the window rounded up rather
            // than retracted (18997024: a FIN taken, the edge 1 octet on).
            // A listener a SYN flood took answers with a SYN cookie, whose
            // MSS (one of a table's) may be below the peer's (19003936).
            if d >= gran && reduction + u64::from(gran - 1) < need && c.extra.syn_flood.is_none() {
                push(
                    found,
                    "receiver-sws",
                    "RFC 9293 3.8.6.2.2 (MUST-39; the receiver keeps RCV.NXT+RCV.WND fixed until the reduction reaches min(Fr * RCV.BUFF, Eff.snd.MSS))",
                    Level::Must,
                    i,
                    format!(
                        "at {} us: the right edge moved {e0} -> {e} ({d} octets) with ACK {}: the reduction RCV.BUFF {buff} - RCV.USER - {kept} is at most {reduction}, under min(RCV.BUFF/2, Eff.snd.MSS {mss}) = {need}",
                        g.at, t.ack
                    ),
                );
            }
        }
        if let Some(m) = most
            && lt(e.wrapping_add(gran - 1), m)
        {
            push(
                found,
                "window-shrunk",
                "RFC 9293 3.8.6 (SHLD-14: a receiver SHOULD NOT shrink the window), RFC 7323 2.4",
                Level::Should,
                i,
                format!(
                    "at {} us: right edge {e} (ACK {}, window {} << {}) left of {m} offered before",
                    g.at,
                    t.ack,
                    t.window,
                    a.own_shift.unwrap_or(0)
                ),
            );
        }
        prev = Some(e);
        if most.is_none_or(|m| lt(m, e)) {
            most = Some(e);
        }
    }
}

/// The times the stack under test's application wrote on connection `i`
/// by its script (µs): an action at a time, or after a state was entered.
fn write_times(s: &Scenario, out: &Outcome, i: usize) -> Vec<i64> {
    let side = &out.subject[i];
    s.conns[i]
        .actions
        .iter()
        .filter(|x| matches!(x.act, Act::Send(_)))
        .filter_map(|x| match x.when {
            When::At(t) => Some(t),
            When::OnState(st, after) => side
                .states
                .iter()
                .find(|(_, k)| *k == st)
                .map(|(t, _)| t + after),
        })
        .collect()
}

/// `SenderSwsOk` (RFC 9293 3.7.4, 3.8.6.2.1) with the Nagle algorithm on:
/// a segment of new data shorter than Eff.snd.MSS, sent while data is
/// outstanding, at the instant of an arrival or of an application write
/// (so no override timer sent it), that is not a zero-window probe and
/// not followed at that instant by more new data (so the queue held no
/// more).
#[allow(
    clippy::too_many_lines,
    reason = "the sender's view, segment by segment"
)]
fn sender_rules(
    s: &Scenario,
    out: &Outcome,
    i: usize,
    segs: &[Seg],
    a: Agreed,
    found: &mut Vec<Finding>,
) {
    let c = &s.conns[i];
    // A SYN cookie's MSS may be below the peer's (19001307).
    if !c.tcp.nagle
        || c.extra.syn_flood.is_some()
        || c.actions
            .iter()
            .any(|x| matches!(x.act, Act::Set(TcpSetting::Nagle(_))))
        || out.subject[i]
            .unsupported
            .iter()
            .any(|x| matches!(x, TcpSetting::Nagle(_)))
    {
        return;
    }
    let writes = write_times(s, out, i);
    // The sender's own Eff.snd.MSS may be less than the device's:
    // no segment it sends is larger.
    let largest = segs
        .iter()
        .filter(|g| g.out)
        .map(|g| g.t.payload.len() as u64)
        .max()
        .unwrap_or(0);
    let mut una: Option<u32> = None;
    let mut nxt: Option<u32> = None;
    let mut edge: Option<u32> = None;
    let mut last_arrival: Option<i64> = None;
    for (k, g) in segs.iter().enumerate() {
        let t = &g.t;
        if !g.out {
            if t.has(flag::ACK) && !t.has(flag::RST) {
                if una.is_none_or(|u| lt(u, t.ack)) {
                    una = Some(t.ack);
                }
                let shift = if t.has(flag::SYN) { None } else { a.peer_shift };
                edge = Some(t.ack.wrapping_add(scaled(t.window, shift)));
            }
            last_arrival = Some(g.at);
            continue;
        }
        if t.has(flag::RST) {
            return;
        }
        let len = t.payload.len() as u32;
        if t.has(flag::SYN) {
            nxt = Some(t.seq.wrapping_add(1));
            continue;
        }
        let end = t.seq.wrapping_add(len);
        let new = len > 0 && nxt == Some(t.seq);
        let outstanding = matches!((una, nxt), (Some(u), Some(n)) if lt(u, n));
        let probe = edge.is_none_or(|e| !lt(t.seq, e));
        let mss = eff_snd_mss(s.mtu, c.v6, a.peer_mss, t.options_len).min(largest);
        let clocked = last_arrival.is_some_and(|at| g.at - at <= 1000)
            || writes.iter().any(|w| (0..=1000).contains(&(g.at - w)));
        // More text, or the FIN of a CLOSE (which pushes what is queued,
        // RFC 9293 3.10.4; 19002710), right behind it at that instant.
        let more = segs[k + 1..]
            .iter()
            .take_while(|h| h.at == g.at)
            .any(|h| h.out && h.t.seq == end && (!h.t.payload.is_empty() || h.t.has(flag::FIN)));
        if new
            && outstanding
            && !probe
            && u64::from(len) < mss
            && !t.has(flag::FIN)
            && !t.has(flag::URG)
            && clocked
            && !more
        {
            push(
                found,
                "sender-sws",
                "RFC 9293 3.7.4 (SHLD-7, Nagle: with data outstanding, buffer until it is acknowledged or a full-sized segment can go), 3.8.6.2.1 (MUST-38)",
                Level::Should,
                i,
                format!(
                    "at {} us: {len} octets of new data at {} (Eff.snd.MSS {mss}) with {} octets outstanding from SND.UNA {:?}, Nagle on",
                    g.at,
                    t.seq,
                    nxt.zip(una).map_or(0, |(n, u)| n.wrapping_sub(u)),
                    una
                ),
            );
        }
        if len > 0 && nxt.is_none_or(|n| lt(n, end)) {
            nxt = Some(end);
        }
    }
}

/// `MssOfferedOk` (SHLD-5) and `MssFromSmallestMtuOk` (SHLD-6) on the
/// stack under test's SYNs.
fn mss_rules(s: &Scenario, i: usize, segs: &[Seg], found: &mut Vec<Finding>) {
    let c = &s.conns[i];
    if c.extra.mss.is_some_and(|(d, _)| d == Direction::Out) {
        return;
    }
    let want = u64::from(s.mtu) - ip_header(c.v6) - 20;
    for g in segs.iter().filter(|g| g.out && g.t.has(flag::SYN)) {
        match g.t.options.mss {
            None if want != default_mss(c.v6) => push(
                found,
                "mss-not-offered",
                "RFC 9293 3.7.1 (SHLD-5: an MSS option in every SYN when the receive MSS differs from 536 / 1220)",
                Level::Should,
                i,
                format!(
                    "at {} us: a SYN without MSS; the MTU {} gives {want}",
                    g.at, s.mtu
                ),
            ),
            Some(m) if u64::from(m) != want => push(
                found,
                "mss-not-from-mtu",
                "RFC 9293 3.7.1 (SHLD-6: the MSS SHOULD be the effective MTU less the fixed IP and TCP headers)",
                Level::Should,
                i,
                format!("at {} us: MSS {m}; the MTU {} gives {want}", g.at, s.mtu),
            ),
            _ => {}
        }
    }
}

/// RFC 5681 3.1: "During slow start, a TCP increments cwnd by at most SMSS
/// bytes for each ACK received that cumulatively acknowledges new data";
/// in congestion avoidance by less (equation 3; RFC 9438 4.4, 4.5: at most
/// half an SMSS). So before any loss is repaired, the octets outstanding
/// are at most the initial window plus one SMSS per ACK of new data and
/// per duplicate ACK (RFC 3042 limited transmit, the RFC 5681 3.2
/// inflation): `NewReno.Equation2Ok`'s and the CUBIC step rules' common
/// bound.
#[allow(
    clippy::too_many_lines,
    reason = "the sender's view, segment by segment"
)]
fn cwnd_rules(s: &Scenario, i: usize, segs: &[Seg], a: Agreed, found: &mut Vec<Finding>) {
    let c = &s.conns[i];
    // The sender's SMSS is at most the peer's MSS, or the largest segment
    // it sent where a floor (Linux's 48 octets, `MIN_SND_MSS`) lifts it.
    let mut smss = a
        .peer_mss
        .map_or_else(|| default_mss(c.v6), u64::from)
        .max(crate::monitor::MIN_SND_MSS);
    let mut una: Option<u32> = None;
    let mut nxt: Option<u32> = None;
    let mut acks = 0u64;
    let mut dups = 0u64;
    let mut first_flight = 0u64;
    for g in segs {
        let t = &g.t;
        if !g.out {
            if t.has(flag::SYN) && t.has(flag::ACK) && una.is_none() {
                una = Some(t.ack);
            }
            if !t.has(flag::ACK) || t.has(flag::RST) || t.has(flag::SYN) {
                continue;
            }
            match (una, nxt) {
                (Some(u), Some(n)) if lt(u, t.ack) && !lt(n, t.ack) => {
                    una = Some(t.ack);
                    acks += 1;
                }
                (Some(u), Some(n))
                    if u == t.ack && lt(u, n) && t.payload.is_empty() && !t.has(flag::FIN) =>
                {
                    dups += 1;
                }
                (None, Some(n)) if t.ack == n => una = Some(t.ack),
                _ => {}
            }
            continue;
        }
        if t.has(flag::RST) {
            return;
        }
        if t.has(flag::SYN) {
            nxt = Some(t.seq.wrapping_add(1));
            continue;
        }
        let len = t.payload.len() as u32 + u32::from(t.has(flag::FIN));
        if len == 0 {
            continue;
        }
        let end = t.seq.wrapping_add(len);
        let data_end = t.seq.wrapping_add(t.payload.len() as u32);
        let Some(n) = nxt else { continue };
        if lt(t.seq, n) {
            // A retransmission: recovery's own rules from here on.
            return;
        }
        nxt = Some(end);
        smss = smss.max(t.payload.len() as u64);
        let Some(u) = una else { continue };
        // RFC 5681 2, 3.1: FlightSize and cwnd bound data octets, not the
        // control sequence number consumed by a FIN.
        let flight = u64::from(data_end.wrapping_sub(u));
        if acks == 0 {
            first_flight = first_flight.max(flight);
            continue;
        }
        let iw = crate::monitor::initial_window_max(1, smss).max(first_flight);
        let bound = iw + smss * (acks + dups);
        if flight > bound {
            push(
                found,
                "cwnd-growth",
                "RFC 5681 3.1 (slow start: cwnd grows by at most SMSS per ACK of new data; equation 2); RFC 9438 4.4, 4.5",
                Level::Should,
                i,
                format!(
                    "at {} us: {flight} octets outstanding with no loss repaired, after {acks} ACKs of new data and {dups} duplicate ACKs: over the initial window {iw} plus SMSS {smss} each = {bound}",
                    g.at
                ),
            );
            return;
        }
    }
}

/// `AckPromptOk` (RFC 5681 4.2; RFC 9293 3.8.6.3 SHLD-19): an arrival of
/// data above a gap, one that fills a gap, or one that brings the octets
/// not yet acknowledged to 2 * RMSS is acknowledged at once (within 1 ms:
/// arrivals of one instant may be processed first, MUST-58).
/// Whether the subject is awaiting neighbor resolution around `at`: either an
/// ARP request or `ICMPv6` Neighbor Solicitation sent within `[at, at + 1000]`,
/// or an earlier request within one link round-trip whose reply has not yet
/// been delivered by `at` (for example, triggered microseconds earlier by
/// another connection when a cache entry aged out, RFC 1122 2.3.2.1,
/// RFC 4861 7.2.2).
fn neighbor_resolving(s: &Scenario, out: &Outcome, at: i64) -> bool {
    let rtt_bound = 2 * (s.chaos.delay_us + s.chaos.jitter_us + s.chaos.hold_us) + 2_000;
    let is_req = |e: &crate::monitor::Event| {
        e.sent
            && e.direction == Direction::Out
            && wire::parse(&e.frame).is_some_and(|f| match f.packet {
                Packet::Arp { op, .. } => op == 1,
                Packet::Ip(ip) => {
                    ip.src.is_ipv6() && matches!(ip.transport, Transport::Icmp { kind: 135, .. })
                }
                Packet::Other(_) => false,
            })
    };
    let is_reply = |e: &crate::monitor::Event| {
        !e.sent
            && e.direction == Direction::In
            && wire::parse(&e.frame).is_some_and(|f| match f.packet {
                Packet::Arp { op, .. } => op == 2,
                Packet::Ip(ip) => {
                    ip.src.is_ipv6() && matches!(ip.transport, Transport::Icmp { kind: 136, .. })
                }
                Packet::Other(_) => false,
            })
    };
    out.events.iter().any(|e| {
        if e.time_us >= at && e.time_us <= at + 1000 && is_req(e) {
            return true;
        }
        if e.time_us < at && at - e.time_us <= rtt_bound && is_req(e) {
            return !out
                .events
                .iter()
                .any(|r| r.time_us > e.time_us && r.time_us <= at && is_reply(r));
        }
        false
    })
}

#[allow(
    clippy::too_many_lines,
    reason = "the receiver's view, segment by segment"
)]
fn ack_rules(
    s: &Scenario,
    out: &Outcome,
    i: usize,
    segs: &[Seg],
    a: Agreed,
    found: &mut Vec<Finding>,
) {
    let c = &s.conns[i];
    let Some(isn) = a.peer_isn else { return };
    // A middlebox that rewrites this side's MSS option (round 11) leaves
    // its own receive MSS the device's.
    let rmss = if c.extra.mss.is_some_and(|(d, _)| d == Direction::Out) {
        u64::from(s.mtu) - ip_header(c.v6) - 20
    } else {
        a.own_mss.map_or_else(|| default_mss(c.v6), u64::from)
    };
    let mut rcv_nxt = isn.wrapping_add(1);
    let mut held: Vec<(u32, u32)> = Vec::new();
    let mut acked = rcv_nxt;
    let mut edge: Option<u32> = None;
    let mut established = false;
    let mut ts_recent: Option<u32> = None;
    let mut own_snd_max: Option<u32> = None;
    let mut snd_una: Option<u32> = None;
    let mut max_snd_wnd: u32 = 0;
    for (k, g) in segs.iter().enumerate() {
        let t = &g.t;
        if g.out {
            if t.has(flag::RST) {
                return;
            }
            let out_len =
                t.payload.len() as u32 + u32::from(t.has(flag::SYN)) + u32::from(t.has(flag::FIN));
            if out_len > 0 {
                let out_end = t.seq.wrapping_add(out_len);
                if own_snd_max.is_none_or(|m| lt(m, out_end)) {
                    own_snd_max = Some(out_end);
                }
            }
            if t.has(flag::ACK) {
                // A SYN,ACK's window is not scaled (RFC 7323 2.2).
                let shift = if t.has(flag::SYN) { None } else { a.own_shift };
                edge = Some(t.ack.wrapping_add(scaled(t.window, shift)));
                if a.timestamps
                    && let Some((_, echo)) = t.options.timestamps
                    && ts_recent.is_none_or(|r| lt(r, echo))
                {
                    ts_recent = Some(echo);
                }
                if !t.has(flag::SYN) {
                    established = true;
                    acked = t.ack;
                    // This side's own ACK says what it took (a probe, a
                    // segment the window here did not show).
                    if lt(rcv_nxt, t.ack) {
                        rcv_nxt = t.ack;
                        held.retain(|(_, y)| lt(rcv_nxt, *y));
                    }
                }
            }
            continue;
        }
        if t.has(flag::RST) {
            continue;
        }
        if t.has(flag::SYN) {
            if t.has(flag::ACK) {
                if snd_una.is_none_or(|u| lt(u, t.ack)) {
                    snd_una = Some(t.ack);
                }
                max_snd_wnd = max_snd_wnd.max(u32::from(t.window));
            }
            continue;
        }
        // RFC 5961 5.2: a receiver discards a segment whose ACK is below
        // SND.UNA - MAX.SND.WND or past SND.NXT and sends a challenge ACK
        // without updating reassembly state or reordering SACK blocks.
        if t.has(flag::ACK) {
            let stale_ack = (max_snd_wnd > 0
                && snd_una.is_some_and(|u| lt(t.ack, u.wrapping_sub(max_snd_wnd))))
                || own_snd_max.is_some_and(|m| lt(m, t.ack));
            if stale_ack {
                continue;
            }
            if snd_una.is_none_or(|u| lt(u, t.ack)) {
                snd_una = Some(t.ack);
            }
            max_snd_wnd = max_snd_wnd.max(scaled(t.window, a.peer_shift));
        }
        if t.payload.is_empty() {
            continue;
        }
        // RFC 7323 5.3 (PAWS): a receiver discards a segment whose TSval is
        // behind TS.Recent and replies with an ACK without reordering SACK
        // blocks or updating reassembly state.
        if a.timestamps
            && t.options
                .timestamps
                .is_some_and(|(val, _)| ts_recent.is_some_and(|r| lt(val, r)))
        {
            continue;
        }
        let Some(e) = edge else { continue };
        let start = t.seq;
        let end = t.seq.wrapping_add(t.payload.len() as u32);
        // In the window this side offered last, and not old.
        if lt(start, rcv_nxt) && !lt(rcv_nxt, end) || lt(e, end) {
            continue;
        }
        // Arrivals before this side's first ACK (with the handshake's)
        // move RCV.NXT and are not judged.
        let judged = established;
        let gap_before = !held.is_empty();
        let above = lt(rcv_nxt, start);
        if above {
            held.push((start, end));
        } else {
            rcv_nxt = end;
            held.sort_by_key(|(x, _)| x.wrapping_sub(rcv_nxt));
            loop {
                let before = rcv_nxt;
                for (x, y) in &held {
                    if !lt(rcv_nxt, *x) && lt(rcv_nxt, *y) {
                        rcv_nxt = *y;
                    }
                }
                if before == rcv_nxt {
                    break;
                }
            }
            held.retain(|(_, y)| lt(rcv_nxt, *y));
        }
        let much = u64::from(rcv_nxt.wrapping_sub(acked)) >= 2 * rmss;
        if !judged || !(gap_before || above || much) {
            continue;
        }
        let limit = if neighbor_resolving(s, out, g.at) {
            2 * (s.chaos.delay_us + s.chaos.jitter_us + s.chaos.hold_us) + 2_000
        } else {
            1000
        };
        let answered = segs[k + 1..]
            .iter()
            .take_while(|h| h.at - g.at <= limit)
            .any(|h| {
                (h.out && (h.t.has(flag::ACK) || h.t.has(flag::RST)))
                    || (!h.out && h.t.has(flag::RST))
            });
        // RFC 2018 4: the first SACK block of the ACK an out-of-order
        // arrival draws holds the arrival (MUST); a receiver that sends
        // SACK options sends them whenever permitted (SHOULD).
        // Alone at its instant: of arrivals processed together, which
        // one an ACK answers is not on the wire (19005044).
        let alone = !segs
            .iter()
            .any(|h| !h.out && h.at == g.at && !h.t.payload.is_empty() && h.t.seq != t.seq);
        if above && a.sack && alone {
            // Only an arrival whose next event is this side's ACK: with
            // other arrivals between, the ACK answers the last of them
            // (18997117).
            let reply = segs
                .get(k + 1)
                .filter(|h| h.out && h.t.has(flag::ACK) && h.at - g.at <= 1000);
            // A receiver may discard an arrival: its ACK outside [SND.UNA -
            // MAX.SND.WND, SND.NXT] (RFC 5961 5.2), its TSval
            // below TS.Recent (RFC 7323 5.3), or no room to
            // hold it (RFC 9293 3.10.7.4: SHOULD be held; a full reassembly
            // table). Discarded, it is not received and no
            // block holds it. The rule judges data this side shows it took:
            // a SACK block or a cumulative ACK of it, from this answer on,
            // before the peer sends any of those octets again. The same
            // goes for the SACK option the answer owes (SackFullOk).
            let shown_held = segs[k + 1..]
                .iter()
                .take_while(|h| {
                    let e = h.t.seq.wrapping_add(h.t.payload.len() as u32);
                    h.out || h.t.payload.is_empty() || !(lt(h.t.seq, end) && lt(start, e))
                })
                .any(|h| {
                    h.out
                        && h.t.has(flag::ACK)
                        && !h.t.has(flag::RST)
                        && (!lt(h.t.ack, end)
                            || h.t
                                .options
                                .sack
                                .iter()
                                .any(|(l, r)| !lt(start, *l) && !lt(*r, end)))
                });
            if let Some(h) = reply {
                match h.t.options.sack.first() {
                    Some((l, r)) if shown_held && (lt(start, *l) || lt(*r, end)) => push(
                        found,
                        "sack-first-block",
                        "RFC 2018 4 (the first SACK block MUST specify the contiguous block holding the segment that triggered this ACK)",
                        Level::Must,
                        i,
                        format!(
                            "at {} us: data {start}..{end} above a gap; first SACK block {l}..{r}",
                            h.at
                        ),
                    ),
                    None if shown_held && !h.t.has(flag::RST) => push(
                        found,
                        "sack-missing",
                        "RFC 2018 4 (SackFullOk: a receiver that sends SACK options SHOULD send them under all permitted circumstances)",
                        Level::Should,
                        i,
                        format!(
                            "at {} us: the ACK for data {start}..{end} above a gap has no SACK option, SACK permitted both ways",
                            h.at
                        ),
                    ),
                    _ => {}
                }
            }
        }
        // The log ends within the millisecond: nothing to judge.
        let ended = segs.last().is_some_and(|h| h.at - g.at <= 1000)
            && segs[k + 1..].iter().all(|h| !h.out);
        if !answered && !ended {
            let why = if above {
                "data above a gap (an immediate duplicate ACK)"
            } else if gap_before {
                "data that fills a gap"
            } else {
                "2 * RMSS of new data unacknowledged"
            };
            push(
                found,
                "ack-not-prompt",
                "RFC 5681 4.2 (SHOULD acknowledge out-of-order data and data filling a gap immediately); RFC 9293 3.8.6.3 (SHLD-19: an ACK for every second full-sized segment)",
                Level::Should,
                i,
                format!(
                    "at {} us: {why}, octets {start}..{end}; no ACK within 1 ms",
                    g.at
                ),
            );
        }
    }
}

/// The stack under test's SYNs: `WsReplyOk` (RFC 7323 2.3), the
/// `TsOptionRecommendedOk` rule on a SYN (RFC 7323 3.2: `TSecr` zero
/// without ACK), and `EndpointConfig.Recommended` (RFC 6298 2.1: RTO 1 s
/// before an RTT sample, 2.4: never under 1 s) on a SYN sent again.
fn syn_rules(i: usize, segs: &[Seg], found: &mut Vec<Finding>) {
    let mut heard: Vec<&Tcp> = Vec::new();
    let mut first: Option<(i64, u32)> = None;
    for g in segs {
        let t = &g.t;
        if !g.out {
            if t.has(flag::SYN) && !t.has(flag::ACK) {
                heard.push(t);
            }
            if t.has(flag::SYN) || t.has(flag::RST) {
                // An answer (or a refusal) ends the SYN's series.
                first = None;
            }
            continue;
        }
        if !t.has(flag::SYN) {
            continue;
        }
        if t.has(flag::ACK) {
            // The SYN that opened this SYN-RECEIVED state: the first whose
            // SEG.SEQ + 1 is its ACK. A forged SYN carries a different SEQ and
            // still matches; a later duplicate with the same SEQ only triggers
            // retransmission of the already-negotiated SYN,ACK (RFC 7323 2.2).
            let answered = heard.iter().find(|h| h.seq.wrapping_add(1) == t.ack);
            if answered.is_some_and(|h| h.options.wscale.is_some()) && t.options.wscale.is_none() {
                push(
                    found,
                    "ws-reply",
                    "RFC 7323 2.3 (a SYN,ACK answering a SYN with Window Scale SHOULD carry one)",
                    Level::Should,
                    i,
                    format!("at {} us: SYN,ACK without Window Scale", g.at),
                );
            }
            continue;
        }
        if t.options.timestamps.is_some_and(|(_, ecr)| ecr != 0) {
            push(
                found,
                "tsecr-on-syn",
                "RFC 7323 3.2 (without ACK the sender SHOULD set TSecr to zero)",
                Level::Should,
                i,
                format!("at {} us: SYN with TSecr {:?}", g.at, t.options.timestamps),
            );
        }
        match first {
            Some((at, seq)) if seq == t.seq => {
                // A copy at the same instant is no timer's (19000029,
                // gVisor).
                if g.at > at && g.at - at < 999_000 {
                    push(
                        found,
                        "syn-rto",
                        "RFC 6298 2.1 (before an RTT sample the RTO SHOULD be 1 s), 2.4 (an RTO under 1 s SHOULD be rounded up)",
                        Level::Should,
                        i,
                        format!(
                            "SYN at {at} us sent again at {} us, {} ms later",
                            g.at,
                            (g.at - at) / 1000
                        ),
                    );
                }
                first = None;
            }
            Some(_) => first = None,
            None => first = Some((g.at, t.seq)),
        }
    }
}

/// `FastRetransmitUsedOk` (RFC 5681 3.2: "The TCP sender SHOULD use the
/// fast retransmit algorithm"): after the third duplicate ACK (RFC 5681
/// 2: no data, no SYN or FIN, the ACK and the window unchanged, data
/// outstanding), SND.UNA's segment is sent again before a retransmission
/// timer could (250 ms; RFC 8985's reordering window is a fraction of
/// the RTT).
#[allow(
    clippy::too_many_lines,
    reason = "the sender's view, segment by segment"
)]
fn fast_rules(i: usize, segs: &[Seg], sack: bool, found: &mut Vec<Finding>) {
    // With SACK, a duplicate ACK also reports octets not SACKed before
    // (RFC 6675 2, "duplicate acknowledgment"; 19000867: D-SACKs).
    let mut sacked: Option<u32> = None;
    let mut una: Option<u32> = None;
    let mut nxt: Option<u32> = None;
    let mut window: Option<u16> = None;
    let mut dups = 0u32;
    let mut due: Option<(i64, u32)> = None;
    // RFC 6582 3.2 and RFC 6675 5.1: an RTO or recovery sets RecoveryPoint to
    // HighData (SND.NXT), and a new fast recovery MUST NOT begin until HighACK
    // reaches or passes RecoveryPoint.
    let mut recover: Option<u32> = None;
    // SND.UNA's segment sent again after the first duplicate ACK, before
    // the third (RFC 6675 and RFC 8985 may repair sooner; 18997174).
    let mut early = false;
    let mut rcv_nxt: Option<u32> = None;
    for g in segs {
        let t = &g.t;
        if !g.out {
            if t.has(flag::RST) {
                return;
            }
            if t.has(flag::SYN) {
                if rcv_nxt.is_none() {
                    rcv_nxt = Some(t.seq.wrapping_add(1));
                }
                if t.has(flag::ACK) && una.is_none() {
                    una = Some(t.ack);
                    window = Some(t.window);
                }
                continue;
            }
            let in_len = t.payload.len() as u32 + u32::from(t.has(flag::FIN));
            if in_len > 0 && rcv_nxt == Some(t.seq) {
                rcv_nxt = Some(t.seq.wrapping_add(in_len));
            }
            // RFC 9293 3.10.7.4 first check: a zero-length segment with
            // SEG.SEQ < RCV.NXT is unacceptable and dropped before ACK or
            // duplicate-ACK processing.
            if in_len == 0 && rcv_nxt.is_some_and(|r| lt(t.seq, r)) {
                continue;
            }
            if !t.has(flag::ACK) {
                continue;
            }
            let fresh =
                t.options.sack.iter().any(|(l, r)| {
                    una.is_some_and(|u| lt(u, *l)) && sacked.is_none_or(|m| lt(m, *r))
                });
            for (l, r) in &t.options.sack {
                if una.is_some_and(|u| lt(u, *l)) && sacked.is_none_or(|m| lt(m, *r)) {
                    sacked = Some(*r);
                }
            }
            let pure = t.payload.is_empty() && !t.has(flag::FIN) && (!sack || fresh);
            match (una, nxt) {
                (Some(u), Some(n)) if lt(u, t.ack) && !lt(n, t.ack) => {
                    una = Some(t.ack);
                    dups = 0;
                    due = None;
                    if recover.is_some_and(|rec| !lt(t.ack, rec)) {
                        recover = None;
                    }
                }
                (Some(u), Some(n))
                    if u == t.ack
                        && lt(u, n)
                        && pure
                        && window == Some(t.window)
                        && t.window > 0 =>
                {
                    dups += 1;
                    if dups == 1 {
                        early = false;
                    }
                    let blocked = recover.is_some_and(|rec| lt(u, rec));
                    if dups == 3 && !early && !blocked {
                        due = Some((g.at, u));
                    }
                }
                (None, Some(n)) if t.ack == n => una = Some(t.ack),
                _ => {}
            }
            window = Some(t.window);
            continue;
        }
        if t.has(flag::RST) {
            return;
        }
        if t.has(flag::ACK) && rcv_nxt.is_none_or(|r| lt(r, t.ack)) {
            rcv_nxt = Some(t.ack);
        }
        if t.has(flag::SYN) {
            nxt = Some(t.seq.wrapping_add(1));
            una = None;
            recover = None;
            continue;
        }
        let len = t.payload.len() as u32 + u32::from(t.has(flag::FIN));
        if len == 0 {
            continue;
        }
        let retx = nxt.is_some_and(|n| lt(t.seq, n));
        if retx && una == Some(t.seq) && dups < 3 && due.is_none() {
            // Retransmission of SND.UNA before 3 duplicate ACKs (RTO or early
            // loss repair) sets RecoveryPoint = HighData.
            recover = nxt;
        }
        if dups > 0 && una == Some(t.seq) {
            early = true;
        }
        if let Some((at, u)) = due
            && t.seq == u
        {
            if g.at - at >= 250_000 {
                push(
                    found,
                    "no-fast-retransmit",
                    "RFC 5681 3.2 (SHOULD use fast retransmit on the third duplicate ACK)",
                    Level::Should,
                    i,
                    format!(
                        "third duplicate ACK of {u} at {at} us; {u} sent again only at {} us",
                        g.at
                    ),
                );
            }
            due = None;
            recover = nxt;
        }
        let end = t.seq.wrapping_add(len);
        if nxt.is_none_or(|n| lt(n, end)) {
            nxt = Some(end);
        }
    }
}

/// `Host.Ipv6InitialPmtu` (RFC 8201 3: "a source node initially assumes
/// that the PMTU of a path is the (known) MTU of the first hop"): on an
/// IPv6 link above 1280 octets, with no Packet Too Big and a peer MSS that
/// allows more, a sender with segments queued (two or more at one
/// instant) whose packets never exceed 1280 octets started the path at
/// the IPv6 minimum.
fn pmtu6_rules(s: &Scenario, i: usize, segs: &[Seg], a: Agreed, found: &mut Vec<Finding>) {
    let c = &s.conns[i];
    if !c.v6 || s.mtu <= 1280 || a.peer_mss.is_none_or(|m| m <= 1220) {
        return;
    }
    // A transmit buffer or peer receive window no larger than 1220 octets
    // caps every segment payload so no IPv6 packet can exceed 1280 octets.
    if c.tcp.tx_bytes <= 1220 {
        return;
    }
    let max_peer_win = segs
        .iter()
        .filter(|g| !g.out && g.t.has(flag::ACK))
        .map(|g| {
            let shift = if g.t.has(flag::SYN) {
                None
            } else {
                a.peer_shift
            };
            scaled(g.t.window, shift)
        })
        .max()
        .unwrap_or(0);
    if max_peer_win <= 1220 {
        return;
    }
    let data: Vec<&Seg> = segs
        .iter()
        .filter(|g| g.out && !g.t.payload.is_empty() && !g.t.has(flag::SYN))
        .collect();
    let burst = data.windows(2).any(|w| w[0].at == w[1].at);
    let largest = data
        .iter()
        .map(|g| 40 + 20 + g.t.options_len + g.t.payload.len())
        .max()
        .unwrap_or(0);
    if burst && data.len() >= 8 && largest <= 1280 {
        push(
            found,
            "ipv6-initial-pmtu",
            "RFC 8201 3 (a source node initially assumes the PMTU of a path is the MTU of the first hop)",
            Level::Should,
            i,
            format!(
                "{} data segments, bursts among them, none in a packet over {largest} octets; device MTU {}, peer MSS {:?}, no Packet Too Big",
                data.len(),
                s.mtu,
                a.peer_mss
            ),
        );
    }
}

/// Round 14's rules on every connection of a run that synchronized.
#[must_use]
pub fn round14_rules(s: &Scenario, out: &Outcome) -> Vec<Finding> {
    let mut found = Vec::new();
    if out.real_time {
        return found;
    }
    for i in 0..s.conns.len() {
        let Some(side) = out.subject.get(i) else {
            continue;
        };
        if !side.entered(TcpState::Established) {
            continue;
        }
        let segs = conn_segments(s, out, i);
        let fell = path_fell(s, out, i);
        let rewritten = rewritten(s, i);
        mss_rules(s, i, &segs, &mut found);
        for inc in incarnations(&segs) {
            let a = agreed(inc);
            if !rewritten && !fell {
                window_rules(s, i, inc, a, &mut found);
                sender_rules(s, out, i, inc, a, &mut found);
                pmtu6_rules(s, i, inc, a, &mut found);
            }
            if !rewritten {
                cwnd_rules(s, i, inc, a, &mut found);
                ack_rules(s, out, i, inc, a, &mut found);
                // A link that duplicates frames makes copies of an ACK
                // that no sender can tell from duplicate ACKs (19004019).
                if s.chaos.dup_ppm == 0 {
                    fast_rules(i, inc, a.sack, &mut found);
                }
            }
            // A listener a SYN flood took answers with SYN cookies, which
            // carry no Window Scale without Timestamps (RFC 4987 3.6;
            // 18997041).
            if s.conns[i].extra.syn_flood.is_none() {
                syn_rules(i, inc, &mut found);
            }
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::app::Mode;
    use crate::dst::frames;
    use crate::dst::plan::{Extra, Open, generate};
    use crate::dst::world::SubjectSide;
    use crate::scenarios::{peer_ip, subject_ip};

    /// One IPv4 connection, the stack under test connecting, MTU 1500,
    /// receive buffer 64,000, nothing else drawn.
    fn plain() -> Scenario {
        let mut s = generate(8_000_001, 0, &crate::dst::plan::DrawSettings::from_env());
        s.conns.truncate(1);
        s.events.clear();
        s.udp.clear();
        s.mtu = 1500;
        s.chaos.dup_ppm = 0;
        let c = &mut s.conns[0];
        c.v6 = false;
        c.open = Open::SubjectConnects;
        c.actions.clear();
        c.strip = None;
        c.extra = Extra::default();
        c.tcp.rx_bytes = 64_000;
        c.tcp.nagle = true;
        s
    }

    /// A segment of conn 0: sent by the stack under test (`out`) or
    /// delivered to it, with an MSS option when `mss` is given.
    #[allow(clippy::too_many_arguments, reason = "every field of a test segment")]
    fn seg(
        s: &Scenario,
        at: i64,
        out: bool,
        seq: u32,
        ack: u32,
        flags: u8,
        window: u16,
        len: usize,
        mss: Option<u16>,
    ) -> crate::monitor::Event {
        let options = mss.map_or_else(Vec::new, |m| {
            let b = m.to_be_bytes();
            vec![2, 4, b[0], b[1]]
        });
        seg_opts(s, at, out, seq, ack, flags, window, len, &options)
    }

    /// [`seg`] with raw option octets.
    #[allow(clippy::too_many_arguments, reason = "every field of a test segment")]
    fn seg_opts(
        s: &Scenario,
        at: i64,
        out: bool,
        seq: u32,
        ack: u32,
        flags: u8,
        window: u16,
        len: usize,
        options: &[u8],
    ) -> crate::monitor::Event {
        let c = &s.conns[0];
        let (src, dst, sport, dport) = if out {
            (
                subject_ip(false),
                peer_ip(false),
                c.subject_port,
                c.peer_port,
            )
        } else {
            (
                peer_ip(false),
                subject_ip(false),
                c.peer_port,
                c.subject_port,
            )
        };
        let t = frames::tcp(
            src,
            dst,
            &frames::Seg {
                sport,
                dport,
                seq,
                ack,
                flags,
                window,
                payload: vec![0; len],
                options: options.to_vec(),
            },
        );
        let p = frames::ip_packet(src, dst, 6, &t, frames::Ip4::default());
        crate::monitor::Event {
            time_us: at,
            direction: if out { Direction::Out } else { Direction::In },
            sent: out,
            frame: frames::ethernet([2; 6], [4; 6], &p),
            dropped: false,
        }
    }

    const A: u8 = flag::ACK;
    const S: u8 = flag::SYN;

    /// The handshake: ISNs 0 (ours) and 1000 (the peer's), both MSS 1460
    /// unless `own_mss` says otherwise.
    fn handshake(s: &Scenario, own_mss: Option<u16>) -> Vec<crate::monitor::Event> {
        vec![
            seg(s, 0, true, 0, 0, S, 64_000, 0, own_mss),
            seg(s, 100, false, 1000, 1, S | A, 60_000, 0, Some(1460)),
            seg(s, 100, true, 1, 1001, A, 64_000, 0, None),
        ]
    }

    fn outcome(events: Vec<crate::monitor::Event>) -> Outcome {
        let mut side = SubjectSide::default();
        side.states = vec![(0, TcpState::SynSent), (100, TcpState::Established)];
        Outcome {
            subject: vec![side],
            events,
            ..Outcome::default()
        }
    }

    fn found(s: &Scenario, events: Vec<crate::monitor::Event>) -> Vec<&'static str> {
        round14_rules(s, &outcome(events))
            .iter()
            .map(|f| f.rule)
            .collect()
    }

    #[test]
    fn a_right_edge_moved_by_less_than_min_half_buffer_and_mss_is_receiver_sws() {
        let s = plain();
        let mut ev = handshake(&s, Some(1460));
        // 100 octets in, read at once, the edge moved 100 octets.
        ev.push(seg(&s, 1000, false, 1001, 1, A, 60_000, 100, None));
        ev.push(seg(&s, 1000, true, 1, 1101, A, 64_000, 0, None));
        assert!(found(&s, ev.clone()).contains(&"receiver-sws"));
        // Control: the edge kept until a full MSS can be offered.
        let mut ok = handshake(&s, Some(1460));
        ok.push(seg(&s, 1000, false, 1001, 1, A, 60_000, 100, None));
        ok.push(seg(&s, 1000, true, 1, 1101, A, 63_900, 0, None));
        ok.push(seg(&s, 2000, false, 1101, 1, A, 60_000, 1460, None));
        ok.push(seg(&s, 2000, true, 1, 2561, A, 64_000, 0, None));
        assert!(found(&s, ok).is_empty(), "control");
        // Control (18997024): a buffer larger than the unscaled field
        // offers 65,535 octets; its edge follows each octet taken.
        let mut s = plain();
        s.conns[0].tcp.rx_bytes = 238_202;
        let mut big = handshake(&s, Some(1460));
        big.push(seg(&s, 1000, false, 1001, 1, A, 60_000, 1, None));
        big.push(seg(&s, 1000, true, 1, 1002, A, 65_535, 0, None));
        big.push(seg(&s, 2000, false, 1002, 1, A, 60_000, 1, None));
        big.push(seg(&s, 2000, true, 1, 1003, A, 65_535, 0, None));
        assert!(found(&s, big).is_empty(), "control: the field's cap");
    }

    #[test]
    fn a_right_edge_moved_left_is_a_shrunk_window() {
        let s = plain();
        let mut ev = handshake(&s, Some(1460));
        ev.push(seg(&s, 1000, false, 1001, 1, A, 60_000, 1460, None));
        ev.push(seg(&s, 1000, true, 1, 2461, A, 10_000, 0, None));
        assert!(found(&s, ev).contains(&"window-shrunk"));
    }

    #[test]
    fn a_small_segment_with_data_outstanding_and_nagle_on_is_sender_sws() {
        let mut s = plain();
        s.conns[0].peer.mode = Mode::Sink;
        let mut ev = handshake(&s, Some(1460));
        ev.push(seg(&s, 200, true, 1, 1001, A, 64_000, 1460, None));
        ev.push(seg(&s, 200, true, 1461, 1001, A, 64_000, 1460, None));
        // An ACK of the first segment; the second still outstanding.
        ev.push(seg(&s, 5000, false, 1001, 1461, A, 60_000, 0, None));
        ev.push(seg(&s, 5000, true, 2921, 1001, A, 64_000, 10, None));
        assert!(found(&s, ev.clone()).contains(&"sender-sws"));
        // Control: Nagle off.
        s.conns[0].tcp.nagle = false;
        assert!(!found(&s, ev).contains(&"sender-sws"), "Nagle off");
        // Control: everything acknowledged first.
        s.conns[0].tcp.nagle = true;
        let mut ok = handshake(&s, Some(1460));
        ok.push(seg(&s, 200, true, 1, 1001, A, 64_000, 1460, None));
        ok.push(seg(&s, 5000, false, 1001, 1461, A, 60_000, 0, None));
        ok.push(seg(&s, 5000, true, 1461, 1001, A, 64_000, 10, None));
        assert!(
            !found(&s, ok).contains(&"sender-sws"),
            "nothing outstanding"
        );
    }

    #[test]
    fn a_syn_without_the_mss_its_mtu_gives_breaks_shld_5_or_shld_6() {
        let s = plain();
        assert!(found(&s, handshake(&s, None)).contains(&"mss-not-offered"));
        assert!(found(&s, handshake(&s, Some(1400))).contains(&"mss-not-from-mtu"));
        assert!(found(&s, handshake(&s, Some(1460))).is_empty(), "control");
    }

    #[test]
    fn more_outstanding_than_one_smss_per_ack_allows_is_cwnd_growth() {
        let s = plain();
        let send = |ev: &mut Vec<crate::monitor::Event>, at, from: u32, n: u32| {
            for k in 0..n {
                ev.push(seg(
                    &s,
                    at,
                    true,
                    from + k * 1460,
                    1001,
                    A,
                    64_000,
                    1460,
                    None,
                ));
            }
        };
        // IW 3 * 1460 (SMSS 1460, RFC 5681 3.1), one ACK: at most 4 more
        // segments' worth outstanding, 5 * 1460 in all.
        let mut ev = handshake(&s, Some(1460));
        send(&mut ev, 200, 1, 3);
        ev.push(seg(&s, 5000, false, 1001, 1461, A, 60_000, 0, None));
        let mut ok = ev.clone();
        send(&mut ok, 5000, 1 + 3 * 1460, 2);
        assert!(found(&s, ok).is_empty(), "control: 4 * 1460 outstanding");
        send(&mut ev, 5000, 1 + 3 * 1460, 5);
        assert!(found(&s, ev).contains(&"cwnd-growth"));
    }

    #[test]
    fn data_above_a_gap_not_acknowledged_at_once_is_ack_not_prompt() {
        let s = plain();
        let mut ev = handshake(&s, Some(1460));
        ev.push(seg(&s, 1000, false, 2461, 1, A, 60_000, 1460, None));
        let mut ok = ev.clone();
        ev.push(seg(&s, 41_000, true, 1, 1001, A, 64_000, 0, None));
        assert!(found(&s, ev).contains(&"ack-not-prompt"));
        ok.push(seg(&s, 1000, true, 1, 1001, A, 64_000, 0, None));
        ok.push(seg(&s, 41_000, true, 1, 1001, A, 64_000, 0, None));
        assert!(!found(&s, ok).contains(&"ack-not-prompt"), "control");
    }

    #[test]
    fn a_syn_ack_without_window_scale_a_syn_resent_early_and_a_syn_tsecr_are_found() {
        let s = plain();
        // MSS 1460 and Window Scale 7 / MSS 1460 alone.
        let ws = vec![2, 4, 5, 0xb4, 3, 3, 7, 1];
        let no_ws = vec![2, 4, 5, 0xb4];
        let passive = |reply: &[u8]| {
            vec![
                seg_opts(&s, 0, false, 1000, 0, S, 60_000, 0, &ws),
                seg_opts(&s, 10, true, 0, 1001, S | A, 64_000, 0, reply),
            ]
        };
        assert!(found(&s, passive(&no_ws)).contains(&"ws-reply"));
        // Control (19000408): a SYN,ACK answering another SYN, one without
        // Window Scale (forged), after the peer's own.
        let mut other = passive(&ws);
        other.push(seg(&s, 20, false, 1002, 0, S, 60_000, 0, Some(1460)));
        other.push(seg_opts(&s, 25, false, 1000, 0, S, 60_000, 0, &ws));
        other.push(seg_opts(&s, 30, true, 5000, 1003, S | A, 64_000, 0, &no_ws));
        assert!(
            !found(&s, other).contains(&"ws-reply"),
            "control: another SYN's answer"
        );
        assert!(!found(&s, passive(&ws)).contains(&"ws-reply"), "control");
        let resent = |gap: i64| {
            vec![
                seg(&s, 0, true, 0, 0, S, 64_000, 0, Some(1460)),
                seg(&s, gap, true, 0, 0, S, 64_000, 0, Some(1460)),
            ]
        };
        assert!(found(&s, resent(200_000)).contains(&"syn-rto"));
        assert!(
            !found(&s, resent(0)).contains(&"syn-rto"),
            "control: one instant"
        );
        assert!(
            !found(&s, resent(1_000_000)).contains(&"syn-rto"),
            "control"
        );
        // MSS 1460, NOP, NOP, TSopt 5 / 9.
        let ts = vec![2, 4, 5, 0xb4, 1, 1, 8, 10, 0, 0, 0, 5, 0, 0, 0, 9];
        let syn = vec![seg_opts(&s, 0, true, 0, 0, S, 64_000, 0, &ts)];
        assert!(found(&s, syn).contains(&"tsecr-on-syn"));
    }

    #[test]
    fn a_third_duplicate_ack_left_to_the_timer_is_no_fast_retransmit() {
        let s = plain();
        let mut ev = handshake(&s, Some(1460));
        for k in 0..5u32 {
            ev.push(seg(
                &s,
                200,
                true,
                1 + k * 1460,
                1001,
                A,
                64_000,
                1460,
                None,
            ));
        }
        for at in [5000, 5001, 5002] {
            ev.push(seg(&s, at, false, 1001, 1, A, 60_000, 0, None));
        }
        let mut ok = ev.clone();
        ev.push(seg(&s, 1_200_000, true, 1, 1001, A, 64_000, 1460, None));
        assert!(found(&s, ev).contains(&"no-fast-retransmit"));
        ok.push(seg(&s, 5002, true, 1, 1001, A, 64_000, 1460, None));
        assert!(!found(&s, ok).contains(&"no-fast-retransmit"), "control");
    }

    #[test]
    fn a_dup_ack_whose_first_sack_block_misses_the_arrival_is_found() {
        let s = plain();
        // SACK-permitted both ways.
        let sp = vec![2, 4, 5, 0xb4, 4, 2, 1, 1];
        let mut ev = vec![
            seg_opts(&s, 0, true, 0, 0, S, 64_000, 0, &sp),
            seg_opts(&s, 100, false, 1000, 1, S | A, 60_000, 0, &sp),
            seg(&s, 100, true, 1, 1001, A, 64_000, 0, None),
            seg(&s, 1000, false, 2461, 1, A, 60_000, 1460, None),
        ];
        let block = |l: u32, r: u32| {
            let mut o = vec![1, 1, 5, 10];
            o.extend_from_slice(&l.to_be_bytes());
            o.extend_from_slice(&r.to_be_bytes());
            o
        };
        let mut ok = ev.clone();
        ev.push(seg_opts(
            &s,
            1000,
            true,
            1,
            1001,
            A,
            64_000,
            0,
            &block(5000, 6000),
        ));
        // A later ACK shows the arrival held.
        ev.push(seg_opts(
            &s,
            1500,
            true,
            1,
            1001,
            A,
            64_000,
            0,
            &block(2461, 3921),
        ));
        assert!(found(&s, ev.clone()).contains(&"sack-first-block"));
        // Without that ACK, and the peer sending the octets again, the
        // arrival may have been refused (RFC 9293 3.10.7.4: SHOULD be held).
        ev.pop();
        ev.push(seg(&s, 1500, false, 2461, 1, A, 60_000, 1460, None));
        assert!(
            !found(&s, ev).contains(&"sack-first-block"),
            "a refused arrival"
        );
        ok.push(seg_opts(
            &s,
            1000,
            true,
            1,
            1001,
            A,
            64_000,
            0,
            &block(2461, 3921),
        ));
        assert!(found(&s, ok).is_empty(), "control");
    }

    /// Data above a gap whose ACK is below SND.UNA -
    /// MAX.SND.WND may be discarded (RFC 5961 5.2, RFC 9293 3.10.7.4
    /// fifth check); a receiver that discards it holds no block with it,
    /// and the ACK it sends back owes no SACK block for it (RFC 2018 4:
    /// the block holds data received).
    #[test]
    #[allow(
        clippy::too_many_lines,
        reason = "the flight that moves SND.UNA, a held run, the old ACK and its control"
    )]
    fn data_discarded_for_an_old_ack_owes_no_first_sack_block() {
        let s = plain();
        let sp = vec![2, 4, 5, 0xb4, 4, 2, 1, 1];
        let block = |l: u32, r: u32| {
            let mut o = vec![1, 1, 5, 10];
            o.extend_from_slice(&l.to_be_bytes());
            o.extend_from_slice(&r.to_be_bytes());
            o
        };
        // The peer offers 100 octets: MAX.SND.WND 100. The subject sends
        // 300 and the peer acknowledges them: SND.UNA 301, so an ACK below
        // 201 is out of range.
        let mut ev = vec![
            seg_opts(&s, 0, true, 0, 0, S, 64_000, 0, &sp),
            seg_opts(&s, 100, false, 1000, 1, S | A, 100, 0, &sp),
            seg(&s, 100, true, 1, 1001, A, 64_000, 0, None),
        ];
        for k in 0..3u32 {
            ev.push(seg(&s, 200, true, 1 + k * 100, 1001, A, 64_000, 100, None));
        }
        ev.push(seg(&s, 300, false, 1001, 301, A, 100, 0, None));
        // Data above a gap with a good ACK: held, reported first.
        ev.push(seg(&s, 1000, false, 3921, 301, A, 100, 1460, None));
        ev.push(seg_opts(
            &s,
            1000,
            true,
            301,
            1001,
            A,
            64_000,
            0,
            &block(3921, 5381),
        ));
        let mut control = ev.clone();
        // Data next to it with ACK 1: discarded, the first block unchanged.
        ev.push(seg(&s, 2000, false, 2461, 1, A, 100, 1460, None));
        ev.push(seg_opts(
            &s,
            2000,
            true,
            301,
            1001,
            A,
            64_000,
            0,
            &block(3921, 5381),
        ));
        assert!(
            !found(&s, ev).contains(&"sack-first-block"),
            "an arrival RFC 5961 5.2 lets the receiver discard"
        );
        // Control: the same arrival with ACK 301 is taken, and the same
        // answer misses it.
        control.push(seg(&s, 2000, false, 2461, 301, A, 100, 1460, None));
        control.push(seg_opts(
            &s,
            2000,
            true,
            301,
            1001,
            A,
            64_000,
            0,
            &block(3921, 5381),
        ));
        control.push(seg_opts(
            &s,
            2500,
            true,
            301,
            1001,
            A,
            64_000,
            0,
            &block(2461, 5381),
        ));
        assert!(found(&s, control).contains(&"sack-first-block"), "control");
    }

    /// Data above a gap with a `TSval` below the
    /// `TSecr` this side last sent fails PAWS (RFC 7323 5.3: `TS.Recent` is
    /// at least that echo) and is discarded; the ACK sent back owes no SACK
    /// block for it.
    #[test]
    #[allow(
        clippy::too_many_lines,
        reason = "the handshake with Timestamps, a held run, PAWS and its control"
    )]
    fn data_discarded_by_paws_owes_no_first_sack_block() {
        let s = plain();
        // Timestamps `val`/`echo`, and a SACK block.
        let opts = |val: u32, echo: u32, syn: bool, sack: Option<(u32, u32)>| {
            let mut o = if syn {
                vec![2, 4, 5, 0xb4, 4, 2]
            } else {
                vec![1, 1]
            };
            o.extend_from_slice(&[8, 10]);
            o.extend_from_slice(&val.to_be_bytes());
            o.extend_from_slice(&echo.to_be_bytes());
            if let Some((l, r)) = sack {
                o.extend_from_slice(&[1, 1, 5, 10]);
                o.extend_from_slice(&l.to_be_bytes());
                o.extend_from_slice(&r.to_be_bytes());
            }
            o
        };
        // 1460 octets from the peer at `seq`, with TSval `val`.
        let data = |at: i64, seq: u32, val: u32| {
            seg_opts(
                &s,
                at,
                false,
                seq,
                1,
                A,
                60_000,
                1460,
                &opts(val, 6, false, None),
            )
        };
        // This side's ACK, echoing `echo`, with one SACK block.
        let ack = |at: i64, ack: u32, val: u32, echo: u32, sack: (u32, u32)| {
            seg_opts(
                &s,
                at,
                true,
                1,
                ack,
                A,
                64_000,
                0,
                &opts(val, echo, false, Some(sack)),
            )
        };
        let mut ev = vec![
            seg_opts(&s, 0, true, 0, 0, S, 64_000, 0, &opts(5, 0, true, None)),
            seg_opts(
                &s,
                100,
                false,
                1000,
                1,
                S | A,
                60_000,
                0,
                &opts(100, 5, true, None),
            ),
            seg_opts(
                &s,
                100,
                true,
                1,
                1001,
                A,
                64_000,
                0,
                &opts(6, 100, false, None),
            ),
            // Data above a gap: held, reported first.
            data(1000, 3921, 200),
            ack(1000, 1001, 7, 100, (3921, 5381)),
            // In order: TS.Recent 300, echoed.
            data(2000, 1001, 300),
            ack(2000, 2461, 8, 300, (3921, 5381)),
        ];
        let mut control = ev.clone();
        // Next to the run with TSval 250 < 300: discarded by PAWS.
        ev.push(data(3000, 5381, 250));
        ev.push(ack(3000, 2461, 9, 300, (3921, 5381)));
        assert!(
            !found(&s, ev).contains(&"sack-first-block"),
            "an arrival PAWS discards"
        );
        // Control: TSval 400 passes PAWS, the same answer misses it, and a
        // later ACK shows it held.
        control.push(data(3000, 5381, 400));
        control.push(ack(3000, 2461, 9, 400, (3921, 5381)));
        control.push(ack(3500, 2461, 10, 400, (3921, 6841)));
        assert!(found(&s, control).contains(&"sack-first-block"), "control");
    }

    #[test]
    fn ipv6_bursts_held_to_1280_octets_on_a_jumbo_link_are_found() {
        use crate::scenarios::{peer_ip, subject_ip};
        let mut s = plain();
        s.mtu = 9000;
        s.conns[0].v6 = true;
        let c = s.conns[0].clone();
        let v6 =
            |at: i64, out: bool, seq: u32, ack: u32, flags: u8, len: usize, mss: Option<u16>| {
                let (src, dst, sport, dport) = if out {
                    (subject_ip(true), peer_ip(true), c.subject_port, c.peer_port)
                } else {
                    (peer_ip(true), subject_ip(true), c.peer_port, c.subject_port)
                };
                let options = mss.map_or_else(Vec::new, |m| {
                    let b = m.to_be_bytes();
                    vec![2, 4, b[0], b[1]]
                });
                let t = frames::tcp(
                    src,
                    dst,
                    &frames::Seg {
                        sport,
                        dport,
                        seq,
                        ack,
                        flags,
                        window: 65_535,
                        payload: vec![0; len],
                        options,
                    },
                );
                let p = frames::ip_packet(src, dst, 6, &t, frames::Ip4::default());
                crate::monitor::Event {
                    time_us: at,
                    direction: if out { Direction::Out } else { Direction::In },
                    sent: out,
                    frame: frames::ethernet([2; 6], [4; 6], &p),
                    dropped: false,
                }
            };
        let run = |len: usize| {
            let mut ev = vec![
                v6(0, true, 0, 0, S, 0, Some(8940)),
                v6(100, false, 1000, 1, S | A, 0, Some(8940)),
                v6(100, true, 1, 1001, A, 0, None),
            ];
            for k in 0..8u32 {
                ev.push(v6(200, true, 1 + k * len as u32, 1001, A, len, None));
            }
            ev
        };
        assert!(found(&s, run(1220)).contains(&"ipv6-initial-pmtu"));
        assert!(
            !found(&s, run(8940)).contains(&"ipv6-initial-pmtu"),
            "control"
        );
    }

    #[test]
    fn data_taken_before_the_first_ack_moves_rcv_nxt_without_a_gap() {
        // 18997023 (ours>gvisor conn 4): a passive side got five segments
        // with the handshake's ACK, acknowledged them at once, and then an
        // in-order segment: no gap there.
        let s = plain();
        let mut ev = vec![
            seg(&s, 0, false, 1000, 0, S, 60_000, 0, Some(1460)),
            seg(&s, 10, true, 0, 1001, S | A, 64_000, 0, Some(1460)),
            seg(&s, 20, false, 1001, 1, A, 60_000, 0, None),
        ];
        for k in 0..3u32 {
            ev.push(seg(
                &s,
                20,
                false,
                1001 + k * 1460,
                1,
                A,
                60_000,
                1460,
                None,
            ));
        }
        ev.push(seg(&s, 20, true, 1, 1001 + 3 * 1460, A, 64_000, 0, None));
        ev.push(seg(&s, 30, false, 1001 + 3 * 1460, 1, A, 60_000, 100, None));
        ev.push(seg(
            &s,
            40_030,
            true,
            1,
            1101 + 3 * 1460,
            A,
            64_000,
            0,
            None,
        ));
        assert!(!found(&s, ev).contains(&"ack-not-prompt"));
    }

    #[test]
    fn an_edge_moved_by_less_than_the_scale_granularity_is_rounding() {
        // 18997024 (ours>smol): shift 2, a FIN taken; the window rounded
        // up moves the edge 1 octet rather than retract it 3.
        let s = plain();
        let syn = [2, 4, 5, 0xb4, 1, 3, 3, 2];
        let syn_ack = [2, 4, 5, 0xb4, 1, 3, 3, 0];
        let ev = vec![
            seg_opts(&s, 0, true, 0, 0, S, 64_000, 0, &syn),
            seg_opts(&s, 100, false, 1000, 1, S | A, 60_000, 0, &syn_ack),
            seg(&s, 100, true, 1, 1001, A, 16_000, 0, None),
            seg(&s, 200, false, 1001, 1, A | flag::FIN, 60_000, 0, None),
            seg(&s, 200, true, 1, 1002, A, 16_000, 0, None),
        ];
        assert!(!found(&s, ev).contains(&"receiver-sws"));
    }

    #[test]
    fn a_repair_before_the_third_duplicate_ack_is_a_fast_retransmit() {
        // 18997174 (ours>gvisor): SACK recovery resent SND.UNA's segment
        // after the second duplicate ACK; the link lost it, and the timer
        // sent it again.
        let s = plain();
        let mut ev = handshake(&s, Some(1460));
        for k in 0..5u32 {
            ev.push(seg(
                &s,
                200,
                true,
                1 + k * 1460,
                1001,
                A,
                64_000,
                1460,
                None,
            ));
        }
        ev.push(seg(&s, 5000, false, 1001, 1, A, 60_000, 0, None));
        ev.push(seg(&s, 5001, false, 1001, 1, A, 60_000, 0, None));
        ev.push(seg(&s, 5001, true, 1, 1001, A, 64_000, 1460, None));
        ev.push(seg(&s, 5002, false, 1001, 1, A, 60_000, 0, None));
        ev.push(seg(&s, 1_005_002, true, 1, 1001, A, 64_000, 1460, None));
        assert!(!found(&s, ev).contains(&"no-fast-retransmit"));
    }

    #[test]
    fn an_ack_after_two_arrivals_answers_the_last() {
        // 18997117 (ours>ours): two segments above the gap at one
        // instant; the ACK's first SACK block holds the second.
        let s = plain();
        let sp = [2, 4, 5, 0xb4, 4, 2, 1, 1];
        let mut ev = vec![
            seg_opts(&s, 0, true, 0, 0, S, 64_000, 0, &sp),
            seg_opts(&s, 100, false, 1000, 1, S | A, 60_000, 0, &sp),
            seg(&s, 100, true, 1, 1001, A, 64_000, 0, None),
            seg(&s, 1000, false, 2461, 1, A, 60_000, 1460, None),
            seg(&s, 1000, false, 5381, 1, A, 60_000, 1460, None),
        ];
        let mut o = vec![1, 1, 5, 18];
        for (l, r) in [(5381u32, 6841u32), (2461, 3921)] {
            o.extend_from_slice(&l.to_be_bytes());
            o.extend_from_slice(&r.to_be_bytes());
        }
        ev.push(seg_opts(&s, 1000, true, 1, 1001, A, 64_000, 0, &o));
        ev.push(seg_opts(&s, 1000, true, 1, 1001, A, 64_000, 0, &o));
        assert!(!found(&s, ev).contains(&"sack-first-block"));
    }

    #[test]
    fn link_copies_of_an_ack_are_no_duplicate_acks() {
        // 19004019 (ours>ours): a reordering link delivered two copies of
        // an ACK after the segment it preceded; with the next ACK they
        // read as three duplicates.
        let mut s = plain();
        s.chaos.dup_ppm = 400_000;
        let mut ev = handshake(&s, Some(1460));
        ev.push(seg(&s, 200, true, 1, 1001, A, 64_000, 1460, None));
        ev.push(seg(&s, 300, false, 1001, 1461, A, 60_000, 0, None));
        ev.push(seg(&s, 300, true, 1461, 1001, A, 64_000, 1460, None));
        ev.push(seg(&s, 400, false, 1001, 1461, A, 60_000, 0, None));
        ev.push(seg(&s, 401, false, 1001, 1461, A, 60_000, 0, None));
        ev.push(seg(&s, 402, false, 1001, 1461, A, 60_000, 0, None));
        ev.push(seg(&s, 1_000_300, true, 1461, 1001, A, 64_000, 1460, None));
        assert!(!found(&s, ev).contains(&"no-fast-retransmit"));
    }

    #[test]
    fn with_sack_a_duplicate_ack_reports_new_sack_octets() {
        // 19000867 (ours>smol): SACK agreed; the "duplicate" ACKs carried
        // a D-SACK or nothing new, so RFC 6675 counts none of them.
        let s = plain();
        let sp = [2, 4, 5, 0xb4, 4, 2, 1, 1];
        let mut ev = vec![
            seg_opts(&s, 0, true, 0, 0, S, 64_000, 0, &sp),
            seg_opts(&s, 100, false, 1000, 1, S | A, 60_000, 0, &sp),
            seg(&s, 100, true, 1, 1001, A, 64_000, 0, None),
        ];
        for k in 0..2u32 {
            ev.push(seg(
                &s,
                200,
                true,
                1 + k * 1460,
                1001,
                A,
                64_000,
                1460,
                None,
            ));
        }
        let mut dsack = vec![1, 1, 5, 10];
        dsack.extend_from_slice(&0u32.to_be_bytes());
        dsack.extend_from_slice(&1u32.to_be_bytes());
        for at in [5000, 5001, 5002] {
            ev.push(seg_opts(&s, at, false, 1001, 1, A, 60_000, 0, &dsack));
        }
        ev.push(seg(&s, 1_005_002, true, 1, 1001, A, 64_000, 1460, None));
        assert!(!found(&s, ev).contains(&"no-fast-retransmit"));
    }

    /// An ACK without a SACK option for data above a
    /// gap is owed one only for data this side took; data it discarded
    /// (here, the peer sends it again before any ACK covers it) may leave
    /// nothing held to report.
    #[test]
    fn an_ack_without_sack_for_data_discarded_is_no_sack_missing() {
        let s = plain();
        let sp = vec![2, 4, 5, 0xb4, 4, 2, 1, 1];
        let mut ev = vec![
            seg_opts(&s, 0, true, 0, 0, S, 64_000, 0, &sp),
            seg_opts(&s, 100, false, 1000, 1, S | A, 60_000, 0, &sp),
            seg(&s, 100, true, 1, 1001, A, 64_000, 0, None),
            seg(&s, 1000, false, 2461, 1, A, 60_000, 1460, None),
            seg(&s, 1000, true, 1, 1001, A, 64_000, 0, None),
        ];
        let mut held = ev.clone();
        ev.push(seg(&s, 2000, false, 2461, 1, A, 60_000, 1460, None));
        assert!(
            !found(&s, ev).contains(&"sack-missing"),
            "an arrival discarded"
        );
        // Control: the gap filled, the cumulative ACK covers the arrival.
        held.push(seg(&s, 2000, false, 1001, 1, A, 60_000, 1460, None));
        held.push(seg(&s, 2000, true, 1, 3921, A, 64_000, 0, None));
        assert!(found(&s, held).contains(&"sack-missing"), "control");
    }

    #[test]
    fn an_ack_says_what_this_side_took() {
        // 19004424 (ours>smol): a tiny window; data this rule's window did
        // not show was taken, and the next segment is in order.
        let mut s = plain();
        s.conns[0].tcp.rx_bytes = 114;
        let sp = [2, 4, 5, 0xb4, 4, 2, 1, 1];
        let ev = vec![
            seg_opts(&s, 0, true, 0, 0, S, 114, 0, &sp),
            seg_opts(&s, 100, false, 1000, 1, S | A, 60_000, 0, &sp),
            seg(&s, 100, true, 1, 1001, A, 0, 0, None),
            seg(&s, 200, false, 1001, 1, A, 60_000, 114, None),
            seg(&s, 200, true, 1, 1115, A, 114, 0, None),
            seg(&s, 300, false, 1115, 1, A, 60_000, 114, None),
            seg(&s, 300, true, 1, 1229, A, 114, 0, None),
        ];
        let f = found(&s, ev);
        assert!(
            !f.contains(&"sack-missing") && !f.contains(&"ack-not-prompt"),
            "{f:?}"
        );
    }

    #[test]
    fn the_short_rest_a_close_pushes_is_no_sender_sws() {
        // 19002710 (ours>gvisor conn 33): the last 293 octets of the
        // stream and the CLOSE's FIN at one instant, data outstanding.
        let s = plain();
        let mut ev = handshake(&s, Some(1460));
        ev.push(seg(&s, 200, true, 1, 1001, A, 64_000, 1460, None));
        ev.push(seg(&s, 200, true, 1461, 1001, A, 64_000, 1460, None));
        ev.push(seg(&s, 5000, false, 1001, 1461, A, 60_000, 0, None));
        ev.push(seg(&s, 5000, true, 2921, 1001, A, 64_000, 293, None));
        let mut ok = ev.clone();
        ok.push(seg(
            &s,
            5000,
            true,
            3214,
            1001,
            A | flag::FIN,
            64_000,
            0,
            None,
        ));
        assert!(
            !found(&s, ok).contains(&"sender-sws"),
            "control: the FIN follows"
        );
        assert!(found(&s, ev).contains(&"sender-sws"));
    }

    #[test]
    fn prompt_rst_after_timeout_is_not_late_ack() {
        let s = plain();
        let mut ev = handshake(&s, Some(1460));
        // Out-of-order segment arrives after user timeout closed the row;
        // stack answers immediately with a bare RST (RFC 9293 3.10.7.1).
        ev.push(seg(&s, 200, false, 2461, 1, A, 60_000, 1460, None));
        ev.push(seg(&s, 200, true, 1, 0, flag::RST, 0, 0, None));
        let f = found(&s, ev);
        assert!(!f.contains(&"ack-not-prompt"), "{f:?}");
    }

    #[test]
    fn arp_resolution_after_idle_is_not_late_ack() {
        let mut s = plain();
        s.chaos.delay_us = 504;
        let mut ev = handshake(&s, Some(1460));
        // Out-of-order segment arrives at 60 s; ARP cache aged out, so subject
        // sends an ARP request immediately and emits the dup-ACK one RTT later.
        ev.push(seg(&s, 60_000_000, false, 2461, 1, A, 60_000, 1460, None));
        let arp_frame = {
            let mut f = vec![0u8; 42];
            f[0..6].copy_from_slice(&[0xff; 6]);
            f[6..12].copy_from_slice(&[2, 0, 0, 0, 0, 1]);
            f[12..14].copy_from_slice(&0x0806u16.to_be_bytes());
            f[14..16].copy_from_slice(&1u16.to_be_bytes());
            f[16..18].copy_from_slice(&0x0800u16.to_be_bytes());
            f[18] = 6;
            f[19] = 4;
            f[20..22].copy_from_slice(&1u16.to_be_bytes());
            f[22..28].copy_from_slice(&[2, 0, 0, 0, 0, 1]);
            f[28..32].copy_from_slice(&[10, 0, 0, 1]);
            f[38..42].copy_from_slice(&[10, 0, 0, 2]);
            f
        };
        let mut with_arp = ev.clone();
        with_arp.push(crate::monitor::Event {
            time_us: 60_000_000,
            direction: Direction::Out,
            sent: true,
            dropped: false,
            frame: arp_frame,
        });
        with_arp.push(seg(&s, 60_001_008, true, 1, 1001, A, 64_000, 0, None));
        assert!(
            !found(&s, with_arp).contains(&"ack-not-prompt"),
            "ARP resolution takes one RTT before the dup-ACK can go on the wire"
        );
        // Control: the same 1,008 us delay without ARP is still flagged.
        ev.push(seg(&s, 60_001_008, true, 1, 1001, A, 64_000, 0, None));
        assert!(found(&s, ev).contains(&"ack-not-prompt"));
    }

    #[test]
    fn no_fast_retransmit_after_rto_until_recovery_point_acked() {
        let s = plain();
        let mut ev = handshake(&s, Some(1460));
        // Send three segments (HighData = 4381), then RTO retransmits seq 1.
        ev.push(seg(&s, 1_000, true, 1, 1001, A, 64_000, 1460, None));
        ev.push(seg(&s, 1_000, true, 1461, 1001, A, 64_000, 1460, None));
        ev.push(seg(&s, 1_000, true, 2921, 1001, A, 64_000, 1460, None));
        ev.push(seg(&s, 1_001_000, true, 1, 1001, A, 64_000, 1460, None));
        // Partial ACK advances SND.UNA to 1461 (< RecoveryPoint 4381), then
        // three duplicate ACKs arrive; RFC 6582 3.2 / RFC 6675 5.1 forbid a new
        // fast recovery until HighACK >= 4381.
        ev.push(seg(&s, 1_002_000, false, 1001, 1461, A, 60_000, 0, None));
        ev.push(seg(&s, 1_003_000, false, 1001, 1461, A, 60_000, 0, None));
        ev.push(seg(&s, 1_004_000, false, 1001, 1461, A, 60_000, 0, None));
        ev.push(seg(&s, 1_005_000, false, 1001, 1461, A, 60_000, 0, None));
        ev.push(seg(&s, 2_505_000, true, 1461, 1001, A, 64_000, 1460, None));
        assert!(
            !found(&s, ev.clone()).contains(&"no-fast-retransmit"),
            "must not demand fast retransmit while HighACK < RecoveryPoint"
        );
        // Control: once HighACK reaches RecoveryPoint (4381) and new data is
        // sent, three duplicate ACKs without a prompt resend are still flagged.
        ev.push(seg(&s, 2_506_000, false, 1001, 4381, A, 60_000, 0, None));
        ev.push(seg(&s, 2_507_000, true, 4381, 1001, A, 64_000, 1460, None));
        ev.push(seg(&s, 2_508_000, false, 1001, 4381, A, 60_000, 0, None));
        ev.push(seg(&s, 2_509_000, false, 1001, 4381, A, 60_000, 0, None));
        ev.push(seg(&s, 2_510_000, false, 1001, 4381, A, 60_000, 0, None));
        ev.push(seg(&s, 3_510_000, true, 4381, 1001, A, 64_000, 1460, None));
        assert!(found(&s, ev).contains(&"no-fast-retransmit"));
    }

    #[test]
    fn small_tx_buffer_is_not_ipv6_initial_pmtu() {
        let build = |tx_bytes: usize| {
            let mut s = plain();
            s.mtu = 1500;
            s.conns[0].v6 = true;
            s.conns[0].tcp.tx_bytes = tx_bytes;
            let mut ev = handshake(&s, Some(1440));
            let mut seq = 1u32;
            for k in 0..8 {
                let at = 200 + (k / 2) * 1000;
                ev.push(seg(&s, at, true, seq, 1001, A, 64_000, 1000, None));
                seq = seq.wrapping_add(1000);
            }
            found(&s, ev)
        };
        assert!(
            !build(1021).contains(&"ipv6-initial-pmtu"),
            "tx_bytes <= 1220 caps segment size below 1280"
        );
        assert!(
            build(65535).contains(&"ipv6-initial-pmtu"),
            "control: large tx_bytes sending <=1280 B bursts still flags"
        );
    }

    #[test]
    fn retransmitted_syn_ack_follows_first_syn_options() {
        let mut s = plain();
        s.conns[0].open = Open::SubjectListens;
        // Peer's first SYN has no Window Scale (stripped by middlebox); subject
        // opens SYN-RECEIVED without Window Scale. A later duplicate SYN with
        // the same sequence number carrying Window Scale only triggers a resend
        // of the already-negotiated SYN,ACK without Window Scale.
        let ws = [2, 4, 5, 180, 1, 3, 3, 0];
        let mut ev = vec![
            seg(&s, 10, false, 1000, 0, S, 7517, 0, Some(1460)),
            seg(&s, 20, true, 500, 1001, S | A, 16, 0, Some(1460)),
            seg_opts(&s, 30, false, 1000, 0, S, 7517, 0, &ws),
            seg(&s, 40, true, 500, 1001, S | A, 16, 0, Some(1460)),
            seg(&s, 50, false, 1001, 501, A, 7517, 0, None),
        ];
        assert!(
            !found(&s, ev).contains(&"ws-reply"),
            "retransmitted SYN,ACK keeps the options negotiated on the first SYN"
        );
        // Control: when the first SYN carried Window Scale, answering without
        // Window Scale is still flagged.
        ev = vec![
            seg_opts(&s, 10, false, 1000, 0, S, 7517, 0, &ws),
            seg(&s, 20, true, 500, 1001, S | A, 16, 0, Some(1460)),
            seg(&s, 50, false, 1001, 501, A, 7517, 0, None),
        ];
        assert!(found(&s, ev).contains(&"ws-reply"));
    }

    #[test]
    fn packet_too_big_on_sibling_same_family_conn_lowers_path_mtu() {
        let build = |sibling_v6: bool| {
            let mut s = plain();
            let mut second = s.conns[0].clone();
            second.subject_port += 2;
            second.peer_port += 2;
            second.v6 = sibling_v6;
            s.conns.push(second);
            s.conns[0].tcp.rx_bytes = 214_364;
            s.events.push(super::super::plan::Event {
                at: 500,
                net: Net::Icmp(1, Direction::Out, Icmp::TooBig(576)),
            });
            let mut ev = handshake(&s, Some(1460));
            // One full 1210 B segment establishes `largest = 1210`, then after
            // PTB(576) on conn 1 reduces the path MSS to 536 B, conn 0 sends
            // two 536 B segments back-to-back and advances its receive edge by
            // 1052 B (>= 536, < 1460).
            ev.push(seg(&s, 200, true, 1, 1001, A, 53_328, 1210, None));
            ev.push(seg(&s, 300, false, 1001, 1211, A, 1210, 0, None));
            ev.push(seg(&s, 600, true, 1211, 1001, A, 53_591, 536, None));
            ev.push(seg(&s, 600, true, 1747, 1001, A, 53_591, 536, None));
            let mut out = outcome(ev);
            out.subject.push(SubjectSide::default());
            round14_rules(&s, &out)
                .into_iter()
                .map(|f| f.rule)
                .collect::<Vec<_>>()
        };
        let same_path = build(false);
        assert!(
            !same_path.contains(&"sender-sws") && !same_path.contains(&"receiver-sws"),
            "PTB on a sibling IPv4 conn lowers the shared IPv4 path MTU: {same_path:?}"
        );
        // Control: a PTB on an IPv6 sibling does not lower the IPv4 path MTU.
        let other_family = build(true);
        assert!(other_family.contains(&"sender-sws"));
    }

    #[test]
    fn forged_syn_does_not_overwrite_agreed_peer_mss() {
        let build = |peer_mss: Option<u16>| {
            let mut s = plain();
            s.conns[0].open = Open::SubjectListens;
            s.conns[0].tcp.rx_bytes = 301;
            let ev = vec![
                seg(&s, 10, false, 1000, 0, S, 65_535, 0, peer_mss),
                seg(&s, 20, true, 500, 1001, S | A, 301, 0, Some(1460)),
                seg(&s, 30, false, 1001, 501, A, 40_000, 0, None),
                // Forged in-window SYN without an MSS option arrives later.
                seg(&s, 40, false, 1200, 0, S, 1024, 0, None),
                // Receive 144 octets, then open right edge by 144 octets
                // (>= 11, < min(301/2, 536) = 150).
                seg(&s, 50, false, 1001, 501, A, 40_000, 144, None),
                seg(&s, 60, true, 501, 1145, A, 157, 0, None),
                seg(&s, 70, true, 501, 1145, A, 301, 0, None),
            ];
            found(&s, ev)
        };
        assert!(
            !build(Some(11)).contains(&"receiver-sws"),
            "forged SYN without MSS must not replace peer's negotiated MSS 11"
        );
        assert!(
            build(None).contains(&"receiver-sws"),
            "control: when the real peer SYN omitted MSS (default 536), 144 < 150 still flags"
        );
    }

    #[test]
    fn piggybacked_fin_does_not_exceed_cwnd_bound() {
        let build = |extra_data: usize, fin: bool| {
            let s = plain();
            let mut ev = vec![
                seg(&s, 0, true, 0, 0, S, 9_192, 0, Some(1460)),
                seg(&s, 10, false, 1000, 1, S | A, 11_746, 0, Some(50)),
                seg(&s, 20, true, 1, 1001, A, 9_192, 0, None),
            ];
            // Initial flight: 4 * 50 = 200 octets.
            for k in 0..4u32 {
                ev.push(seg(&s, 20, true, 1 + k * 50, 1001, A, 9_192, 50, None));
            }
            // One ACK of new data allows IW(200) + SMSS(50) = 250 data octets.
            ev.push(seg(&s, 30, false, 1001, 201, A, 11_546, 0, None));
            for k in 0..4u32 {
                ev.push(seg(&s, 40, true, 201 + k * 50, 1001, A, 9_192, 50, None));
            }
            let last_flags = if fin { A | flag::FIN } else { A };
            ev.push(seg(&s, 40, true, 401, 1001, last_flags, 9_192, 50, None));
            if extra_data > 0 {
                ev.push(seg(&s, 40, true, 451, 1001, A, 9_192, extra_data, None));
            }
            found(&s, ev)
        };
        assert!(
            !build(0, true).contains(&"cwnd-growth"),
            "250 data octets plus piggybacked FIN is within the 250-octet cwnd bound"
        );
        assert!(
            build(1, false).contains(&"cwnd-growth"),
            "control: 251 data octets still exceeds the 250-octet cwnd bound"
        );
    }

    #[test]
    fn paws_stale_duplicate_does_not_flag_sack_first_block() {
        let ts = |v: u32, e: u32| {
            let mut o = vec![8, 10];
            o.extend_from_slice(&v.to_be_bytes());
            o.extend_from_slice(&e.to_be_bytes());
            o
        };
        let sack_ts = |v: u32, e: u32, blocks: &[(u32, u32)]| {
            let mut o = ts(v, e);
            o.extend_from_slice(&[5, (2 + 8 * blocks.len()) as u8]);
            for (l, r) in blocks {
                o.extend_from_slice(&l.to_be_bytes());
                o.extend_from_slice(&r.to_be_bytes());
            }
            o
        };
        let mut syn_o = vec![4, 2];
        syn_o.extend_from_slice(&ts(100, 0));
        let mut sa_o = vec![4, 2];
        sa_o.extend_from_slice(&ts(500, 100));
        let build = |dup_ts: u32| {
            let s = plain();
            let b1 = sack_ts(110, 1300, &[(5000, 6460)]);
            let b2 = sack_ts(120, 1500, &[(2461, 3921), (5000, 6460)]);
            let b3 = sack_ts(130, 1500, &[(2461, 3921), (5000, 6460)]);
            let ev = vec![
                seg_opts(&s, 0, true, 0, 0, S, 64_000, 0, &syn_o),
                seg_opts(&s, 10, false, 1000, 1, S | A, 64_000, 0, &sa_o),
                seg_opts(&s, 20, true, 1, 1001, A, 64_000, 0, &ts(101, 500)),
                seg_opts(&s, 100, false, 5000, 1, A, 64_000, 1460, &ts(1300, 101)),
                seg_opts(&s, 110, true, 1, 1001, A, 64_000, 0, &b1),
                seg_opts(&s, 200, false, 2461, 1, A, 64_000, 1460, &ts(1500, 110)),
                seg_opts(&s, 210, true, 1, 1001, A, 64_000, 0, &b2),
                seg_opts(&s, 500, false, 5000, 1, A, 64_000, 1460, &ts(dup_ts, 110)),
                seg_opts(&s, 510, true, 1, 1001, A, 64_000, 0, &b3),
            ];
            found(&s, ev)
        };
        assert!(!build(1300).contains(&"sack-first-block"));
        assert!(build(1500).contains(&"sack-first-block"), "control");
    }

    #[test]
    fn stale_ack_duplicate_does_not_flag_sack_first_block() {
        let sack_opt = |blocks: &[(u32, u32)]| {
            let mut o = vec![5, (2 + 8 * blocks.len()) as u8];
            for (l, r) in blocks {
                o.extend_from_slice(&l.to_be_bytes());
                o.extend_from_slice(&r.to_be_bytes());
            }
            o
        };
        let build = |dup_ack: u32| {
            let s = plain();
            let sp = [4u8, 2];
            let b1 = sack_opt(&[(5000, 6460)]);
            let b2 = sack_opt(&[(2461, 3921), (5000, 6460)]);
            let ev = vec![
                seg_opts(&s, 0, true, 0, 0, S, 64_000, 0, &sp),
                seg_opts(&s, 10, false, 1000, 1, S | A, 3_556, 0, &sp),
                seg_opts(&s, 20, true, 1, 1001, A, 64_000, 0, &[]),
                seg_opts(&s, 30, true, 1, 1001, A, 64_000, 1460, &[]),
                seg_opts(&s, 30, true, 1461, 1001, A, 64_000, 1460, &[]),
                seg_opts(&s, 30, true, 2921, 1001, A, 64_000, 1460, &[]),
                seg_opts(&s, 30, true, 4381, 1001, A, 64_000, 1460, &[]),
                seg_opts(&s, 30, true, 5841, 1001, A, 64_000, 1460, &[]),
                seg_opts(&s, 40, false, 1001, 7301, A, 3_556, 0, &[]),
                seg_opts(&s, 100, false, 5000, 7301, A, 3_556, 1460, &[]),
                seg_opts(&s, 110, true, 7301, 1001, A, 64_000, 0, &b1),
                seg_opts(&s, 200, false, 2461, 7301, A, 3_556, 1460, &[]),
                seg_opts(&s, 210, true, 7301, 1001, A, 64_000, 0, &b2),
                seg_opts(&s, 500, false, 5000, dup_ack, A, 3_556, 1460, &[]),
                seg_opts(&s, 510, true, 7301, 1001, A, 64_000, 0, &b2),
            ];
            found(&s, ev)
        };
        assert!(!build(249).contains(&"sack-first-block"));
        assert!(build(7301).contains(&"sack-first-block"), "control");
    }

    #[test]
    fn reordered_old_seq_dupack_does_not_flag_no_fast_retransmit() {
        let build = |data_before_third_dup: bool| {
            let s = plain();
            let mut ev = handshake(&s, Some(1460));
            for k in 0..4u32 {
                ev.push(seg(
                    &s,
                    100,
                    true,
                    1 + k * 1460,
                    1001,
                    A,
                    64_000,
                    1460,
                    None,
                ));
            }
            ev.push(seg(&s, 200, false, 1001, 1, A, 60_000, 0, None));
            ev.push(seg(&s, 201, false, 1001, 1, A, 60_000, 0, None));
            if data_before_third_dup {
                ev.push(seg(&s, 202, false, 1001, 1, A, 60_000, 471, None));
                ev.push(seg(&s, 203, false, 1001, 1, A, 60_000, 0, None));
            } else {
                ev.push(seg(&s, 202, false, 1001, 1, A, 60_000, 0, None));
                ev.push(seg(&s, 203, false, 1001, 1, A, 60_000, 471, None));
            }
            ev.push(seg(&s, 1_000_202, true, 1, 1472, A, 64_000, 1460, None));
            found(&s, ev)
        };
        assert!(!build(true).contains(&"no-fast-retransmit"));
        assert!(build(false).contains(&"no-fast-retransmit"), "control");
    }

    #[test]
    fn in_flight_arp_request_allows_delayed_immediate_ack() {
        let arp = |at: i64, out: bool, op: u16| {
            let mut frame = vec![0u8; 42];
            frame[12] = 0x08;
            frame[13] = 0x06;
            frame[20..22].copy_from_slice(&op.to_be_bytes());
            crate::monitor::Event {
                time_us: at,
                direction: if out { Direction::Out } else { Direction::In },
                sent: out,
                frame,
                dropped: false,
            }
        };
        let build = |replied_before_data: bool| {
            let mut s = plain();
            s.chaos.delay_us = 1_259;
            let mut ev = handshake(&s, Some(1460));
            ev.push(arp(1_000, true, 1));
            if replied_before_data {
                ev.push(arp(1_002, false, 2));
            }
            ev.push(seg(&s, 1_005, false, 2_461, 1, A, 60_000, 283, None));
            if !replied_before_data {
                ev.push(arp(3_520, false, 2));
            }
            ev.push(seg(&s, 3_520, true, 1, 1001, A, 64_000, 0, None));
            found(&s, ev)
        };
        assert!(!build(false).contains(&"ack-not-prompt"));
        assert!(build(true).contains(&"ack-not-prompt"), "control");
    }

    #[test]
    fn incoming_rst_at_same_instant_is_not_ack_not_prompt() {
        let build = |with_rst: bool| {
            let s = plain();
            let mut ev = handshake(&s, Some(1460));
            ev.push(seg(&s, 100, false, 1001, 1, A, 60_000, 1460, None));
            ev.push(seg(&s, 100, false, 2461, 1, A, 60_000, 1460, None));
            if with_rst {
                ev.push(seg(&s, 100, false, 3921, 1, flag::RST | A, 60_000, 0, None));
            }
            ev.push(seg(&s, 10_000, false, 3921, 1, A, 60_000, 0, None));
            found(&s, ev)
        };
        assert!(!build(true).contains(&"ack-not-prompt"));
        assert!(build(false).contains(&"ack-not-prompt"), "control");
    }
}
