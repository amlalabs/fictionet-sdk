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
use super::plan::{Act, Icmp, Net, Scenario};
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
                // A SYN,ACK starts with the SYN it answers, delivered just
                // before it (1410000084125: a half-open row given up, the
                // peer's SYN again, a new SYN,ACK).
                let last = cuts.last().copied().unwrap_or(0);
                let answered = g.t.has(flag::ACK).then(|| {
                    (last..k).rev().find(|&j| {
                        let p = &segs[j];
                        !p.out && p.t.has(flag::SYN) && p.t.seq.wrapping_add(1) == g.t.ack
                    })
                });
                cuts.push(answered.flatten().filter(|&j| j > last).unwrap_or(k));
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
        if t.has(flag::SYN) {
            // Another handshake (a forged SYN took the listener, then the
            // peer's own): what the one before offered is void
            // (980000006596).
            (prev, most) = (None, None);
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
        .filter_map(|x| side.ran_at(x.when))
        .collect()
}

/// The full-sized segment of a sender with Eff.snd.MSS `mss` (for a
/// segment with `options` octets of options) whose peer offered at most
/// `max_window` octets: a segment is cut to half the largest window the
/// peer offered (RFC 1122 4.2.3.4: "at least a fraction Fs of the maximum
/// window can be sent", Fs 1/2), as Linux does (`tcp_bound_to_half_wnd`,
/// include/net/tcp.h: `if (tp->max_window > TCP_MSS_DEFAULT) cutoff =
/// (tp->max_window >> 1); else cutoff = tp->max_window;`, no less than 68
/// octets less the header of every segment, with the timestamps when they
/// were agreed). Options past those, as SACK blocks, take their octets
/// from the cut too (`tcp_current_mss`: `mss_now -= delta`).
fn half_window_cut(mss: u64, max_window: u64, options: usize, timestamps: bool) -> u64 {
    if max_window == 0 {
        return mss;
    }
    let cutoff = if max_window > 536 {
        max_window / 2
    } else {
        max_window
    };
    let usual = if timestamps { 12 } else { 0 };
    let extra = options.saturating_sub(usual) as u64;
    let cut = cutoff.max(68 - 20 - usual as u64);
    mss.min(cut.saturating_sub(extra))
}

/// `SenderSwsOk` (RFC 9293 3.7.4, 3.8.6.2.1) with the Nagle algorithm on:
/// a segment of new data shorter than a full-sized one (Eff.snd.MSS, cut
/// to half the largest window the peer offered), sent while an earlier
/// short segment of new data is unacknowledged (Linux's `tcp_nagle_check`
/// with Minshall's change, `tcp_minshall_check`: "after(tp->snd_sml,
/// tp->snd_una)", as the stack since next-like-linux-3 17164f3d037; RFC
/// 9293 holds it while any data is outstanding), at the instant of an arrival or of an application write
/// (so no override timer sent it), that is not a zero-window probe and
/// not followed at that instant by more new data (so the queue held no
/// more). A tail loss probe is no such segment: it is there to go while data
/// is outstanding, and takes what text there is (RFC 8985 7.3; Linux
/// `tcp_send_loss_probe` has `TCP_NAGLE_OFF`). None goes in loss recovery, a
/// timeout's included, or while a segment has been `SACKed` (RFC 8985 7.2;
/// Linux `tcp_schedule_loss_probe`): from a resend until an ACK of all sent
/// before it, and up to the last octet `SACKed`.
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
    // no segment it sends is larger, counted with its options, which a
    // full-sized segment's text leaves room for (RFC 9293 3.7.1; Linux
    // `tcp_current_mss` takes a SACK block's octets off; DST seed
    // 1422000007639, 355 octets and 12 of SACK where 367 went without).
    let largest = segs
        .iter()
        .filter(|g| g.out && !g.t.has(flag::SYN) && !g.t.payload.is_empty())
        .map(|g| (g.t.payload.len() + g.t.options_len) as u64)
        .max()
        .unwrap_or(0);
    let mut una: Option<u32> = None;
    let mut nxt: Option<u32> = None;
    let mut edge: Option<u32> = None;
    let mut last_arrival: Option<i64> = None;
    let mut max_window = 0u64;
    let mut heard_syn = false;
    // The end of the last short segment of new data sent (Linux's snd_sml,
    // `tcp_minshall_update`).
    let mut sml: Option<u32> = None;
    // The sender's RCV.NXT and RCV.WND as it last told them, and SND.WL1,
    // SND.WL2: what decides whether a segment's window is read.
    let mut told: Option<(u32, u32)> = None;
    // The octets a scaled window may leave out: the sender "will
    // right-shift its true receive-window values by 'shift.cnt' bits for
    // transmission in SEG.WND" (RFC 7323 2.3), so its true window is up to
    // 2^shift - 1 past what SEG.WND says. A segment there may be in it
    // (DST 1439000061847: the edge said 57935 after a window of 65535 to
    // 57936; the peer's ACK at 57936 was taken).
    let mut slack = 0u32;
    let mut wl: Option<(u32, u32)> = None;
    // The right edge and SND.WL1, SND.WL2 by RFC 9293's own test, which
    // takes no segment at RCV.NXT+RCV.WND (`acceptable_by_rfc`).
    let mut rfc_edge: Option<u32> = None;
    let mut rfc_wl: Option<(u32, u32)> = None;
    // Where each segment in flight ends, from when a tail loss probe waits
    // (RFC 8985 7.2), and the end of one not yet acknowledged.
    let mut flight: Vec<u32> = Vec::new();
    let mut probe_from = 0i64;
    let mut probe_end: Option<u32> = None;
    // From when the retransmission timer runs (RFC 6298 5.1, 5.3).
    let mut timer_from = 0i64;
    // What an ACK must reach before a probe may go again (7.2).
    let mut mended: Option<u32> = None;
    let mut rtt = crate::monitor::RoundTrip::default();
    for (k, g) in segs.iter().enumerate() {
        let t = &g.t;
        if !g.out {
            // Before the peer's SYN the sender is in SYN-SENT, which drops
            // a segment without SYN or RST (RFC 9293 3.10.7.3): its window
            // and ACK are never read (DST seed 1419500000006).
            let first_syn = !heard_syn && t.has(flag::SYN);
            heard_syn |= t.has(flag::SYN);
            if !heard_syn && !t.has(flag::RST) {
                last_arrival = Some(g.at);
                continue;
            }
            // The first SYN's window is the first SND.WND (Linux
            // `tcp_create_openreq_child`: "newtp->max_window =
            // newtp->snd_wnd"); a later SYN in a synchronized state is
            // answered with an ACK and its window never read (RFC 9293
            // 3.10.7.4, the fourth step; DST 1426500002503, a forged SYN).
            if first_syn && !t.has(flag::ACK) {
                max_window = max_window.max(u64::from(t.window));
            }
            // An ACK of something not yet sent is dropped, its window
            // unread (RFC 9293 3.10.7.4; a blind ACK, DST seed
            // 1422000007639).
            let sent = nxt.is_none_or(|n| !lt(n, t.ack));
            let true_window = told.map(|(n, w)| (n, w.saturating_add(slack)));
            if t.has(flag::ACK) && !t.has(flag::RST) && sent && acceptable(t, true_window) {
                if una.is_none_or(|u| lt(u, t.ack)) {
                    una = Some(t.ack);
                    (probe_from, timer_from) = (g.at, g.at);
                    flight.retain(|end| lt(t.ack, *end));
                    probe_end = probe_end.filter(|end| lt(t.ack, *end));
                    mended = mended.filter(|end| lt(t.ack, *end));
                }
                for &(_, end) in &t.options.sack {
                    let is_in_flight =
                        una.is_some_and(|u| lt(u, end)) && nxt.is_some_and(|n| !lt(n, end));
                    if is_in_flight && mended.is_none_or(|m| lt(m, end)) {
                        mended = Some(end);
                    }
                }
                rtt.acked(t, g.at);
                let shift = if t.has(flag::SYN) { None } else { a.peer_shift };
                if acceptable_by_rfc(t, told) && window_update(t, &mut rfc_wl) {
                    rfc_edge = Some(t.ack.wrapping_add(scaled(t.window, shift)));
                }
                if window_update(t, &mut wl) {
                    let window = scaled(t.window, shift);
                    edge = Some(t.ack.wrapping_add(window));
                    // The largest window is one taken (Linux
                    // `tcp_ack_update_window`: "if (nwin > tp->max_window)"
                    // under `tcp_may_update_window`): no blind ACK's (DST
                    // 1426500002503, a forged ACK of 1024).
                    max_window = max_window.max(u64::from(window));
                }
            }
            last_arrival = Some(g.at);
            continue;
        }
        if t.has(flag::RST) {
            return;
        }
        if t.has(flag::ACK) {
            let shift = if t.has(flag::SYN) { None } else { a.own_shift };
            told = Some((t.ack, scaled(t.window, shift)));
            slack = (1u32 << shift.unwrap_or(0).min(14)) - 1;
        }
        let len = t.payload.len() as u32;
        if t.has(flag::SYN) {
            let end = t.seq.wrapping_add(1);
            rtt.sent_syn(t, g.at);
            nxt = Some(end);
            continue;
        }
        let end = t.seq.wrapping_add(len);
        let new = len > 0 && nxt == Some(t.seq);
        // With one segment in flight it waits for a late ACK too, as Linux
        // has it (7.2: "MAY inflate the PTO by TLP.max_ack_delay").
        let waited = g.at - probe_from;
        let since_timer = g.at - timer_from;
        let is_due = match flight.len() {
            0 => false,
            1 => crate::monitor::lone_probe_due(since_timer, rtt.least),
            _ => crate::monitor::probe_due(waited, since_timer, rtt.least),
        };
        let outstanding = matches!((una, nxt), (Some(u), Some(n)) if lt(u, n))
            && matches!((una, sml), (Some(u), Some(e)) if lt(u, e));
        // Past the edge either way it is a probe: an empty segment at
        // RCV.NXT+RCV.WND fails RFC 9293's test ("RCV.NXT =< SEG.SEQ <
        // RCV.NXT+RCV.WND", 3.10.7.4), though Linux takes it
        // (`tcp_sequence`: `!after(seq, rcv_nxt + tcp_receive_window(tp))`),
        // so its window may never have been read (DST 1435000014075,
        // ours>ours: the peer's ACKs at the edge, dropped; the stack's 1
        // octet a zero-window probe, its 346 behind no short segment).
        let probe = edge.is_none_or(|e| !lt(t.seq, e)) || rfc_edge.is_some_and(|e| !lt(t.seq, e));
        let mss = half_window_cut(
            eff_snd_mss(s.mtu, c.v6, a.peer_mss, t.options_len),
            max_window,
            t.options_len,
            a.timestamps,
        )
        .min(largest.saturating_sub(t.options_len as u64));
        let clocked = last_arrival.is_some_and(|at| g.at - at <= 1000)
            || writes.iter().any(|w| (0..=1000).contains(&(g.at - w)));
        // More text, or the FIN of a CLOSE (which pushes what is queued,
        // RFC 9293 3.10.4; 19002710), right behind it at that instant.
        let more = segs[k + 1..]
            .iter()
            .take_while(|h| h.at == g.at)
            .any(|h| h.out && h.t.seq == end && (!h.t.payload.is_empty() || h.t.has(flag::FIN)));
        let waits = new
            && outstanding
            && !probe
            && u64::from(len) < mss
            && !t.has(flag::FIN)
            && !t.has(flag::URG);
        // What may go without being a probe is not taken for one (500006921: a
        // full-sized segment of a write, and the probe 111 us later).
        let loss_probe = waits && a.sack && probe_end.is_none() && mended.is_none() && is_due;
        if loss_probe {
            probe_end = Some(end);
        }
        if waits && !loss_probe && clocked && !more {
            push(
                found,
                "sender-sws",
                "RFC 9293 3.7.4 (SHLD-7, Nagle: with data outstanding, buffer until it is acknowledged or a full-sized segment can go), 3.8.6.2.1 (MUST-38)",
                Level::Should,
                i,
                format!(
                    "at {} us: {len} octets of new data at {} (a full-sized segment {mss}, the peer's largest window {max_window}) with {} octets outstanding from SND.UNA {:?}, a short segment ending at {:?} among them, Nagle on",
                    g.at,
                    t.seq,
                    nxt.zip(una).map_or(0, |(n, u)| n.wrapping_sub(u)),
                    una,
                    sml
                ),
            );
        }
        if new && !probe && u64::from(len) < mss {
            sml = Some(end.wrapping_add(u32::from(t.has(flag::FIN))));
        }
        if len > 0 {
            rtt.sent(t.seq, end, g.at, !new);
            probe_from = g.at;
            if !new || loss_probe || una == nxt {
                timer_from = g.at;
            }
            if !new && !probe && una.is_some_and(|u| !lt(t.seq, u)) {
                mended = nxt;
            }
            if nxt.is_none_or(|n| lt(n, end)) {
                nxt = Some(end);
                flight.push(end);
            }
        }
    }
}

/// Whether `t`, a segment the sender got, is acceptable by the RCV.NXT
/// and RCV.WND it last told (`told`; RFC 9293 3.10.7.4 first check: an
/// unacceptable one is answered and dropped; Linux `tcp_sequence`:
/// `!before(end_seq, tp->rcv_wup) && !after(seq, tp->rcv_nxt +
/// tcp_receive_window(tp))`). What it took and did not tell yet may make
/// more acceptable: one judged not is one the sender may have dropped. DST
/// 1426500002097: a pure ACK past RCV.NXT with the window shut.
fn acceptable(t: &Tcp, told: Option<(u32, u32)>) -> bool {
    let end = t.seq.wrapping_add(t.len());
    t.has(flag::SYN)
        || told.is_none_or(|(nxt, wnd)| {
            (!lt(end, nxt) && !lt(nxt.wrapping_add(wnd), t.seq))
                // "If the RCV.WND is zero, no segments will be acceptable,
                // but special allowance should be made to accept valid
                // ACKs" (RFC 9293 3.10.7.4): at RCV.NXT, or one past it,
                // where a peer's probe of one octet put its SND.NXT (the
                // stack's `zw_allow`; DST 1428000000282). Linux takes none
                // past the furthest edge it offered (`tcp_sequence`,
                // `rcv_mwnd_seq`); none further on is taken (1426500002097).
                || (wnd == 0
                    && t.has(flag::ACK)
                    && (t.seq == nxt || t.seq == nxt.wrapping_add(1)))
        })
}

/// Whether `t` is acceptable by RFC 9293 3.10.7.4's test, which takes no
/// segment at RCV.NXT+RCV.WND while RCV.WND is open: for an empty one
/// "RCV.NXT =< SEG.SEQ < RCV.NXT+RCV.WND", and text that begins there
/// ends past it.
fn acceptable_by_rfc(t: &Tcp, told: Option<(u32, u32)>) -> bool {
    acceptable(t, told)
        && told
            .is_none_or(|(nxt, wnd)| t.has(flag::SYN) || wnd == 0 || t.seq != nxt.wrapping_add(wnd))
}

/// Whether the sender takes the window of `t`, an acceptable ACK: "If
/// SND.WL1 < SEG.SEQ or (SND.WL1 = SEG.SEQ and SND.WL2 =< SEG.ACK), set
/// SND.WND <- SEG.WND, set SND.WL1 <- SEG.SEQ, and set SND.WL2 <- SEG.ACK"
/// (RFC 9293 3.10.7.4 fifth check; Linux `tcp_may_update_window`). DST
/// 1426500002097: a keep-alive below SND.WL1 opened no window.
fn window_update(t: &Tcp, wl: &mut Option<(u32, u32)>) -> bool {
    let update = t.has(flag::SYN)
        || wl.is_none_or(|(wl1, wl2)| lt(wl1, t.seq) || (wl1 == t.seq && !lt(t.ack, wl2)));
    if update {
        *wl = Some((t.seq, t.ack));
    }
    update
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

/// Slow start grows cwnd "by at most SMSS bytes for each ACK received that
/// cumulatively acknowledges new data" and by no more than it acknowledges
/// (RFC 5681 3.1, equation 2: `min(N, SMSS)`); congestion avoidance grows
/// it by less (equation 3; RFC 9438 4.4, 4.5). So before any loss is
/// repaired, the octets outstanding are at most the initial window, plus
/// that for each ACK of new data, plus one SMSS per duplicate ACK (RFC 3042
/// limited transmit, the RFC 5681 3.2 inflation).
///
/// Where more than cwnd is outstanding already, as after a Packet Too Big,
/// each of "the first two consecutive duplicate ACKs" still lets one new
/// segment go, up to "the congestion window plus 2 segments" (RFC 3042 2;
/// 300018655610).
///
/// With SACK a duplicate ACK adds nothing. Past cwnd new data goes only while
/// "(cwnd - pipe) >= 1 SMSS", and pipe leaves out what is `SACKed` (RFC 6675
/// 4 `SetPipe`, 5 step 3), on an ACK that moves SND.UNA too (500100000003).
/// The SMSS here is a full segment beside the options this one carries.
///
/// A Packet Too Big cuts the initial window "by the ratio of the old segment
/// size to the new segment size" (RFC 5681 3.1), and what was too large goes
/// again without a loss (500100002864).
///
/// Past that bound it is `cwnd-growth`. `cwnd-growth-octets` is the bound of a
/// sender that starts with ten segments and grows cwnd by all that an ACK
/// acknowledges, as Linux and Fictionet do (`rfc/tcp/DEVIATIONS.md`, "The initial
/// window is ten segments" and "Slow start grows by all that an ACK
/// acknowledges"). No sender may go past it.
///
/// A tail loss probe goes whatever cwnd is (RFC 8985 7.3): with SACK one segment
/// of new data, two round trips or more after the last, and the next one not
/// before an ACK at its end (7.3, `TLP.end_seq`).
///
/// The wire does not show cwnd, so this is its upper bound: a sender with
/// less (an initial window it did not fill, congestion avoidance, an echo of
/// congestion, a later Packet Too Big it reduces cwnd for as well, or one
/// about another connection to that host, 500100003163) can be over its own
/// cwnd by that much unseen. Nothing is seen after the first loss repaired, a
/// timeout's included: an ACK of the original may give the old cwnd back
/// (RFC 3522; 500100005047, 16 octets).
///
/// A segment wholly below RCV.NXT is not acceptable, and its ACK is not read
/// (RFC 9293 3.10.7.4, first step); the next ACKs then count for it. The wire
/// does not show whether text that came moved RCV.NXT before an ACK says so,
/// so a finding holds in both readings (300210222061, ours>freertos: 3 octets
/// at 1600 us, and ACKs from before them at 1795 us).
fn cwnd_rules(
    s: &Scenario,
    out: &Outcome,
    i: usize,
    segs: &[Seg],
    a: Agreed,
    found: &mut Vec<Finding>,
) {
    let [all, in_window] = [false, true].map(|only| {
        let mut found = Vec::new();
        cwnd_rules_if(only, s, out, i, segs, a, &mut found);
        found
    });
    if !in_window.is_empty() {
        found.extend(all);
    }
}

/// [`cwnd_rules`] in one reading: whether text that came moved RCV.NXT.
#[allow(
    clippy::too_many_lines,
    reason = "the sender's view, segment by segment"
)]
fn cwnd_rules_if(
    text_taken: bool,
    s: &Scenario,
    out: &Outcome,
    i: usize,
    segs: &[Seg],
    a: Agreed,
    found: &mut Vec<Finding>,
) {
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
    let mut grown = 0u64;
    let mut dups = 0u64;
    // Duplicate ACKs since SND.UNA moved, and the segments past cwnd that
    // the first two of them still let go.
    let (mut in_a_row, mut limited) = (0u64, 0u64);
    let mut first_flight = 0u64;
    let mut sacked: Vec<(u32, u32)> = Vec::new();
    let since = segs.first().map_or(0, |g| g.at);
    let mut cuts = super::changes::too_bigs(c, out)
        .into_iter()
        .filter(|(at, _)| *at >= since)
        .peekable();
    // The size a Packet Too Big told, until this side goes by it.
    let mut told: Option<u64> = None;
    // From then: the bound that was left, up to where text went again, and
    // where the text from before it ends.
    let mut cut: Option<(u64, u32, u32)> = None;
    // What the wider bound had more at that cut.
    let mut more_left = 0u64;
    let mut is_told = false;
    // From when a tail loss probe waits (RFC 8985 7.2: new data sent, or an ACK or
    // SACK of some), its round trip, and where one not yet acknowledged ends.
    // From when the retransmission timer runs (RFC 6298 5.1, 5.3).
    let (mut probe_from, mut probe_end, mut timer_from) = (since, None, since);
    let mut rtt = crate::monitor::RoundTrip::default();
    let mut acknowledged = false;
    // How far this side has acknowledged the peer's text.
    let mut acked_in: Option<u32> = None;
    // RCV.NXT by the text that came, and the text that came ahead of it.
    let mut rcv_nxt: Option<u32> = None;
    let mut ahead: Vec<(u32, u32)> = Vec::new();
    for g in segs {
        let t = &g.t;
        while let Some((_, mtu)) = cuts.next_if(|(at, _)| *at <= g.at) {
            // Below these a sender keeps its size and the path cuts it
            // (Linux `ip_rt_min_pmtu`; RFC 8200 5).
            let least = if c.v6 { 1280 } else { 552 };
            let new = (mtu as u64).max(least) - ip_header(c.v6) - 20;
            // Before any text went, it is the size the initial window is of.
            if first_flight == 0 {
                smss = smss.min(new);
            }
            told = Some(new);
        }
        if !g.out {
            if t.has(flag::SYN) && t.has(flag::ACK) && una.is_none() {
                una = Some(t.ack);
                rcv_nxt = Some(t.seq.wrapping_add(1));
            }
            if t.has(flag::ACK) {
                rtt.acked(t, g.at);
            }
            if !t.has(flag::ACK) || t.has(flag::RST) || t.has(flag::SYN) {
                continue;
            }
            // Text this side had acknowledged before, sent again or copied
            // on the way, is not acceptable, and its ACK is not read (RFC
            // 9293 3.10.7.4; 300002696350).
            let in_end = t.seq.wrapping_add(t.payload.len() as u32);
            if !t.payload.is_empty() && acked_in.is_some_and(|a| !lt(a, in_end)) {
                continue;
            }
            if text_taken {
                let expected = *rcv_nxt.get_or_insert(t.seq);
                if lt(t.seq, expected) && !lt(expected, in_end) {
                    continue;
                }
                ahead.push((t.seq, in_end));
                while let Some(n) = rcv_nxt
                    && let Some((_, end)) = ahead
                        .iter()
                        .find(|(from, end)| !lt(n, *from) && lt(n, *end))
                {
                    rcv_nxt = Some(*end);
                }
            }
            match (una, nxt) {
                (Some(u), Some(n)) if lt(u, t.ack) && !lt(n, t.ack) => {
                    una = Some(t.ack);
                    acknowledged = true;
                    (in_a_row, limited) = (0, 0);
                    (probe_from, timer_from) = (g.at, g.at);
                    probe_end = probe_end.filter(|end| lt(t.ack, *end));
                    acks += 1;
                    grown += u64::from(t.ack.wrapping_sub(u));
                }
                (Some(u), Some(n))
                    if u == t.ack && lt(u, n) && t.payload.is_empty() && !t.has(flag::FIN) =>
                {
                    if !a.sack {
                        dups += 1;
                        in_a_row += 1;
                        limited += u64::from(in_a_row <= 2);
                    }
                }
                (None, Some(n)) if t.ack == n => una = Some(t.ack),
                _ => {}
            }
            if let (true, Some(u), Some(n)) = (a.sack, una, nxt) {
                let before = sacked.clone();
                crate::monitor::mark_sacked(&mut sacked, u, n, &t.options.sack);
                if sacked != before {
                    probe_from = g.at;
                }
            }
            continue;
        }
        if t.has(flag::RST) {
            return;
        }
        // A SYN,ACK acknowledges a SYN and no text, and a listener answers
        // forged SYNs too, each by its own number (300007246403).
        if t.has(flag::SYN) {
            let end = t.seq.wrapping_add(1);
            rtt.sent_syn(t, g.at);
            (nxt, probe_from) = (Some(end), g.at);
            continue;
        }
        if t.has(flag::ACK) && acked_in.is_none_or(|a| lt(a, t.ack)) {
            acked_in = Some(t.ack);
        }
        let len = t.payload.len() as u32 + u32::from(t.has(flag::FIN));
        if len == 0 {
            continue;
        }
        let end = t.seq.wrapping_add(len);
        let data_end = t.seq.wrapping_add(t.payload.len() as u32);
        let Some(n) = nxt else { continue };
        let waited = g.at - std::mem::replace(&mut probe_from, g.at);
        if una == nxt || lt(t.seq, n) {
            timer_from = g.at;
        }
        let since_timer = g.at - timer_from;
        rtt.sent(t.seq, end, g.at, lt(t.seq, n));
        let payload = t.payload.len() as u64;
        smss = smss.max(payload);
        let iw = crate::monitor::initial_window_max(1, smss).max(first_flight);
        let base = cut.map_or(iw, |(base, ..)| base);
        let cwnd = base + grown.min(smss * acks);
        let bound = cwnd + smss * dups;
        let more_at_first = cut.map_or_else(|| (10 * smss).saturating_sub(iw), |_| more_left);
        let more = more_at_first + grown - grown.min(smss * acks);
        if lt(t.seq, n) {
            if let Some(new) = told.filter(|new| payload <= *new && *new < smss)
                && una == Some(t.seq)
            {
                let left = |octets: u64| {
                    if acknowledged {
                        octets
                    } else {
                        (octets * new).div_ceil(smss)
                    }
                };
                cut = Some((left(bound), t.seq, n));
                more_left = left(more);
                (told, smss, acks, grown, dups) = (None, new, 0, 0, 0);
            }
            match &mut cut {
                Some((_, again, old)) if !lt(t.seq, *again) && lt(t.seq, *old) => {
                    *again = end;
                    nxt = Some(if lt(n, end) { end } else { n });
                    continue;
                }
                // A retransmission: recovery's own rules from here on.
                _ => return,
            }
        }
        nxt = Some(end);
        let Some(u) = una else { continue };
        // RFC 5681 2, 3.1: FlightSize and cwnd bound data octets, not the
        // control sequence number consumed by a FIN.
        let held: u32 = sacked
            .iter()
            .map(|&(l, r)| r.wrapping_sub(if lt(l, u) { u } else { l }))
            .sum();
        let flight = u64::from(data_end.wrapping_sub(u));
        // Octets passed over count as sent (500100003861, smoltcp).
        let pipe = u64::from(t.seq.wrapping_sub(u)) - u64::from(held);
        if cut.is_none() && acks == 0 {
            first_flight = first_flight.max(pipe + payload);
            continue;
        }
        let full = smss.saturating_sub(t.options_len as u64).max(payload);
        let can_send = limited > 0;
        // A FIN on its own takes no room from cwnd (500100004803).
        let is_past = |more: u64| {
            let let_go = can_send && flight <= cwnd + more + 2 * smss;
            let bound = bound + more;
            payload > 0 && flight > bound && pipe + full > bound && !let_go
        };
        if flight > cwnd {
            limited = limited.saturating_sub(1);
        }
        let is_due = crate::monitor::probe_due(waited, since_timer, rtt.least);
        if a.sack && probe_end.is_none() && is_past(0) && is_due {
            (probe_end, timer_from) = (Some(end), g.at);
            continue;
        }
        let is_past_any = is_past(more);
        if is_told && !is_past_any || !is_past(0) {
            continue;
        }
        let mut tell = |rule, more: u64| {
            push(
                found,
                rule,
                "RFC 5681 3.1 (slow start: cwnd grows by at most SMSS per ACK of new data; equation 2); RFC 9438 4.4, 4.5; RFC 6675 5 (3.3)",
                Level::Should,
                i,
                format!(
                    "at {} us: {flight} octets outstanding, pipe {pipe} before this segment (a full one {full}), with no loss repaired, after {acks} ACKs of new data acknowledging {grown} octets and {dups} duplicate ACKs: over the initial window (or what a Packet Too Big left) {base}, plus those octets or SMSS {smss} an ACK if less, plus SMSS each duplicate, plus {more} more = {}",
                    g.at,
                    bound + more
                ),
            );
        };
        if !is_told {
            tell("cwnd-growth", 0);
            is_told = true;
        }
        if is_past_any {
            tell("cwnd-growth-octets", more);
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
                    // With SACK on, an ACK with no SACK block says this
                    // side holds nothing above RCV.NXT: what came before it
                    // was dropped (RFC 2018 4: "SHOULD generate them under
                    // all permitted circumstances"; RFC 9293 3.10.7.4 "SHOULD
                    // be held"). Text after RCV.NXT then fills no gap, as
                    // Linux sends its ACK at once only while its
                    // out-of-order queue holds something (tcp_data_queue).
                    // DST 1439000002926: 368..383 dropped at the run cap.
                    if a.sack && t.options.sack.is_empty() {
                        held.clear();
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
        // RFC 7323 4.3 (2): text taken at or below Last.ACK.sent sets
        // TS.Recent, whose echo may wait with its ACK.
        if a.timestamps
            && let Some((val, _)) = t.options.timestamps
            && !lt(acked, start)
            && ts_recent.is_none_or(|r| lt(r, val))
        {
            ts_recent = Some(val);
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
        let answered_in = |limit: i64| {
            segs[k + 1..]
                .iter()
                .take_while(|h| h.at - g.at <= limit)
                .any(|h| {
                    (h.out && (h.t.has(flag::ACK) || h.t.has(flag::RST)))
                        || (!h.out && h.t.has(flag::RST))
                })
        };
        // The search for a neighbor's question reads every frame of the run,
        // so it is made only for an arrival with no prompt answer
        // (300001882129: minutes).
        let resolving = 2 * (s.chaos.delay_us + s.chaos.jitter_us + s.chaos.hold_us) + 2_000;
        let answered =
            answered_in(1000) || answered_in(resolving) && neighbor_resolving(s, out, g.at);
        // RFC 2018 4: the first SACK block of the ACK an out-of-order
        // arrival draws holds the arrival (MUST); a receiver that sends
        // SACK options sends them whenever permitted (SHOULD).
        // Alone at its instant: of arrivals processed together, which
        // one an ACK answers is not on the wire (19005044).
        let alone = !segs
            .iter()
            .any(|h| !h.out && h.at == g.at && !h.t.payload.is_empty() && h.t.seq != t.seq);
        // Taken by the poll of its instant: a poll that left frames in the
        // device answers an earlier arrival (15000597).
        let taken = out.rx_deferred.binary_search(&g.at).is_err();
        if above && a.sack && alone && taken {
            // Only an arrival whose next event is this side's ACK: with
            // other arrivals between, the ACK answers the last of them
            // (18997117).
            let reply = segs
                .get(k + 1)
                .filter(|h| h.out && h.t.has(flag::ACK) && h.at - g.at <= 1000);
            // One of the ACKs that leave together answers the arrival: a
            // window update may go before it (300010333424). It owes no block
            // when it acknowledges the arrival: the block holds the segment
            // "unless that segment advanced the Acknowledgment Number field
            // in the header" (RFC 2018 4; 846749).
            let reported = reply.is_some_and(|first| {
                segs[k + 1..]
                    .iter()
                    .take_while(|h| h.out && h.t.has(flag::ACK) && h.at == first.at)
                    .any(|h| {
                        let block = h.t.options.sack.first();
                        !lt(h.t.ack, end)
                            || block.is_some_and(|(l, r)| !lt(start, *l) && !lt(*r, end))
                    })
            });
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
            if let Some(h) = reply.filter(|_| shown_held && !reported) {
                match h.t.options.sack.first() {
                    Some((l, r)) => push(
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
                    None if !h.t.has(flag::RST) => push(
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

/// Whether `e` is a question from `peer` (an ARP request or a Neighbor
/// Solicitation) delivered to the stack under test.
fn asks(e: &crate::monitor::Event, peer: std::net::IpAddr) -> bool {
    !e.sent
        && e.direction == Direction::In
        && match wire::parse(&e.frame).map(|f| f.packet) {
            Some(Packet::Arp { op: 1, sender, .. }) => sender == peer,
            Some(Packet::Ip(ip)) => {
                ip.src == peer && matches!(ip.transport, Transport::Icmp { kind: 135, .. })
            }
            _ => false,
        }
}

/// When the first SYN of connection `i`, on the wire at `at`, may have been
/// made. One whose peer's address came at that instant waited for it in the
/// link since the question for it, at the earliest, as in Linux's neighbor
/// queue (`__neigh_event_send`); its timer runs from its making. The peer's
/// own question tells its address as an answer does (RFC 826; RFC 4861 7.2.3),
/// and the stack takes it in when it answers it: a stack with frames still
/// queued before it answers later than it came, its queued SYN with the
/// answer (`__neigh_update` sends the queue at once; DST seed
/// 1422000006681, behind 3482 frames of a flood).
fn made_at(s: &Scenario, out: &Outcome, i: usize, at: i64) -> i64 {
    let peer = crate::scenarios::peer_ip(s.conns[i].v6);
    let names = |body: &[u8]| {
        body.len() >= 20
            && body[4..20]
                .try_into()
                .is_ok_and(|a: [u8; 16]| std::net::IpAddr::from(a) == peer)
    };
    // The stack under test's answer to the peer's question at `from`,
    // before the peer asks again: one the stack never answered (an NS
    // while its own address was tentative, RFC 4862 5.4.3) has no answer,
    // and a later question's is not its (DST seed 1424000000096: an NS in
    // the stack's Duplicate Address Detection, then one 1 s later answered
    // with the SYN).
    let answered = |from: usize| {
        out.events[from + 1..]
            .iter()
            .take_while(|e| e.time_us <= at && !asks(e, peer))
            .filter(|e| e.sent && e.direction == Direction::Out)
            .find(|e| match wire::parse(&e.frame).map(|f| f.packet) {
                Some(Packet::Arp { op: 2, target, .. }) => target == peer,
                Some(Packet::Ip(ip)) => {
                    ip.dst == peer && matches!(ip.transport, Transport::Icmp { kind: 136, .. })
                }
                _ => false,
            })
            .map(|e| e.time_us)
    };
    let mut asked = None;
    for (k, e) in out
        .events
        .iter()
        .enumerate()
        .take_while(|(_, e)| e.time_us <= at)
    {
        let Some(f) = wire::parse(&e.frame) else {
            continue;
        };
        let theirs = matches!(f.packet, Packet::Arp { op: 1, .. })
            || matches!(&f.packet, Packet::Ip(ip) if matches!(ip.transport, Transport::Icmp { kind: 135, .. }));
        let (question, answer) = match &f.packet {
            Packet::Arp { op, sender, target } => (*op == 1 && *target == peer, *sender == peer),
            Packet::Ip(ip) => match &ip.transport {
                Transport::Icmp { kind, body, .. } => (
                    *kind == 135 && ip.src.is_ipv6() && names(body),
                    *kind == 136 && ip.src.is_ipv6() && names(body)
                        || *kind == 135 && ip.src == peer,
                ),
                _ => continue,
            },
            Packet::Other(_) => continue,
        };
        if question && e.sent && e.direction == Direction::Out {
            asked = asked.or(Some(e.time_us));
        } else if answer && !e.sent && e.direction == Direction::In {
            let taken = if theirs {
                answered(k).unwrap_or(e.time_us)
            } else if out.rx_deferred.binary_search(&e.time_us).is_ok() {
                // An answer that came while the poll of its instant left
                // frames in the device is taken by a later poll, and the
                // stack's next frame is the first it sent after (DST
                // 1428000044090: an ARP reply behind two floods, the SYN
                // 2 us after it came).
                out.events[k + 1..]
                    .iter()
                    .find(|e| e.sent && e.direction == Direction::Out)
                    .map_or(e.time_us, |e| e.time_us)
            } else {
                e.time_us
            };
            if taken == at {
                return asked.map_or(at, |q| q.max(s.conns[i].open_at));
            }
            asked = None;
        }
    }
    at
}

/// The stack under test's SYNs: `WsReplyOk` (RFC 7323 2.3), the
/// `TsOptionRecommendedOk` rule on a SYN (RFC 7323 3.2: `TSecr` zero
/// without ACK), and `EndpointConfig.Recommended` (RFC 6298 2.1: RTO 1 s
/// before an RTT sample, 2.4: never under 1 s) on a SYN sent again.
fn syn_rules(s: &Scenario, out: &Outcome, i: usize, segs: &[Seg], found: &mut Vec<Finding>) {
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
            None => first = Some((made_at(s, out, i, g.at), t.seq)),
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
    // Duplicate ACKs with a window of 0.
    let mut shut_dups = 0u32;
    let mut due: Option<(i64, u32)> = None;
    // RFC 6582 3.2 and RFC 6675 5.1: an RTO or recovery sets RecoveryPoint to
    // HighData (SND.NXT), and a new fast recovery MUST NOT begin until HighACK
    // reaches RecoveryPoint. Without SACK it has to pass it ("ack_number - 1
    // > recover", recover being the highest number sent).
    let covers = |ack: u32, rec: u32| if sack { !lt(ack, rec) } else { lt(rec, ack) };
    let mut recover: Option<u32> = None;
    // SND.UNA's segment sent again after the first duplicate ACK, before
    // the third (RFC 6675 and RFC 8985 may repair sooner; 18997174).
    let mut early = false;
    let mut rcv_nxt: Option<u32> = None;
    // The window this side last offered, and its scale (RFC 7323 2.3:
    // both SYNs carried the option).
    let mut our_window: Option<u16> = None;
    let mut our_edge: Option<u32> = None;
    let scales: Vec<(bool, Option<u8>)> = segs
        .iter()
        .filter(|g| g.t.has(flag::SYN))
        .map(|g| (g.out, g.t.options.wscale))
        .collect();
    let our_shift = match (
        scales.iter().find(|x| x.0).and_then(|x| x.1),
        scales.iter().find(|x| !x.0).and_then(|x| x.1),
    ) {
        (Some(w), Some(_)) => u32::from(w.min(14)),
        _ => 0,
    };
    // The newest timestamp of text or ACKs at or below RCV.NXT: TS.Recent,
    // or past it.
    let mut newest: Option<u32> = None;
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
            // A probe octet into the window this side shut is not taken
            // (RFC 9293 3.8.6.1; 300002640274).
            // What lies past the window is not taken either ("trimming off
            // any portions that lie outside the window", 3.10.7.4).
            if in_len > 0 && rcv_nxt == Some(t.seq) && our_window != Some(0) {
                let end = t.seq.wrapping_add(in_len);
                rcv_nxt = Some(our_edge.filter(|e| lt(*e, end)).unwrap_or(end));
            }
            // RFC 9293 3.10.7.4 first check: a zero-length segment is
            // acceptable at RCV.NXT, or in the window when it is open;
            // otherwise it is dropped before ACK or duplicate-ACK processing
            // (1400000165010: SEQ past a window of 43 and of 0). The right
            // edge itself is acceptable, as in Linux `tcp_sequence`
            // (`!after(seq, rcv_nxt + tcp_receive_window(tp))`) and
            // rfc/tcp/DEVIATIONS.md "An empty segment at the right window
            // edge is acceptable" (300005073171: the ACK at the edge moved
            // SND.UNA, so the next RTO set recover).
            let rcv_wnd = u32::from(our_window.unwrap_or(u16::MAX)) << our_shift;
            if in_len == 0
                && rcv_nxt.is_some_and(|r| {
                    t.seq != r
                        && (lt(t.seq, r) || rcv_wnd == 0 || lt(r.wrapping_add(rcv_wnd), t.seq))
                })
            {
                continue;
            }
            // RFC 7323 5.3 R1: "treat the arriving segment as not acceptable"
            // when its TSval is below TS.Recent, a duplicate ACK too (1300000002257; Linux's
            // tcp_disordered_ack takes it).
            if let Some((val, _)) = t.options.timestamps {
                if newest.is_some_and(|n| lt(val, n)) {
                    continue;
                }
                if rcv_nxt.is_some_and(|r| !lt(r, t.seq)) {
                    newest = Some(val);
                }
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
                    shut_dups = 0;
                    due = None;
                    if recover.is_some_and(|rec| covers(t.ack, rec)) {
                        recover = None;
                    }
                }
                // RFC 5681 2 counts it too. The third starts a recovery that
                // can send nothing, and sets recover (RFC 6582 3.2 step 2;
                // 300008195477).
                (Some(u), Some(n))
                    if u == t.ack && lt(u, n) && pure && window == Some(0) && t.window == 0 =>
                {
                    shut_dups += 1;
                    if dups + shut_dups == 3 && recover.is_none_or(|rec| covers(u, rec)) {
                        recover = nxt;
                    }
                }
                (Some(u), Some(n))
                    if u == t.ack && lt(u, n) && pure && window == Some(t.window) =>
                {
                    dups += 1;
                    if dups == 1 {
                        early = false;
                    }
                    let blocked = recover.is_some_and(|rec| !covers(u, rec));
                    if dups == 3 && !early && !blocked {
                        due = Some((g.at, u));
                    }
                }
                (None, Some(n)) if t.ack == n => una = Some(t.ack),
                _ => {}
            }
            // The window shut at the same instant, before anything could go:
            // what goes next is a probe, at its timer (960000012387).
            if t.window == 0 && due.is_some_and(|(at, _)| at == g.at) {
                due = None;
            }
            window = Some(t.window);
            continue;
        }
        if t.has(flag::ACK) && !t.has(flag::SYN) {
            our_window = Some(t.window);
            our_edge = Some(t.ack.wrapping_add(u32::from(t.window) << our_shift));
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
            // RFC 6582 3.2 step 1: "recover is set to the initial send
            // sequence number", so without SACK the duplicates of the ACK
            // of our SYN alone start nothing.
            recover = if sack { None } else { nxt };
            continue;
        }
        let len = t.payload.len() as u32 + u32::from(t.has(flag::FIN));
        if len == 0 {
            continue;
        }
        let retx = nxt.is_some_and(|n| lt(t.seq, n));
        if retx && una == Some(t.seq) && due.is_none() {
            // Retransmission of SND.UNA that no third duplicate ACK calls
            // for (RTO or early loss repair) sets RecoveryPoint = HighData,
            // also when the duplicates of an earlier repair still stand
            // (DST 1427000055594: a fast retransmit, then the timer; Linux
            // tcp_enter_loss sets high_seq = snd_nxt).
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
    // A transmit buffer that never holds two full segments may never have a
    // full one to send: a sender that sends what lies in one piece of a ring
    // cuts 1341 octets into 846 and 495 (300010128966, smoltcp).
    let full = usize::from(s.mtu - 60).min(a.peer_mss.map_or(usize::MAX, usize::from));
    if c.tcp.tx_bytes < 2 * full {
        return;
    }
    // A peer receive window no larger than 1220 octets caps every segment
    // payload so no IPv6 packet can exceed 1280 octets.
    let max_peer_win = windows_read(segs, a).iter().map(|w| w.1).max();
    if max_peer_win.is_none_or(|w| w <= 1220) {
        return;
    }
    // New data alone: one octet sent again as a probe says nothing of the
    // path (970000038378).
    let mut sent_to: Option<u32> = None;
    let data: Vec<&Seg> = segs
        .iter()
        .filter(|g| g.out && !g.t.payload.is_empty() && !g.t.has(flag::SYN))
        .filter(|g| {
            let end = g.t.seq.wrapping_add(g.t.payload.len() as u32);
            let new = sent_to.is_none_or(|e| lt(e, end));
            if new {
                sent_to = Some(end);
            }
            new
        })
        .collect();
    if !could_pass_1280(s, i, segs, &data, a) {
        return;
    }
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

/// The peer's windows that the stack under test read, each with its time.
/// Before the peer's SYN it reads none (RFC 9293 3.10.7.3), nor that of an
/// ACK of "something not yet sent", which it drops (3.10.7.4, fifth step;
/// 300040022579: a forged one, 131072 octets beside the peer's own 512).
/// Nor that of an ACK below SND.UNA: "If SND.UNA =< SEG.ACK =< SND.NXT, the
/// send window should be updated" (300202067140).
fn windows_read(segs: &[Seg], a: Agreed) -> Vec<(i64, u32)> {
    let syn = segs.iter().position(|g| !g.out && g.t.has(flag::SYN));
    let mut nxt: Option<u32> = None;
    let mut una: Option<u32> = None;
    let mut read = Vec::new();
    for (k, g) in segs.iter().enumerate() {
        let t = &g.t;
        if g.out {
            let end = t.seq.wrapping_add(t.len());
            if nxt.is_none_or(|n| lt(n, end)) {
                nxt = Some(end);
            }
        } else if syn.is_some_and(|syn| k >= syn)
            && !t.has(flag::RST)
            && !(t.has(flag::ACK)
                && (nxt.is_some_and(|n| lt(n, t.ack)) || una.is_some_and(|u| lt(t.ack, u))))
        {
            if t.has(flag::ACK) {
                una = Some(t.ack);
            }
            let shift = if t.has(flag::SYN) { None } else { a.peer_shift };
            read.push((g.at, scaled(t.window, shift)));
        }
    }
    read
}

/// Whether any of the segments of new `data` of connection `i` could have
/// gone in a packet over 1280 octets, each cut to half the largest window
/// the peer had offered by then (its SYN's unscaled).
fn could_pass_1280(s: &Scenario, i: usize, segs: &[Seg], data: &[&Seg], a: Agreed) -> bool {
    let c = &s.conns[i];
    let windows = windows_read(segs, a);
    data.iter().any(|g| {
        let max_window = windows
            .iter()
            .filter(|w| w.0 <= g.at)
            .map(|w| w.1)
            .max()
            .unwrap_or(0);
        let mss = eff_snd_mss(s.mtu, c.v6, a.peer_mss, g.t.options_len);
        let full = half_window_cut(mss, u64::from(max_window), g.t.options_len, a.timestamps);
        60 + g.t.options_len as u64 + full > 1280
    })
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
                cwnd_rules(s, out, i, inc, a, &mut found);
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
                syn_rules(s, out, i, inc, &mut found);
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
    use crate::dst::plan::{Action, Extra, Open, When, generate};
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

    /// A peer whose largest window is 1703 octets: a full-sized segment is
    /// 851 octets, half of it (Linux `tcp_bound_to_half_wnd`), not
    /// Eff.snd.MSS; one of a quarter is still short.
    #[test]
    fn a_segment_of_half_the_largest_window_is_full_sized() {
        let mut s = plain();
        s.conns[0].peer.mode = Mode::Sink;
        let run = |len: usize| {
            let mut ev = vec![
                seg(&s, 0, true, 0, 0, S, 64_000, 0, Some(1460)),
                seg(&s, 100, false, 1000, 1, S | A, 1703, 0, Some(1460)),
                seg(&s, 100, true, 1, 1001, A, 64_000, 0, None),
            ];
            // A full segment first, so the longest the sender sent does
            // not cap the full size.
            let l = len as u32;
            ev.push(seg(&s, 200, true, 1, 1001, A, 64_000, 851, None));
            ev.push(seg(&s, 200, true, 852, 1001, A, 64_000, len, None));
            ev.push(seg(&s, 5000, false, 1001, 852, A, 1703, 0, None));
            ev.push(seg(&s, 5000, true, 852 + l, 1001, A, 64_000, len, None));
            found(&s, ev)
        };
        assert!(!run(851).contains(&"sender-sws"), "half the window");
        assert!(run(425).contains(&"sender-sws"), "a quarter");
    }

    /// 300043001105 (ours>ours): 51 octets were outstanding when a tail loss
    /// probe of new text came due, just after a write that Nagle held back.
    #[test]
    fn a_tail_loss_probe_is_no_short_segment_that_should_wait() {
        let mut s = plain();
        s.conns[0].peer.mode = Mode::Sink;
        s.conns[0].actions = [5_000, 100_000, 205_000]
            .map(|at| Action {
                when: When::At(at),
                act: Act::Send(100),
            })
            .to_vec();
        // The first flight, and what goes after it.
        let run = |flight: &[usize], after: &[(i64, usize)]| {
            let syn = [2, 4, 5, 180, 4, 2];
            let mut ev = vec![
                seg_opts(&s, 0, true, 0, 0, S, 64_000, 0, &syn),
                seg_opts(&s, 100, false, 1000, 1, S | A, 60_000, 0, &syn),
                // The longest it sends caps the full size.
                seg(&s, 200, true, 1, 1001, A, 64_000, 1460, None),
                seg(&s, 300, false, 1001, 1461, A, 60_000, 0, None),
            ];
            let mut next = 1461;
            let mut send = |at: i64, len: usize| {
                ev.push(seg(&s, at, true, next, 1001, A, 64_000, len, None));
                next += len as u32;
            };
            for len in flight {
                send(5_000, *len);
            }
            for (at, len) in after {
                send(*at, *len);
            }
            found(&s, ev).contains(&"sender-sws")
        };
        let two = [1460, 51];
        assert!(!run(&two, &[(100_500, 100)]), "two round trips later");
        assert!(run(&two, &[(5_500, 100)]), "at once");
        assert!(run(&two, &[(100_500, 100), (205_500, 100)]), "a second one");
        let one = [51];
        assert!(!run(&one, &[(205_500, 100)]), "a late ACK waited for");
        assert!(run(&one, &[(100_500, 100)]), "before that");
        let full_first = [(205_400, 1460), (205_500, 100)];
        assert!(!run(&one, &full_first), "after a full segment");
    }

    /// 500001578 (ours>ours): with Timestamps a SYN sent again gives a round
    /// trip too (RFC 7323 4.1), and a probe goes by it.
    #[test]
    fn a_tail_loss_probe_goes_by_the_round_trip_of_a_syn_sent_again() {
        let mut s = plain();
        s.conns[0].peer.mode = Mode::Sink;
        s.conns[0].actions = vec![Action {
            when: When::At(1_215_000),
            act: Act::Send(100),
        }];
        // When the first SYN went, the timestamps of both, and the one that the peer
        // echoes.
        let run = |first: i64, stamps: Option<[u8; 3]>| {
            let syn = |k: usize| {
                let mut options = vec![2, 4, 5, 180, 4, 2];
                if let Some(stamps) = stamps {
                    let (val, echo) = if k == 2 {
                        (9, stamps[2])
                    } else {
                        (stamps[k], 0)
                    };
                    options.extend([8, 10, 0, 0, 0, val, 0, 0, 0, echo]);
                }
                options
            };
            let data = |at, from: u32, len| seg(&s, at, true, from, 1001, A, 64_000, len, None);
            let ev = vec![
                seg_opts(&s, first, true, 0, 0, S, 64_000, 0, &syn(0)),
                seg_opts(&s, 1_000_000, true, 0, 0, S, 64_000, 0, &syn(1)),
                seg_opts(&s, 1_001_000, false, 1000, 1, S | A, 60_000, 0, &syn(2)),
                data(1_002_000, 1, 1460),
                data(1_002_000, 1461, 51),
                data(1_215_500, 1512, 100),
            ];
            found(&s, ev).contains(&"sender-sws")
        };
        assert!(!run(0, Some([1, 2, 2])));
        // 700032465 (ours>smol): both SYN,ACKs went within one tick.
        assert!(!run(999_600, Some([1, 1, 1])));
        // Controls: no round trip, so a second to wait.
        assert!(run(0, None), "no timestamps");
        assert!(run(0, Some([1, 1, 1])), "either one may be answered");
        assert!(run(0, Some([1, 2, 1])), "the first is, 1.001 s before");
    }

    /// RFC 8985 7.2: no tail loss probe is scheduled in loss recovery, a
    /// timeout's included, or while segments are `SACKed`.
    #[test]
    fn no_tail_loss_probe_goes_while_a_loss_is_mended() {
        let mut s = plain();
        s.conns[0].peer.mode = Mode::Sink;
        s.conns[0].actions = [5_000, 215_000]
            .map(|at| Action {
                when: When::At(at),
                act: Act::Send(100),
            })
            .to_vec();
        let syn = [2, 4, 5, 180, 4, 2];
        let data = |at, from: u32, len| seg(&s, at, true, from, 1001, A, 64_000, len, None);
        let ack = |at, of: u32| seg(&s, at, false, 1001, of, A, 60_000, 0, None);
        // What happens between a flight that ends in 51 octets and 100 more.
        let run = |between: Vec<crate::monitor::Event>| {
            let mut ev = vec![
                seg_opts(&s, 0, true, 0, 0, S, 64_000, 0, &syn),
                seg_opts(&s, 100, false, 1000, 1, S | A, 60_000, 0, &syn),
                data(200, 1, 1460),
                ack(300, 1461),
                data(5_000, 1461, 1460),
                data(5_000, 2921, 1460),
                data(5_000, 4381, 51),
            ];
            ev.extend(between);
            ev.push(data(215_500, 4432, 100));
            found(&s, ev).contains(&"sender-sws")
        };
        let sacks = |from: u32, to: u32| {
            let block = [&[1, 1, 5, 10][..], &from.to_be_bytes(), &to.to_be_bytes()].concat();
            seg_opts(&s, 6_000, false, 1001, 1461, A, 60_000, 0, &block)
        };
        assert!(!run(vec![]), "nothing lost");
        assert!(run(vec![sacks(2921, 4381)]), "a segment SACKed");
        assert!(!run(vec![sacks(1, 1461)]), "a second copy told of");
        assert!(
            !run(vec![sacks(2921, 4381), ack(7_000, 4381)]),
            "all of it mended"
        );
        assert!(run(vec![data(10_000, 1461, 1460)]), "after a resend");
        let partial = vec![data(10_000, 1461, 1460), ack(11_000, 2921)];
        assert!(run(partial), "part of the flight acknowledged");
    }

    /// DST seed 1419500000006 (ours>gvisor): before its SYN,ACK the peer
    /// sent an ACK whose window, scaled, was 81920. In SYN-SENT a segment
    /// without SYN or RST is dropped (RFC 9293 3.10.7.3), so the largest
    /// window the sender saw was the SYN,ACK's.
    #[test]
    fn a_window_dropped_in_syn_sent_is_not_the_largest() {
        let mut s = plain();
        s.conns[0].peer.mode = Mode::Sink;
        let run = |early: bool| {
            let mut ev = vec![seg(&s, 0, true, 0, 0, S, 64_000, 0, Some(1460))];
            if early {
                ev.push(seg(&s, 50, false, 1001, 1, A, 64_000, 0, None));
            }
            ev.extend([
                seg(&s, 100, false, 1000, 1, S | A, 1703, 0, Some(1460)),
                seg(&s, 100, true, 1, 1001, A, 64_000, 0, None),
                // The longest it sends caps the full size: 1000.
                seg(&s, 200, true, 1, 1001, A, 64_000, 1000, None),
                seg(&s, 5000, false, 1001, 1001, A, 1703, 0, None),
                seg(&s, 5000, true, 1001, 1001, A, 64_000, 851, None),
                seg(&s, 5001, false, 1001, 1001, A, 1703, 0, None),
                seg(&s, 5001, true, 1852, 1001, A, 64_000, 851, None),
            ]);
            found(&s, ev)
        };
        assert!(
            !run(false).contains(&"sender-sws"),
            "control: {:?}",
            run(false)
        );
        assert!(!run(true).contains(&"sender-sws"), "{:?}", run(true));
    }

    /// DST seed 1435000014075 (ours>ours): the stack's window was full;
    /// the peer's ACK opening its own window came at RCV.NXT+RCV.WND, which
    /// RFC 9293's test does not take. Its 1 octet was then a zero-window
    /// probe, and the 346 that went when a later ACK opened the window went
    /// behind no short segment.
    #[test]
    fn a_window_at_the_right_edge_may_be_unread() {
        let mut s = plain();
        s.conns[0].peer.mode = Mode::Sink;
        let run = |at: u32| {
            let ev = vec![
                seg(&s, 0, true, 0, 0, S, 737, 0, Some(1460)),
                seg(&s, 100, false, 1000, 1, S | A, 469, 0, Some(1460)),
                seg(&s, 100, true, 1, 1001, A, 737, 0, None),
                seg(&s, 200, true, 1, 1001, A, 737, 469, None),
                seg(&s, 300, false, at, 470, A, 469, 0, None),
                seg(&s, 3000, true, 470, 1001, A, 737, 1, None),
                seg(&s, 3100, false, 1001, 470, A, 469, 0, None),
                seg(&s, 3100, true, 471, 1001, A, 737, 346, None),
            ];
            found(&s, ev)
        };
        assert!(!run(1738).contains(&"sender-sws"), "{:?}", run(1738));
        assert!(
            run(1737).contains(&"sender-sws"),
            "control: an ACK inside the window opened it: {:?}",
            run(1737)
        );
    }

    /// DST seed 1426500002097 (ours>gvisor): the peer's window shut; a pure
    /// ACK past the sender's RCV.NXT with its own window shut (unacceptable,
    /// dropped) and a keep-alive below SND.WL1 carried 372. The sender's
    /// window stayed shut, so its 1 octet was a zero-window probe, and the
    /// 371 that went when the window opened went behind no short segment.
    #[test]
    fn a_window_in_a_segment_the_sender_drops_opens_nothing() {
        let mut s = plain();
        s.conns[0].peer.mode = Mode::Sink;
        let run = |unread: bool| {
            let mut ev = handshake(&s, Some(1460));
            ev.extend([
                seg(&s, 200, true, 1, 1001, A, 64_000, 372, None),
                seg(&s, 300, false, 1001, 373, A, 0, 58, None),
                seg(&s, 310, true, 373, 1001, A, 0, 0, None),
            ]);
            if unread {
                ev.extend([
                    seg(&s, 320, false, 1059, 373, A, 372, 0, None),
                    seg(&s, 3000, false, 1000, 373, A, 372, 1, None),
                ]);
            } else {
                ev.push(seg(&s, 3000, false, 1001, 373, A, 372, 0, None));
            }
            ev.extend([
                seg(&s, 3010, true, 373, 1001, A, 1482, 0, None),
                seg(&s, 3134, true, 373, 1001, A, 1482, 1, None),
                seg(&s, 3290, false, 1001, 373, A, 372, 58, None),
                seg(&s, 3290, true, 374, 1059, A, 1424, 371, None),
            ]);
            found(&s, ev)
        };
        assert!(!run(true).contains(&"sender-sws"), "{:?}", run(true));
        assert!(
            run(false).contains(&"sender-sws"),
            "control: the window opened, 1 octet went short: {:?}",
            run(false)
        );
    }

    /// DST seed 1426500002503 (ours>gvisor): the peer's windows were at
    /// most 626; a forged ACK of what was never sent, and a forged SYN, said
    /// 1024. Linux takes no window from either, so half the largest is 313, and two segments of
    /// 313 are full-sized.
    #[test]
    fn a_blind_ack_s_window_is_not_the_largest() {
        let mut s = plain();
        s.conns[0].peer.mode = Mode::Sink;
        let run = |blind: bool| {
            let mut ev = vec![
                seg(&s, 0, true, 0, 0, S, 64_000, 0, Some(1460)),
                seg(&s, 100, false, 1000, 1, S | A, 512, 0, Some(1460)),
                seg(&s, 100, true, 1, 1001, A, 64_000, 0, None),
                seg(&s, 200, true, 1, 1001, A, 64_000, 512, None),
                seg(&s, 300, false, 1001, 513, A, 626, 0, None),
            ];
            if blind {
                ev.push(seg(&s, 400, false, 1001, 100_513, A, 1024, 0, None));
                ev.push(seg(&s, 450, false, 1200, 0, S, 1024, 0, None));
            }
            ev.extend([
                seg(&s, 500, true, 513, 1001, A, 64_000, 313, None),
                seg(&s, 500, true, 826, 1001, A, 64_000, 313, None),
                seg(&s, 600, false, 1001, 826, A, 313, 0, None),
                seg(&s, 600, false, 1001, 1139, A, 626, 0, None),
                seg(&s, 700, true, 1139, 1001, A, 64_000, 313, None),
                seg(&s, 700, true, 1452, 1001, A, 64_000, 313, None),
            ]);
            found(&s, ev)
        };
        assert!(
            !run(false).contains(&"sender-sws"),
            "control: {:?}",
            run(false)
        );
        assert!(!run(true).contains(&"sender-sws"), "{:?}", run(true));
    }

    #[test]
    fn an_ack_past_a_shut_window_may_be_taken() {
        // DST 1428000000282 (ours>ours): the sender's window is shut; the
        // peer's probe octet is not taken, and its next ACK, one octet past
        // RCV.NXT, acknowledges all that was sent. The sender takes it (RFC
        // 9293 3.10.7.4) and sends a short segment, nothing outstanding.
        let mut s = plain();
        s.conns[0].peer.mode = Mode::Sink;
        let run = |window: u16, seq: u32| {
            let mut ev = handshake(&s, Some(1460));
            ev.push(seg(&s, 200, true, 1, 1001, A, 64_000, 1460, None));
            ev.push(seg(&s, 200, true, 1461, 1001, A, 64_000, 100, None));
            ev.push(seg(&s, 300, false, 1001, 1461, A, 60_000, 0, None));
            ev.push(seg(&s, 400, true, 1561, 1001, A, window, 0, None));
            ev.push(seg(&s, 500, false, 1001, 1461, A, 60_000, 1, None));
            ev.push(seg(&s, 600, true, 1561, 1001, A, window, 0, None));
            ev.push(seg(&s, 700, false, seq, 1561, A, 60_000, 0, None));
            ev.push(seg(&s, 700, true, 1561, 1001, A, window, 10, None));
            found(&s, ev)
        };
        assert!(!run(0, 1002).contains(&"sender-sws"), "{:?}", run(0, 1002));
        // Control: past an open window's edge (one octet, scaled), the ACK
        // is not taken.
        assert!(
            run(1, 1001 + (1 << 15)).contains(&"sender-sws"),
            "{:?}",
            run(1, 1001 + (1 << 15))
        );
    }

    /// DST 1439000061847 (ours>smol): with a window shift of 1 the
    /// sender's true window is up to one octet past what SEG.WND says (RFC
    /// 7323 2.3), so an ACK in a segment one octet past the edge it told
    /// may be taken, and the short segment it acknowledged is no longer
    /// outstanding.
    #[test]
    fn an_ack_in_the_octets_a_scaled_window_leaves_out_is_taken() {
        let mut s = plain();
        s.conns[0].peer.mode = Mode::Sink;
        let run = |peer_seq: u32| {
            let ev = vec![
                seg_opts(
                    &s,
                    0,
                    true,
                    0,
                    0,
                    S,
                    64_000,
                    0,
                    &[2, 4, 5, 0xb4, 3, 3, 1, 1],
                ),
                seg_opts(
                    &s,
                    100,
                    false,
                    1000,
                    1,
                    S | A,
                    60_000,
                    0,
                    &[2, 4, 5, 0xb4, 3, 3, 0, 1],
                ),
                seg(&s, 100, true, 1, 1001, A, 32_000, 0, None),
                seg(&s, 200, true, 1, 1001, A, 32_000, 1460, None),
                seg(&s, 200, true, 1461, 1001, A, 32_000, 100, None),
                // The edge told: 1001 + 10 << 1 = 1021.
                seg(&s, 250, true, 1561, 1001, A, 10, 0, None),
                seg(&s, 5000, false, peer_seq, 1561, A, 60_000, 0, None),
                seg(&s, 5000, true, 1561, 1001, A, 10, 1460, None),
                seg(&s, 5000, true, 3021, 1001, A, 10, 10, None),
            ];
            found(&s, ev)
        };
        assert!(!run(1022).contains(&"sender-sws"), "{:?}", run(1022));
        assert!(run(1023).contains(&"sender-sws"), "control: past the slack");
    }

    #[test]
    fn a_small_segment_with_data_outstanding_and_nagle_on_is_sender_sws() {
        let mut s = plain();
        s.conns[0].peer.mode = Mode::Sink;
        let mut ev = handshake(&s, Some(1460));
        ev.push(seg(&s, 200, true, 1, 1001, A, 64_000, 1460, None));
        ev.push(seg(&s, 200, true, 1461, 1001, A, 64_000, 100, None));
        // An ACK of the first segment; the short second still outstanding
        // (Linux's tcp_minshall_check).
        ev.push(seg(&s, 5000, false, 1001, 1461, A, 60_000, 0, None));
        ev.push(seg(&s, 5000, true, 1561, 1001, A, 64_000, 10, None));
        assert!(found(&s, ev.clone()).contains(&"sender-sws"));
        // A blind ACK of what was never sent moves no SND.UNA (RFC 9293
        // 3.10.7.4; 1422000007639).
        let mut blind = ev.clone();
        blind.insert(
            blind.len() - 2,
            seg(&s, 300, false, 1001, 200_000, A, 60_000, 0, None),
        );
        assert!(found(&s, blind).contains(&"sender-sws"), "a blind ACK");
        // Control: behind full segments only, a short one goes at once, as
        // Linux sends a write of 30 behind two unacknowledged full ones.
        let mut full = handshake(&s, Some(1460));
        full.push(seg(&s, 200, true, 1, 1001, A, 64_000, 1460, None));
        full.push(seg(&s, 200, true, 1461, 1001, A, 64_000, 1460, None));
        full.push(seg(&s, 5000, false, 1001, 1461, A, 60_000, 0, None));
        full.push(seg(&s, 5000, true, 2921, 1001, A, 64_000, 10, None));
        assert!(!found(&s, full).contains(&"sender-sws"), "behind full ones");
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

    /// DST seed 1422000007639: the stack's segments are at most 367 octets,
    /// below the peer's MSS; once it has a SACK block to send, its 12 octets
    /// leave 355 for text, and 355 and a short 35 go together, the 355 a
    /// full-sized segment (Linux `tcp_current_mss`).
    #[test]
    fn a_segment_full_with_its_options_is_full_sized() {
        let mut s = plain();
        s.conns[0].peer.mode = Mode::Sink;
        let sack = [1, 1, 5, 10, 0, 0, 3, 0xe9, 0, 0, 5, 0xe9];
        let run = |first: usize| {
            let mut ev = handshake(&s, Some(1460));
            // Its largest segment: 367, below the peer's MSS.
            ev.push(seg(&s, 200, true, 1, 1001, A, 64_000, 367, None));
            ev.push(seg(&s, 5000, false, 1001, 368, A, 64_000, 0, None));
            let second = 368 + first as u32;
            ev.push(seg_opts(&s, 6000, true, 368, 1001, A, 64_000, first, &sack));
            ev.push(seg_opts(&s, 6000, true, second, 1001, A, 64_000, 35, &sack));
            found(&s, ev)
        };
        assert!(!run(355).contains(&"sender-sws"), "{:?}", run(355));
        assert!(
            run(350).contains(&"sender-sws"),
            "control: 350 and 12 is short"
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
    fn an_incarnation_starts_with_the_syn_its_syn_ack_answers() {
        // 1410000084125 (ours>smol): the half-open row is given up, the
        // peer's SYN (MSS 13) comes again, and a new SYN,ACK answers it.
        let s = plain();
        let sa = flag::SYN | A;
        let events = vec![
            seg(&s, 1, false, 1000, 0, flag::SYN, 446, 0, Some(13)),
            seg(&s, 1, true, 5000, 1001, sa, 507, 0, Some(1460)),
            seg(&s, 3000, false, 1000, 0, flag::SYN, 446, 0, Some(13)),
            seg(&s, 3000, true, 9000, 1001, sa, 507, 0, Some(1460)),
        ];
        let segs = conn_segments(&s, &outcome(events), 0);
        let incs = incarnations(&segs);
        assert_eq!(incs.len(), 2);
        assert_eq!(agreed(incs[1]).peer_mss, Some(13));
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
        assert!(found(&s, ev.clone()).contains(&"cwnd-growth"));
        // 300007246403 (ours>ours): our answer to a forged SYN acknowledges
        // a number far past the peer's text. The peer's ACK still counts.
        let forged = |mut ev: Vec<crate::monitor::Event>| {
            ev.insert(2, seg(&s, 100, true, 0, 90_001, S | A, 64_000, 0, None));
            found(&s, ev).contains(&"cwnd-growth")
        };
        let mut allowed = handshake(&s, Some(1460));
        send(&mut allowed, 200, 1, 3);
        allowed.push(seg(&s, 5000, false, 1001, 1461, A, 60_000, 0, None));
        send(&mut allowed, 5000, 1 + 3 * 1460, 2);
        // The peer's text and its ACK in one segment.
        allowed.push(seg(&s, 6000, false, 1001, 2921, A, 60_000, 10, None));
        send(&mut allowed, 6000, 1 + 5 * 1460, 2);
        assert!(!forged(allowed));
        assert!(forged(ev), "control: a flight past the allowance");
    }

    /// `rfc/tcp/DEVIATIONS.md`, "Slow start grows by all that an ACK
    /// acknowledges": ten segments, all acknowledged by one ACK, let twenty go,
    /// where RFC 5681 3.1 lets eleven go.
    #[test]
    fn one_ack_of_ten_segments_lets_twenty_go_and_not_one_more() {
        let s = plain();
        let broken = |segments: u32| {
            let data = |at, k: u32| seg(&s, at, true, 1 + k * 1460, 1001, A, 64_000, 1460, None);
            let mut ev = handshake(&s, Some(1460));
            ev.extend((0..10).map(|k| data(200, k)));
            ev.push(seg(&s, 5000, false, 1001, 14_601, A, 60_000, 0, None));
            ev.extend((10..10 + segments).map(|k| data(5000, k)));
            let mut rules = found(&s, ev);
            rules.retain(|r| r.starts_with("cwnd-growth"));
            rules
        };
        assert_eq!(broken(11), Vec::<&str>::new());
        assert_eq!(broken(12), ["cwnd-growth"]);
        assert_eq!(broken(20), ["cwnd-growth"]);
        assert_eq!(broken(21), ["cwnd-growth", "cwnd-growth-octets"]);
    }

    /// RFC 8985 7.3: past cwnd one segment may go as a tail loss probe, with SACK
    /// and two round trips and 2 ms (less a tick) after the last.
    #[test]
    fn a_tail_loss_probe_of_new_data_is_no_cwnd_growth() {
        let s = plain();
        let broken = |sack: bool, at: i64, segments: u32| {
            let on: &[u8] = if sack { &[1, 1, 4, 2] } else { &[] };
            let mss = [&[2, 4, 5, 180], on].concat();
            let data = |at, k: u32| seg(&s, at, true, 1 + k * 1460, 1001, A, 64_000, 1460, None);
            let mut ev = vec![
                seg_opts(&s, 0, true, 0, 0, S, 64_000, 0, &mss),
                seg_opts(&s, 100, false, 1000, 1, S | A, 60_000, 0, &mss),
                seg(&s, 100, true, 1, 1001, A, 64_000, 0, None),
            ];
            ev.extend((0..3).map(|k| data(200, k)));
            ev.push(seg(&s, 5000, false, 1001, 1461, A, 60_000, 0, None));
            ev.extend((3..5).map(|k| data(5000, k)));
            ev.extend((5..5 + segments).map(|k| data(at, k)));
            found(&s, ev).contains(&"cwnd-growth")
        };
        assert!(!broken(true, 7_000, 1));
        assert!(broken(true, 7_000, 2), "control: two");
        assert!(broken(true, 5_900, 1), "control: too soon");
        assert!(broken(false, 7_000, 1), "control: no SACK");
    }

    /// RFC 8985 7.3: no new probe while `TLP.end_seq` is set, which an ACK at the
    /// last one's end ends. The sixth segment is a probe; the peer acknowledges
    /// `acked` of them, cwnd (five segments) goes, and then one more.
    #[test]
    fn a_second_tail_loss_probe_takes_an_ack_at_the_end_of_the_first() {
        let s = plain();
        let broken = |acked: u32| {
            let mss = [2, 4, 5, 180, 1, 1, 4, 2];
            let data = |at, k: u32| seg(&s, at, true, 1 + k * 1460, 1001, A, 64_000, 1460, None);
            let ack = |at, k: u32| seg(&s, at, false, 1001, 1 + k * 1460, A, 60_000, 0, None);
            let mut ev = vec![
                seg_opts(&s, 0, true, 0, 0, S, 64_000, 0, &mss),
                seg_opts(&s, 100, false, 1000, 1, S | A, 60_000, 0, &mss),
                seg(&s, 100, true, 1, 1001, A, 64_000, 0, None),
            ];
            ev.extend((0..3).map(|k| data(200, k)));
            ev.push(ack(5000, 1));
            ev.extend((3..5).map(|k| data(5000, k)));
            ev.push(data(7000, 5));
            ev.push(ack(9000, acked));
            ev.extend((6..acked + 5).map(|k| data(9000, k)));
            ev.push(data(12_000, acked + 5));
            found(&s, ev).contains(&"cwnd-growth")
        };
        assert!(!broken(6));
        assert!(broken(5), "control: the probe itself is not acknowledged");
        assert!(broken(2), "control: one older segment is");
    }

    /// 500100000003 (ours>ours): an ACK moves SND.UNA by a segment and
    /// `SACKs` one more, so cwnd is 5 * 1460 at most and pipe 2 * 1460.
    #[test]
    fn with_sack_new_data_past_cwnd_less_pipe_is_cwnd_growth() {
        let s = plain();
        let run = |permitted: bool, sacked: u32, segments: std::ops::Range<u32>| {
            let on: &[u8] = if permitted { &[1, 1, 4, 2] } else { &[] };
            let mss = [&[2, 4, 5, 180], on].concat();
            let mut block = vec![1, 1, 5, 10];
            block.extend_from_slice(&2921u32.to_be_bytes());
            block.extend_from_slice(&(2921 + sacked).to_be_bytes());
            let data = |at, k: u32| seg(&s, at, true, 1 + k * 1460, 1001, A, 64_000, 1460, None);
            let mut ev = vec![
                seg_opts(&s, 0, true, 0, 0, S, 64_000, 0, &mss),
                seg_opts(&s, 100, false, 1000, 1, S | A, 60_000, 0, &mss),
                seg(&s, 100, true, 1, 1001, A, 64_000, 0, None),
            ];
            ev.extend((0..3).map(|k| data(200, k)));
            ev.push(seg_opts(&s, 5000, false, 1001, 1461, A, 60_000, 0, &block));
            let end = 1 + segments.end * 1460;
            ev.extend(segments.map(|k| data(5000, k)));
            // The FIN takes no room from cwnd.
            ev.push(seg(
                &s,
                5000,
                true,
                end,
                1001,
                A | flag::FIN,
                64_000,
                0,
                None,
            ));
            found(&s, ev).contains(&"cwnd-growth")
        };
        assert!(!run(true, 1460, 3..6), "cwnd less pipe is three segments");
        assert!(run(true, 1460, 3..7), "control: a fourth");
        assert!(
            run(true, 1000, 3..6),
            "control: 460 octets short of a third"
        );
        assert!(run(true, 1460, 7..8), "control: past octets never sent");
    }

    /// 500100002864, 500100005047: a Packet Too Big cuts the initial window
    /// of three segments, all of it goes again in segments that fit, and the
    /// first new block lets one more go only where cwnd, now three of those,
    /// has room for it.
    #[test]
    fn after_a_packet_too_big_cwnd_is_that_many_smaller_segments() {
        let s = plain();
        let mss = [2, 4, 5, 180, 1, 1, 4, 2];
        let run = |told: bool, sacked: u32| {
            let data = |at, from: u32, len: u32| {
                seg(&s, at, true, from, 1001, A, 64_000, len as usize, None)
            };
            let mut ev = vec![
                seg_opts(&s, 0, true, 0, 0, S, 64_000, 0, &mss),
                seg_opts(&s, 100, false, 1000, 1, S | A, 60_000, 0, &mss),
                seg(&s, 100, true, 1, 1001, A, 64_000, 0, None),
            ];
            ev.extend((0..3).map(|k| data(200, 1 + k * 1460, 1460)));
            if told {
                let mut cut = ev[3].clone();
                let packet = frames::icmp_error(
                    peer_ip(false),
                    subject_ip(false),
                    (3, 4),
                    1400,
                    &cut.frame[14..],
                );
                cut.frame.truncate(14);
                cut.frame.extend_from_slice(&packet);
                (cut.time_us, cut.sent, cut.direction) = (201, false, Direction::In);
                ev.push(cut);
                ev.extend((0..3).map(|k| data(201, 1 + k * 1360, 1360)));
                ev.push(data(201, 4081, 300));
            }
            let mut block = vec![1, 1, 5, 10];
            block.extend_from_slice(&1361u32.to_be_bytes());
            block.extend_from_slice(&(1361 + sacked).to_be_bytes());
            ev.push(seg_opts(&s, 5000, false, 1001, 1, A, 60_000, 0, &block));
            ev.push(data(5000, 4381, 1360));
            found(&s, ev).contains(&"cwnd-growth")
        };
        assert!(!run(true, 1660), "4080 - 2720 is one segment");
        assert!(run(true, 1659), "control: an octet less");
        assert!(!run(false, 1659), "no cut, no ACK of new data: not judged");
    }

    /// 300067002714 (ours>smol): text first sent after a Packet Too Big goes
    /// again by the timer. That is a loss repaired, and two new segments may
    /// follow its ACK (F-RTO, RFC 5682 2.1); nothing is judged from there.
    #[test]
    fn a_resend_of_text_sent_after_a_packet_too_big_is_a_loss_repaired() {
        let s = plain();
        let mss = [2, 4, 5, 180, 1, 1, 4, 2];
        let data = |at, from: u32, len| seg(&s, at, true, from, 1001, A, 64_000, len, None);
        let run = |is_resent: bool| {
            let mut ev = vec![
                seg_opts(&s, 0, true, 0, 0, S, 64_000, 0, &mss),
                seg_opts(&s, 100, false, 1000, 1, S | A, 60_000, 0, &mss),
                seg(&s, 100, true, 1, 1001, A, 64_000, 0, None),
            ];
            ev.extend((0..3).map(|k| data(200, 1 + k * 1460, 1460)));
            let mut cut = ev[3].clone();
            let packet = frames::icmp_error(
                peer_ip(false),
                subject_ip(false),
                (3, 4),
                1400,
                &cut.frame[14..],
            );
            cut.frame.truncate(14);
            cut.frame.extend_from_slice(&packet);
            (cut.time_us, cut.sent, cut.direction) = (201, false, Direction::In);
            ev.push(cut);
            ev.extend((0..3).map(|k| data(201, 1 + k * 1360, 1360)));
            ev.push(data(201, 4081, 300));
            ev.push(seg(&s, 5000, false, 1001, 4381, A, 60_000, 0, None));
            ev.extend((0..4).map(|k| data(5000, 4381 + k * 1360, 1360)));
            // A tail loss probe, then the timer.
            ev.push(data(30_000, 9821, 1360));
            if is_resent {
                ev.push(data(230_000, 4381, 1360));
            }
            ev.push(seg(&s, 235_000, false, 1001, 5741, A, 60_000, 0, None));
            ev.extend((0..2).map(|k| data(235_000, 11_181 + k * 1360, 1360)));
            found(&s, ev).contains(&"cwnd-growth")
        };
        assert!(!run(true));
        assert!(run(false), "control: no loss repaired");
    }

    /// 300021641461 (ours>smol): a Packet Too Big in the handshake makes the
    /// initial window three segments of 1452, and one after the first flight
    /// cuts it to three of 1240. One ACK lets a fourth of those out.
    #[test]
    fn a_packet_too_big_before_any_text_sets_the_initial_window() {
        let s = plain();
        let data = |at, from: u32, len: usize| seg(&s, at, true, from, 1001, A, 64_000, len, None);
        let too_big = |at, mtu, refused: &crate::monitor::Event| {
            let mut told = refused.clone();
            let packet = frames::icmp_error(
                peer_ip(false),
                subject_ip(false),
                (3, 4),
                mtu,
                &told.frame[14..],
            );
            told.frame.truncate(14);
            told.frame.extend_from_slice(&packet);
            (told.time_us, told.sent, told.direction) = (at, false, Direction::In);
            told
        };
        let run = |segments: u32| {
            let syn = seg(&s, 0, true, 0, 0, S, 64_000, 0, Some(1460));
            let early = too_big(50, 1492, &syn);
            let mut ev = vec![
                syn,
                early,
                seg(&s, 100, false, 1000, 1, S | A, 60_000, 0, Some(8960)),
                seg(&s, 100, true, 1, 1001, A, 64_000, 0, None),
            ];
            ev.extend((0..3).map(|k| data(200, 1 + k * 1452, 1452)));
            ev.push(too_big(201, 1280, &ev[4]));
            ev.extend((0..3).map(|k| data(201, 1 + k * 1240, 1240)));
            ev.push(seg(&s, 5000, false, 1001, 3721, A, 60_000, 0, None));
            ev.push(data(5000, 3721, 636));
            ev.extend((0..segments).map(|k| data(5000, 4357 + k * 1240, 1240)));
            found(&s, ev).contains(&"cwnd-growth")
        };
        assert!(!run(3), "4356 of the 4960 cwnd may be");
        assert!(run(4), "control: a segment more");
    }

    /// 300018655610: without SACK, a Packet Too Big leaves more outstanding
    /// than cwnd. Each of the first two duplicate ACKs lets one new segment
    /// go, up to cwnd and two segments.
    #[test]
    fn after_a_packet_too_big_a_duplicate_ack_lets_one_segment_go() {
        let s = plain();
        let run = |mtu: u32, flights: &[&[u32]]| {
            let size = mtu - 40;
            let data = |at, from: u32, len: u32| {
                seg(&s, at, true, from, 1001, A, 64_000, len as usize, None)
            };
            let mut ev = handshake(&s, Some(1460));
            ev.extend((0..3).map(|k| data(200, 1 + k * 1460, 1460)));
            let mut cut = ev[3].clone();
            let packet = frames::icmp_error(
                peer_ip(false),
                subject_ip(false),
                (3, 4),
                mtu,
                &cut.frame[14..],
            );
            cut.frame.truncate(14);
            cut.frame.extend_from_slice(&packet);
            (cut.time_us, cut.sent, cut.direction) = (201, false, Direction::In);
            ev.push(cut);
            ev.extend((0..3).map(|k| data(201, 1 + k * size, size)));
            let (mut at, mut next) = (5000, 4381);
            for flight in flights {
                ev.push(seg(&s, at, false, 1001, 1, A, 60_000, 0, None));
                for &len in *flight {
                    ev.push(data(at, next, len));
                    next += len;
                }
                at += 1;
            }
            found(&s, ev).contains(&"cwnd-growth")
        };
        // cwnd is 3 * 1360.
        assert!(!run(1400, &[&[1360]]));
        assert!(!run(1400, &[&[1360], &[1060]]), "cwnd and two segments");
        assert!(run(1400, &[&[1360], &[1061]]), "control: an octet more");
        assert!(run(1400, &[&[1360, 500]]), "control: two on one ACK");
        // cwnd is 3 * 960, and 4380 octets are out.
        assert!(run(1000, &[&[960]]), "control: past cwnd and two segments");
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
    #[allow(
        clippy::too_many_lines,
        reason = "one flight, read with each thing that makes an ACK no duplicate"
    )]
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
        // The segment at `una` is lost.
        let lost = |una: u32| {
            let mut ev = ev.clone();
            for at in [4999, 5000, 5001, 5002] {
                ev.push(seg(&s, at, false, 1001, una, A, 60_000, 0, None));
            }
            ev
        };
        let resent = |una: u32, at: i64| {
            let mut ev = lost(una);
            ev.push(seg(&s, at, true, una, 1001, A, 64_000, 1460, None));
            found(&s, ev)
        };
        assert!(resent(1461, 1_200_000).contains(&"no-fast-retransmit"));
        assert!(
            !resent(1461, 5002).contains(&"no-fast-retransmit"),
            "control"
        );
        let shut = |at: i64| {
            let mut ev = lost(1461);
            ev.push(seg(&s, at, false, 1001, 1461, A, 0, 0, None));
            ev.push(seg(&s, 1_200_000, true, 1461, 1001, A, 64_000, 1, None));
            found(&s, ev)
        };
        assert!(!shut(5002).contains(&"no-fast-retransmit"), "shut at once");
        assert!(shut(6000).contains(&"no-fast-retransmit"), "shut later");
        // 300008195477 (ours>smol): duplicates with a window of 0 come before
        // the ACK of all that was sent, and three more after it. The third of
        // the first ones set recover, and that ACK only reaches it.
        let reopened = |zeros: i64| {
            let mut ev = ev.clone();
            for k in 0..=zeros {
                ev.push(seg(&s, 3000 + k, false, 1001, 1461, A, 0, 0, None));
            }
            ev.push(seg(&s, 4000, false, 1001, 7301, A, 60_000, 0, None));
            ev.push(seg(&s, 4000, true, 7301, 1001, A, 64_000, 1460, None));
            for at in [5000, 5001, 5002] {
                ev.push(seg(&s, at, false, 1001, 7301, A, 60_000, 0, None));
            }
            ev.push(seg(&s, 1_200_000, true, 7301, 1001, A, 64_000, 1460, None));
            found(&s, ev).contains(&"no-fast-retransmit")
        };
        assert!(!reopened(3));
        assert!(reopened(2), "control: two duplicates start no recovery");
        // The connection's first segment: the ACK covers our SYN alone,
        // which is recover (RFC 6582 3.2 steps 1 and 2; 903000010373).
        assert!(!resent(1, 1_200_000).contains(&"no-fast-retransmit"));
        // 1300000002257 (ours>smol): the duplicates change places on the
        // way, and the older ones are dropped for their timestamps.
        let stamped = |vals: [u8; 4]| {
            let mut ev = ev.clone();
            for (k, val) in vals.into_iter().enumerate() {
                let ts = [1, 1, 8, 10, 0, 0, 0, val, 0, 0, 0, 9];
                let at = 4999 + k as i64;
                ev.push(seg_opts(&s, at, false, 1001, 1461, A, 60_000, 0, &ts));
            }
            ev.push(seg(&s, 1_200_000, true, 1461, 1001, A, 64_000, 1460, None));
            found(&s, ev)
        };
        assert!(stamped([5, 6, 7, 8]).contains(&"no-fast-retransmit"));
        // 300002640274 (ours>smol): our window is shut, the peer probes it
        // with one octet, which is not taken; its duplicate ACKs that follow
        // keep the old sequence number and count.
        let probed = |window: u16| {
            let mut ev = ev.clone();
            ev.push(seg(&s, 4000, true, 1 + 5 * 1460, 1001, A, window, 0, None));
            ev.push(seg(&s, 4500, false, 1001, 1461, A, 60_000, 1, None));
            for at in [4999, 5000, 5001, 5002] {
                ev.push(seg(&s, at, false, 1001, 1461, A, 60_000, 0, None));
            }
            ev.push(seg(&s, 1_200_000, true, 1461, 1001, A, window, 1460, None));
            found(&s, ev)
        };
        assert!(probed(0).contains(&"no-fast-retransmit"));
        // Control: into an open window the octet is taken, and the old
        // number makes them unacceptable.
        assert!(!probed(64_000).contains(&"no-fast-retransmit"));
        // 1400000165010 (ours>smol): our window is 0, and the duplicate
        // ACKs carry a SEQ past RCV.NXT: not acceptable, not counted.
        let past = |seq: u32| {
            let mut ev = ev.clone();
            ev.push(seg(&s, 4000, true, 1 + 5 * 1460, 1001, A, 0, 0, None));
            for at in [4999, 5000, 5001, 5002] {
                ev.push(seg(&s, at, false, seq, 1461, A, 60_000, 0, None));
            }
            ev.push(seg(&s, 1_200_000, true, 1461, 1001, A, 0, 1460, None));
            found(&s, ev)
        };
        assert!(past(1001).contains(&"no-fast-retransmit"));
        assert!(!past(1500).contains(&"no-fast-retransmit"));
        // 1410000034156 (ours>smol): the peer's text goes past the window of
        // 216, which ends what is taken of it; its next ACKs carry the SEQ
        // after all of it, past the window too.
        let over = |seq: u32| {
            let mut ev = ev.clone();
            ev.push(seg(&s, 4000, true, 1 + 5 * 1460, 1001, A, 216, 0, None));
            ev.push(seg(&s, 4500, false, 1001, 1461, A, 60_000, 480, None));
            ev.push(seg(&s, 4500, true, 1 + 5 * 1460, 1217, A, 127, 0, None));
            for at in [4999, 5000, 5001, 5002] {
                ev.push(seg(&s, at, false, seq, 1461, A, 60_000, 0, None));
            }
            ev.push(seg(&s, 1_200_000, true, 1461, 1217, A, 127, 1460, None));
            found(&s, ev)
        };
        assert!(over(1217).contains(&"no-fast-retransmit"), "control");
        assert!(!over(1481).contains(&"no-fast-retransmit"));
        // 300005073171 (ours>smol): our window is 100, and the peer's ACKs
        // carry SEQ = RCV.NXT + RCV.WND, the right edge: acceptable, as in
        // Linux `tcp_sequence` and rfc/tcp/DEVIATIONS.md.
        let edge = |seq: u32| {
            let mut ev = ev.clone();
            ev.push(seg(&s, 4000, true, 1 + 5 * 1460, 1001, A, 100, 0, None));
            for at in [4999, 5000, 5001, 5002] {
                ev.push(seg(&s, at, false, seq, 1461, A, 60_000, 0, None));
            }
            ev.push(seg(&s, 1_200_000, true, 1461, 1001, A, 100, 1460, None));
            found(&s, ev)
        };
        assert!(edge(1101).contains(&"no-fast-retransmit"));
        assert!(!edge(1102).contains(&"no-fast-retransmit"), "control");
        assert!(!stamped([5, 8, 6, 7]).contains(&"no-fast-retransmit"));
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

    /// A receiver that takes at most a budget of frames a poll (Linux's
    /// NAPI budget, Fictionet's 64) leaves later arrivals in its device;
    /// the ACK its poll sends answers the last frame it took, not an
    /// arrival still waiting (RFC 2018 4: the segment that triggered the
    /// ACK). 15000597: 400 frames at one instant, a copy of one alone at
    /// the next.
    #[test]
    fn an_arrival_left_in_the_device_owes_no_first_sack_block() {
        let s = plain();
        let sp = vec![2, 4, 5, 0xb4, 4, 2, 1, 1];
        let block = |l: u32, r: u32| {
            let mut o = vec![1, 1, 5, 10];
            o.extend_from_slice(&l.to_be_bytes());
            o.extend_from_slice(&r.to_be_bytes());
            o
        };
        let ev = vec![
            seg_opts(&s, 0, true, 0, 0, S, 64_000, 0, &sp),
            seg_opts(&s, 100, false, 1000, 1, S | A, 60_000, 0, &sp),
            seg(&s, 100, true, 1, 1001, A, 64_000, 0, None),
            seg(&s, 1000, false, 2461, 1, A, 60_000, 1460, None),
            seg_opts(&s, 1000, true, 1, 1001, A, 64_000, 0, &block(5000, 6000)),
            seg_opts(&s, 1500, true, 1, 1001, A, 64_000, 0, &block(2461, 3921)),
        ];
        let rules = |deferred: Vec<i64>| -> Vec<&'static str> {
            let mut o = outcome(ev.clone());
            o.rx_deferred = deferred;
            round14_rules(&s, &o).iter().map(|f| f.rule).collect()
        };
        assert!(!rules(vec![1000]).contains(&"sack-first-block"));
        assert!(rules(Vec::new()).contains(&"sack-first-block"), "control");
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

    /// DST 1439000002926 (ours>ours): with SACK on, an ACK with no SACK
    /// block after text above a gap says the receiver dropped it; the text
    /// that then comes at RCV.NXT fills no gap, and its ACK may wait.
    #[test]
    fn text_an_ack_without_sack_disowns_leaves_no_gap_to_fill() {
        let s = plain();
        let opts = |syn: bool, sack: Option<(u32, u32)>| {
            let mut o = if syn {
                vec![2, 4, 5, 0xb4, 4, 2]
            } else {
                vec![]
            };
            if let Some((l, r)) = sack {
                o.extend_from_slice(&[1, 1, 5, 10]);
                o.extend_from_slice(&l.to_be_bytes());
                o.extend_from_slice(&r.to_be_bytes());
            }
            o
        };
        let data = |at: i64, seq: u32| {
            seg_opts(&s, at, false, seq, 1, A, 60_000, 1460, &opts(false, None))
        };
        let ack = |at: i64, ack: u32, sack: Option<(u32, u32)>| {
            seg_opts(&s, at, true, 1, ack, A, 64_000, 0, &opts(false, sack))
        };
        let run = |sack: Option<(u32, u32)>| {
            found(
                &s,
                vec![
                    seg_opts(&s, 0, true, 0, 0, S, 64_000, 0, &opts(true, None)),
                    seg_opts(&s, 100, false, 1000, 1, S | A, 60_000, 0, &opts(true, None)),
                    ack(100, 1001, None),
                    // Above a gap: held and shown, or dropped.
                    data(1000, 2461),
                    ack(1000, 1001, sack),
                    // At RCV.NXT; its ACK waits 99 ms.
                    data(2000, 1001),
                    ack(101_000, 2461, None),
                ],
            )
        };
        assert!(!run(None).contains(&"ack-not-prompt"));
        assert!(
            run(Some((2461, 3921))).contains(&"ack-not-prompt"),
            "control"
        );
    }

    #[test]
    fn data_discarded_by_paws_leaves_no_gap_to_fill() {
        // 1410000122631 (ours>smol): text with TSval 300 is taken and its
        // ACK waits; text above a gap with TSval 250 is discarded (RFC 7323
        // 5.3); what comes next in order fills no gap, so its ACK may wait.
        let s = plain();
        let opts = |val: u32, echo: u32, syn: bool| {
            let mut o = if syn {
                vec![2, 4, 5, 0xb4, 1, 1]
            } else {
                vec![1, 1]
            };
            o.extend_from_slice(&[8, 10]);
            o.extend_from_slice(&val.to_be_bytes());
            o.extend_from_slice(&echo.to_be_bytes());
            o
        };
        let run = |above: u32| {
            let data = |at: i64, seq: u32, val: u32| {
                let o = opts(val, 6, false);
                seg_opts(&s, at, false, seq, 1, A, 60_000, 1460, &o)
            };
            let ack = |at: i64, ack: u32, echo: u32| {
                let o = opts(7, echo, false);
                seg_opts(&s, at, true, 1, ack, A, 64_000, 0, &o)
            };
            let syn = opts(5, 0, true);
            let syn_ack = opts(100, 5, true);
            found(
                &s,
                vec![
                    seg_opts(&s, 0, true, 0, 0, S, 64_000, 0, &syn),
                    seg_opts(&s, 100, false, 1000, 1, S | A, 60_000, 0, &syn_ack),
                    ack(100, 1001, 100),
                    data(1000, 1001, 300),
                    data(5000, 3921, above),
                    ack(5000, 2461, 300),
                    data(10_000, 2461, 400),
                    ack(100_000, 3921, 400),
                ],
            )
        };
        assert!(!run(250).contains(&"ack-not-prompt"));
        assert!(run(350).contains(&"ack-not-prompt"), "control");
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
    fn an_empty_ack_below_rcv_nxt_is_not_read_and_the_next_ones_count() {
        // 300210222061 (ours>freertos): 3 octets came, then an ACK of all
        // from before them, then two ACKs of a part each.
        let over = |octets: usize| {
            let s = plain();
            let mut events = handshake(&s, Some(1460));
            let data = |at, k: u32| seg(&s, at, true, 1 + k * 1460, 1001, A, 64_000, 1460, None);
            events.extend((0..3).map(|k| data(1000, k)));
            if octets > 0 {
                events.push(seg(&s, 2000, false, 1001, 1, A, 60_000, octets, None));
            }
            let next = 1001 + octets as u32;
            events.push(seg(&s, 2001, false, 1001, 4381, A, 60_000, 0, None));
            events.push(seg(&s, 2002, false, next, 1461, A, 60_000, 0, None));
            events.push(seg(&s, 2003, false, next, 4381, A, 60_000, 0, None));
            events.extend((3..8).map(|k| data(2004, k)));
            found(&s, events).contains(&"cwnd-growth")
        };
        assert!(!over(3), "3 segments and 2 ACKs: 5");
        assert!(over(0), "control: no text came, and the ACK of all is read");
    }

    #[test]
    fn a_window_on_an_ack_of_what_was_never_sent_is_not_read() {
        // 300040022579 (ours>gvisor): the peer's windows are 512 at most, and
        // a forged segment that acknowledges unsent text says 131072.
        let windows = |ack: u32| {
            let s = plain();
            let events = [
                seg(&s, 0, true, 0, 0, S, 64_000, 0, Some(1440)),
                seg(&s, 100, false, 1000, 1, S | A, 512, 0, Some(1440)),
                seg(&s, 200, true, 1, 1001, A, 64_000, 512, None),
                seg(&s, 300, false, 1001, ack, A, 1024, 0, None),
            ];
            let segs = conn_segments(&s, &outcome(events.to_vec()), 0);
            let heard = windows_read(&segs, Agreed::default());
            heard.iter().map(|w| w.1).collect::<Vec<_>>()
        };
        assert_eq!(windows(514), [512]);
        assert_eq!(
            windows(513),
            [512, 1024],
            "control: an ACK of what was sent"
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

    /// 846749 (smol>smol): two segments come in one instant and the ACK of
    /// the first leaves alone, so the second is still unread when the next
    /// one comes. The ACK of all three has nothing to report in a block.
    #[test]
    fn an_ack_of_everything_that_came_owes_no_sack_block() {
        let s = plain();
        let sp = vec![2, 4, 5, 0xb4, 4, 2, 1, 1];
        let run = |last_ack: u32| {
            let mut ev = vec![
                seg_opts(&s, 0, true, 0, 0, S, 64_000, 0, &sp),
                seg_opts(&s, 100, false, 1000, 1, S | A, 60_000, 0, &sp),
                seg(&s, 100, true, 1, 1001, A, 64_000, 0, None),
                seg(&s, 1000, false, 1001, 1, A, 60_000, 1460, None),
                seg(&s, 1000, false, 3921, 1, A, 60_000, 1460, None),
                seg(&s, 1000, true, 1, 3921, A, 64_000, 0, None),
                seg(&s, 2000, false, 5381, 1, A, 60_000, 1228, None),
                seg(&s, 2000, true, 1, last_ack, A, 64_000, 0, None),
            ];
            ev.push(seg(&s, 9000, true, 1, 6609, A, 64_000, 0, None));
            found(&s, ev).contains(&"sack-missing")
        };
        assert!(!run(6609));
        assert!(run(3921), "control: the same ACK as before and no block");
    }

    /// 300010333424 (smol>smol): a window update leaves before the ACK that
    /// answers the arrival, at the same instant.
    #[test]
    fn a_window_update_before_the_answer_is_not_the_answer() {
        let s = plain();
        let sp = vec![2, 4, 5, 0xb4, 4, 2, 1, 1];
        let block = |l: u32, r: u32| {
            let mut o = vec![1, 1, 5, 10];
            o.extend_from_slice(&l.to_be_bytes());
            o.extend_from_slice(&r.to_be_bytes());
            o
        };
        let run = |at: i64| {
            let ack =
                |at, window, l, r| seg_opts(&s, at, true, 1, 1001, A, window, 0, &block(l, r));
            let ev = vec![
                seg_opts(&s, 0, true, 0, 0, S, 64_000, 0, &sp),
                seg_opts(&s, 100, false, 1000, 1, S | A, 60_000, 0, &sp),
                seg(&s, 100, true, 1, 1001, A, 62_000, 0, None),
                seg(&s, 900, false, 3921, 1, A, 60_000, 1460, None),
                ack(900, 62_000, 3921, 5381),
                seg(&s, 1000, false, 2461, 1, A, 60_000, 1460, None),
                ack(1000, 64_000, 3921, 5381),
                ack(at, 64_000, 2461, 5381),
            ];
            found(&s, ev).contains(&"sack-first-block")
        };
        assert!(!run(1000));
        assert!(run(1500), "control: the block comes only with a later ACK");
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
        // An earlier short segment is still outstanding (Linux's
        // tcp_minshall_check).
        let mut ev = handshake(&s, Some(1460));
        ev.push(seg(&s, 200, true, 1, 1001, A, 64_000, 1460, None));
        ev.push(seg(&s, 200, true, 1461, 1001, A, 64_000, 100, None));
        ev.push(seg(&s, 5000, false, 1001, 1461, A, 60_000, 0, None));
        ev.push(seg(&s, 5000, true, 1561, 1001, A, 64_000, 293, None));
        let mut ok = ev.clone();
        ok.push(seg(
            &s,
            5000,
            true,
            1854,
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
    #[allow(
        clippy::too_many_lines,
        reason = "the ways a SYN waits for the peer's address, with their controls"
    )]
    fn a_syn_that_waited_for_the_address_is_sent_again_by_its_own_clock() {
        // 1413000000000: the SYN made at 0 waits in the link for the peer's
        // address and goes at 2,873 us; its timer, started with it as on
        // Linux, sends it again at 1 s.
        let mut s = plain();
        s.conns[0].open_at = 0;
        let arp = |at: i64, out: bool| {
            let side = |who: bool| {
                if who {
                    ([2, 0, 0, 0, 0, 1], [10, 0, 0, 1])
                } else {
                    ([2, 0, 0, 0, 0, 2], [10, 0, 0, 2])
                }
            };
            let ((mac, ip), (to_mac, to_ip)) = (side(out), side(!out));
            let mut frame = wire::build_arp_reply(mac, ip, to_mac, to_ip);
            if out {
                frame[21] = 1;
            }
            crate::monitor::Event {
                time_us: at,
                direction: if out { Direction::Out } else { Direction::In },
                sent: out,
                dropped: false,
                frame,
            }
        };
        let syn = |at: i64| seg(&s, at, true, 0, 0, S, 64_000, 0, Some(1460));
        let waited = |again: i64| {
            found(
                &s,
                vec![arp(0, true), arp(2_873, false), syn(2_873), syn(again)],
            )
            .contains(&"syn-rto")
        };
        assert!(!waited(1_000_000));
        assert!(waited(900_000), "control: under 1 s of its own clock");
        // Control: the address was known before the SYN went.
        assert!(
            found(
                &s,
                vec![arp(0, true), arp(2_000, false), syn(2_873), syn(1_000_000)]
            )
            .contains(&"syn-rto")
        );
        // The peer's own question tells its address too (RFC 826: the sender
        // goes into the table whatever the opcode is; 1413000000196).
        let mut theirs = arp(2_873, false);
        theirs.frame[21] = 1;
        let ev = vec![arp(0, true), theirs.clone(), syn(2_873), syn(1_000_000)];
        assert!(!found(&s, ev).contains(&"syn-rto"));
        // 1422000006681: frames queued before it, the stack takes the
        // question in 6 us after it came, and answers it with the SYN.
        let mut late = arp(2_879, true);
        late.frame[21] = 2;
        let ev = vec![
            arp(0, true),
            theirs.clone(),
            late.clone(),
            syn(2_879),
            syn(1_000_000),
        ];
        assert!(!found(&s, ev).contains(&"syn-rto"));
        // 1424000000096: a question from the peer the stack never answered
        // (its own address tentative), then the stack's question and the
        // peer's again, answered with the SYN: the answer is the second
        // question's, and the SYN was made with the stack's question.
        let mut unanswered = theirs.clone();
        unanswered.time_us = 0;
        let mut question = arp(100, true);
        question.time_us = 100;
        let mut again = theirs.clone();
        again.time_us = 2_873;
        let ev = |asked: bool| {
            let mut ev = vec![unanswered.clone()];
            if asked {
                ev.push(question.clone());
            }
            ev.extend([again.clone(), late.clone(), syn(2_879), syn(1_000_100)]);
            found(&s, ev).contains(&"syn-rto")
        };
        assert!(!ev(true));
        assert!(
            ev(false),
            "control: no question of the stack's, made when sent"
        );
        // 1428000044090: the answer came while the poll of its instant
        // left frames in the device; the SYN is the stack's next frame.
        let behind = |deferred: Vec<i64>| {
            let mut o = outcome(vec![
                arp(0, true),
                arp(1_952, false),
                syn(1_954),
                syn(1_000_000),
            ]);
            o.rx_deferred = deferred;
            round14_rules(&s, &o).iter().any(|f| f.rule == "syn-rto")
        };
        assert!(!behind(vec![1_952]));
        assert!(
            behind(Vec::new()),
            "control: the device emptied, made when sent"
        );
        // Control: answered at once, the SYN 6 us after.
        let mut early = late;
        early.time_us = 2_873;
        let ev = vec![arp(0, true), theirs, early, syn(2_879), syn(1_000_000)];
        assert!(found(&s, ev).contains(&"syn-rto"));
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
        // All that was out at the timeout is acknowledged, and no more.
        // RFC 6582 3.2: the ACK covers more than recover when
        // "ack_number - 1 > recover", recover being the highest number sent
        // (4380). So still none.
        let dups = |ev: &mut Vec<crate::monitor::Event>, at: i64, una: u32| {
            ev.push(seg(&s, at, false, 1001, una, A, 60_000, 0, None));
            ev.push(seg(&s, at + 1_000, true, una, 1001, A, 64_000, 1460, None));
            for k in 2..5 {
                ev.push(seg(
                    &s,
                    at + k * 1_000,
                    false,
                    1001,
                    una,
                    A,
                    60_000,
                    0,
                    None,
                ));
            }
            let later = at + 1_004_000;
            ev.push(seg(&s, later, true, una, 1001, A, 64_000, 1460, None));
        };
        dups(&mut ev, 2_506_000, 4381);
        assert!(
            !found(&s, ev.clone()).contains(&"no-fast-retransmit"),
            "the ACK covers recover and nothing past it"
        );
        // The late resend of 4381 was the timer's: recover is 5840 now
        // (Linux tcp_enter_loss: high_seq = snd_nxt), and an ACK of 5841
        // does not pass it either.
        let mut held = ev.clone();
        dups(&mut held, 4_506_000, 5841);
        assert!(!found(&s, held).contains(&"no-fast-retransmit"));
        // Control: past it, three duplicate ACKs without a prompt resend are
        // still flagged.
        ev.push(seg(&s, 4_505_000, true, 5841, 1001, A, 64_000, 1460, None));
        dups(&mut ev, 4_506_000, 7301);
        assert!(found(&s, ev).contains(&"no-fast-retransmit"));
    }

    #[test]
    fn a_timeout_after_a_fast_retransmit_sets_recover_again() {
        // DST 1427000055594 (ours>smol): five duplicates bring a fast
        // retransmit; the repair and then the timer's resend are lost; the
        // ACK of all that was out at the timeout is followed by new data and
        // three duplicates of it. Without SACK the ACK has to pass recover
        // (RFC 6582 3.2: "ack_number - 1 > recover"), and Linux holds Reno
        // "until something *above* high_seq is ACKed" (tcp_try_undo_recovery).
        let s = plain();
        let mut ev = handshake(&s, Some(1460));
        for k in 0..4u32 {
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
        for at in [4999, 5000, 5001] {
            ev.push(seg(&s, at, false, 1001, 1461, A, 60_000, 0, None));
        }
        ev.push(seg(&s, 5002, true, 1461, 1001, A, 64_000, 1460, None));
        ev.push(seg(&s, 5003, true, 5841, 1001, A, 64_000, 1460, None));
        ev.push(seg(&s, 5004, false, 1001, 1461, A, 60_000, 0, None));
        ev.push(seg(&s, 5005, false, 1001, 1461, A, 60_000, 0, None));
        // The timer's resend; recover is now 7300 (7301 the next to send).
        ev.push(seg(&s, 400_000, true, 1461, 1001, A, 64_000, 1460, None));
        let after = |una: u32| {
            let mut ev = ev.clone();
            if una > 7301 {
                ev.push(seg(&s, 450_000, true, 7301, 1001, A, 64_000, 1460, None));
            }
            ev.push(seg(&s, 500_000, false, 1001, una, A, 60_000, 0, None));
            for k in 0..3u32 {
                ev.push(seg(
                    &s,
                    500_100,
                    true,
                    una + k * 1460,
                    1001,
                    A,
                    64_000,
                    1460,
                    None,
                ));
            }
            for at in [600_000, 600_001, 600_002] {
                ev.push(seg(&s, at, false, 1001, una, A, 60_000, 0, None));
            }
            ev.push(seg(&s, 1_600_000, true, una, 1001, A, 64_000, 1460, None));
            found(&s, ev)
        };
        assert!(!after(7301).contains(&"no-fast-retransmit"));
        // Control: past recover, the duplicates call for a fast retransmit.
        assert!(after(8761).contains(&"no-fast-retransmit"));
    }

    #[test]
    fn a_window_on_an_ack_below_snd_una_is_not_read() {
        // 300202067140 (ours>gvisor): windows of 384 octets, and a forged ACK
        // 2^30 below SND.UNA with a window of 131072.
        let run = |ack: u32| {
            let mut s = plain();
            s.conns[0].v6 = true;
            let mut ev = vec![
                seg(&s, 0, true, 0, 0, S, 64_000, 0, Some(1440)),
                seg(&s, 100, false, 1000, 1, S | A, 1000, 0, Some(1440)),
                seg(&s, 100, true, 1, 1001, A, 64_000, 500, None),
                seg(&s, 200, false, 1001, 501, A, 1000, 0, None),
                seg(&s, 300, false, 1001, ack, A, 60_000, 0, None),
            ];
            for k in 0..8 {
                ev.push(seg(
                    &s,
                    400,
                    true,
                    501 + k * 500,
                    1001,
                    A,
                    64_000,
                    500,
                    None,
                ));
            }
            found(&s, ev).contains(&"ipv6-initial-pmtu")
        };
        assert!(!run(501_u32.wrapping_sub(1 << 30)));
        assert!(run(501), "control: an ACK at SND.UNA is read");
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
        // 300010128966: a ring of 1341 octets, sent piece by piece.
        assert!(!build(1341).contains(&"ipv6-initial-pmtu"));
        assert!(
            build(2 * 1440).contains(&"ipv6-initial-pmtu"),
            "control: two full segments fit"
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
            ev.push(seg(&s, 199, false, 1001, 1461, A, 60_000, 0, None));
            ev.push(seg(&s, 200, false, 1001, 1461, A, 60_000, 0, None));
            ev.push(seg(&s, 201, false, 1001, 1461, A, 60_000, 0, None));
            if data_before_third_dup {
                ev.push(seg(&s, 202, false, 1001, 1461, A, 60_000, 471, None));
                ev.push(seg(&s, 203, false, 1001, 1461, A, 60_000, 0, None));
            } else {
                ev.push(seg(&s, 202, false, 1001, 1461, A, 60_000, 0, None));
                ev.push(seg(&s, 203, false, 1001, 1461, A, 60_000, 471, None));
            }
            ev.push(seg(&s, 1_000_202, true, 1461, 1472, A, 64_000, 1460, None));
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
