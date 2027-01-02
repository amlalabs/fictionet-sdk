//! The oracles on every run.
//!
//! The outcome (every octet once and in order, the right ends, no hang, no
//! busy poll), every wire rule of [`crate::monitor`] and the stream and PMTU
//! rules here, and what UDP must and must not deliver. What the scenario
//! lets end otherwise (an abort, a
//! forged RST, a hard ICMP error, a closed port, crossing SYNs) is a
//! spoiler, each named with the RFC text that allows it.

use super::frames::Checksum;
use super::plan::{Act, Forge, Icmp, Net, Open, Scenario, To, Udp, UdpItem, When};
use super::world::{Outcome, SubjectSide, stream_rule, udp_fragment_id, udp_port};
use crate::app::Mode;
use crate::link::Direction;
use crate::monitor::FirstWindow;
use crate::stack::{AckDelay, TcpSetting, TcpState};
use crate::wire::{self, Packet, Tcp, Transport, flag};
use std::borrow::Cow;

/// Who a finding is about.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Who {
    /// The stack under test.
    Subject,
    /// The peer (stack or Linux).
    Peer,
    /// The run shows a failure without saying which end: the
    /// differential decides.
    Either,
}

/// How strong the requirement is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Level {
    /// MUST.
    Must,
    /// SHOULD.
    Should,
    /// No RFC settles it: what Fictionet's own documentation promises. No
    /// other stack is judged by it.
    Docs,
}

/// A failed check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    /// The check's short name (the finding's signature).
    pub rule: &'static str,
    /// Its RFC section.
    pub rfc: &'static str,
    /// How strong.
    pub level: Level,
    /// Who is wrong.
    pub who: Who,
    /// The connection or UDP item.
    pub item: String,
    /// What happened.
    pub detail: String,
    /// For the initial-window rules: what the sender sent first.
    pub first_window: Option<FirstWindow>,
}

/// How a connection ended, as the differential compares it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Class {
    /// Every octet both ways, both FINs.
    Complete,
    /// Synchronized, then ended without both FINs.
    Broken,
    /// Never synchronized.
    Never,
    /// Not over at the limit.
    Stuck,
}

/// A run judged.
#[derive(Debug, Clone, Default)]
pub struct Judged {
    /// What failed.
    pub findings: Vec<Finding>,
    /// Per connection: how it ended, and its spoilers (rule, RFC).
    pub classes: Vec<(Class, Vec<(&'static str, &'static str)>)>,
    /// Per UDP item: datagrams delivered.
    pub delivered: Vec<u64>,
    /// Connections whose every octet and FIN the peer's TCP acknowledged,
    /// and on which every octet and the FIN of the peer's were read: what
    /// is missing there only the peer's application can have missed.
    pub took: std::collections::BTreeSet<String>,
    /// Notes (wire rules that are not requirements), by rule.
    pub notes: Vec<&'static str>,
    /// What a plan reached, counted.
    pub reached: std::collections::BTreeMap<&'static str, u64>,
}

pub(super) const fn finding(
    rule: &'static str,
    rfc: &'static str,
    level: Level,
    who: Who,
    item: String,
    detail: String,
) -> Finding {
    Finding {
        rule,
        rfc,
        level,
        who,
        item,
        detail,
        first_window: None,
    }
}

pub(super) const fn hard_icmp(icmp: Icmp, v6: bool) -> bool {
    match icmp {
        // RFC 1122 4.2.3.9: codes 2-4 are hard (code 4 is PMTU's, RFC 1191).
        // Code 13 (administratively prohibited, RFC 1812 5.2.7.1) is not
        // named there; IPv6 code 1 likewise. Either may abort.
        Icmp::Unreachable(code) => matches!(code, 2 | 3 | 13) || (v6 && code == 2),
        _ => false,
    }
}

/// An ICMP error that Linux takes as the end of a connect in SYN-SENT
/// (`tcp_v4_err`, `tcp_v6_err`: `tcp_done`): every destination unreachable,
/// time exceeded and parameter problem; not Packet Too Big (path MTU) or
/// Source Quench (ignored, RFC 6633). The hard codes are `hard_icmp`'s.
const fn ends_a_connect(icmp: Icmp) -> bool {
    matches!(
        icmp,
        Icmp::Unreachable(_) | Icmp::TimeExceeded | Icmp::ParameterProblem
    )
}

/// An ICMP error on which Linux drops a half-open request of a listener:
/// `tcp_v4_err` gives `tcp_req_err` the abort for a parameter problem, time
/// exceeded, and a destination unreachable of codes 0 and 1; `tcp_v6_err`
/// for what `icmpv6_err_convert` calls fatal (no time exceeded). The hard
/// codes are `hard_icmp`'s.
const fn drops_a_request(icmp: Icmp, v6: bool) -> bool {
    match icmp {
        Icmp::ParameterProblem => true,
        Icmp::TimeExceeded => !v6,
        Icmp::Unreachable(code) => !v6 && code <= 1,
        _ => false,
    }
}

#[allow(
    clippy::too_many_lines,
    clippy::many_single_char_names,
    reason = "one list of spoilers, each with its RFC text"
)]
fn spoilers(s: &Scenario, out: &Outcome, i: usize) -> Vec<(&'static str, &'static str)> {
    let c = &s.conns[i];
    let side = &out.subject[i];
    let mut v = Vec::new();
    if side.aborted_in.is_some() {
        v.push(("user-abort", "RFC 9293 3.10.5"));
    }
    if side.script_close
        && side
            .closed_in
            .is_some_and(|st| matches!(st, TcpState::Listen | TcpState::SynSent | TcpState::Closed))
    {
        v.push((
            "close-before-synchronized",
            "RFC 9293 3.10.4 (LISTEN, SYN-SENT: delete the TCB)",
        ));
    }
    if side.open_error.is_some() || out.peer_error[i].is_some() {
        v.push(("open-error", "RFC 9293 3.10.1"));
    }
    if c.peer.mode == Mode::Rst || c.peer.close_rst {
        v.push(("peer-abort", "RFC 9293 3.10.5"));
    }
    if c.open == Open::ClosedPort {
        v.push((
            "closed-port",
            "RFC 9293 3.10.7.1 (a SYN to CLOSED is reset)",
        ));
    }
    if c.extra.syn_flood.is_some() && (!side.synchronized() || !answered_peer(out, c)) {
        v.push((
            "listener-taken",
            "RFC 9293 3.10.7.1 (a SYN that finds no socket in LISTEN is reset; the one socket listening was in SYN-RECEIVED with another port's SYN)",
        ));
    }
    if super::strays::listener_taken(s, out, i).is_some() {
        v.push(("listener-taken-by-a-mapped-syn", super::strays::MAPPED_SYN));
    }
    if c.extra.syn_flood.is_some() && reset_peer(out, c) {
        v.push((
            "listener-cookie-reset",
            "RFC 4987 3.6 (a SYN cookie names the peer's ISN, so an ACK that overtakes the first is not one); Linux cookie_v4_check checks SEG.SEQ - 1 the same way",
        ));
    }
    if out.syn_cookies && c.open == Open::SubjectConnects && overtook_the_cookie_ack(out, c) {
        v.push((
            "peer-cookie-reset",
            "RFC 4987 3.6 (a SYN cookie keeps no state); Linux cookie_v4_check, cookie_v6_check: the client's ISN is SEG.SEQ - 1, so text that overtakes the first ACK gets a reset",
        ));
    }
    if assassinated(out, c, i) {
        v.push((
            "time-wait-assassination",
            "RFC 1337 2 (an old segment to a side in TIME-WAIT brings an ACK, and its reset ends TIME-WAIT)",
        ));
    }
    if matches!(c.extra.carry, Some(how) if matches!(how.carry, super::plan::Carry::Overlap(..)))
        && still_growing(out, c)
    {
        v.push((
            "losses-back-off",
            "RFC 6298 5.5, 5.7 and Karn's algorithm (3): with every segment lost once no round trip is measured and the timeout stays up to 60 s; Linux tcp_ack_update_rtt: \"only reset backoff on valid RTT measurement\"",
        ));
    }
    if let Some((_, mss)) = c.extra.mss
        && mss <= 12
        && c.tcp.timestamps
        && c.peer.tcp.timestamps
    {
        v.push((
            "mss-leaves-no-data",
            "RFC 9293 3.7.1 (Eff.snd.MSS = SendMSS + 20 - 20 - 12 octets of TSopt: no room for data)",
        ));
    }
    if c.open == Open::Simultaneous && !syn_acknowledged(out, c, side) {
        v.push((
            "simultaneous-open-timing",
            "RFC 9293 3.5: SYNs that do not cross find the other port CLOSED (3.10.7.1)",
        ));
    }
    if c.open == Open::SubjectListens && c.peer_at < c.open_at {
        v.push((
            "connect-before-listen",
            "RFC 9293 3.10.7.1 (a SYN to CLOSED is reset)",
        ));
    }
    let user_timeout = c
        .tcp
        .timeout_ms
        .into_iter()
        .chain(c.actions.iter().filter_map(|a| match a.act {
            Act::Set(TcpSetting::Timeout(timeout)) => timeout,
            _ => None,
        }))
        .min();
    let keep_alive = c.tcp.keep_alive_ms.is_some()
        || c.actions
            .iter()
            .any(|a| matches!(a.act, Act::Set(TcpSetting::KeepAlive(Some(_)))));
    let lossy = s.chaos.loss_ppm > 0
        || s.chaos.hold_ppm > 0
        || s.chaos.jitter_us > 0
        || s.chaos.delay_us > 50_000
        || s.events.iter().any(|e| matches!(e.net, Net::Outage(..)))
        || matches!(c.peer.mode, Mode::Hold(_) | Mode::Idle(_))
        // Round 11: a renege drops two segments.
        || c.extra.renege.is_some()
        // Round 13: the connection's own losses, and a peer's RSTs lost.
        || c.extra.lose.is_some()
        || c.extra.rst_hold_us.is_some()
        // A path narrowed under the link's MTU drops what is in flight
        // (300002590267: 68 octets, below what any segment of ours fits).
        || out.mtu_changes.iter().any(|(_, m)| *m < s.mtu)
        // Round 12: a segment in overlapping fragments is dropped whole.
        || matches!(c.extra.carry, Some(how) if matches!(how.carry, super::plan::Carry::Overlap(..)))
        || c.actions.iter().any(|a| matches!(a.act, Act::PauseRead(_)));
    let delayed_ack_outlasts_timeout = side.synchronized()
        && side.state() == Some(TcpState::Closed)
        && matches!((user_timeout, c.peer.tcp.ack_delay),
            (Some(timeout), AckDelay::Ms(delay)) if timeout < delay);
    if (user_timeout.is_some() || keep_alive) && lossy
        || delayed_ack_outlasts_timeout
        || user_timeout.is_some() && closed_before_an_ack_was_due(out, c, i)
        || user_timeout.is_some_and(|ms| user_timeout_ran_out(out, c, i, ms))
    {
        v.push((
            "give-up",
            "RFC 9293 3.8.3 (user timeout), RFC 1122 4.2.3.6 (keep-alive)",
        ));
    }
    if user_timeout.is_some() && keep_alive && keep_alive_timed_out(out, c, i) {
        v.push((
            "keep-alive-user-timeout",
            "rfc/tcp/DEVIATIONS.md \"Keep-alive probe count, repeat interval, active reset, and user-timeout precedence\" (settled: on an idle connection the user timeout closes silently after two unanswered keep-alives, RFC 9293 3.10.8; Linux tcp_keepalive_timer sends a reset there), so a peer in FIN-WAIT-2 is left waiting",
        ));
    }
    if r2_after_every_copy_or_ack_lost(out, c, i) {
        v.push((
            "r2-every-copy-or-ack-lost",
            "RFC 9293 3.8.3 (b) (R2, at least 100 s, closes the connection; Linux tcp_write_err sends no reset), 3.6 (FIN-WAIT-2 has no timer)",
        ));
    }
    if user_timeout.is_some() && replaced_while_resolving(s, out, i) {
        v.push((
            "held-frame-replaced",
            "RFC 4861 7.2.2 (\"When a queue overflows, the new arrival SHOULD replace the oldest entry\"), RFC 1122 2.3.2.2; then RFC 9293 3.8.3 (user timeout)",
        ));
    }
    if timed_out_while_tentative(out, c, i, user_timeout) {
        v.push((
            "tentative-user-timeout",
            "RFC 4862 5.4 (a tentative address MUST NOT be used as source during DAD); RFC 9293 3.8.3, 3.10.8 (user timeout)",
        ));
    }
    for inj in &out.injected {
        match inj.net {
            Net::Forge(k, _, f) if k == i => match f {
                Forge::RstExact | Forge::RstInWindow(_) => v.push((
                    "forged-rst-in-window",
                    "RFC 9293 3.10.7.4 first check; RFC 5961 3.2",
                )),
                Forge::RstBelow | Forge::RstAbove if !inj.receiver_synchronized => v.push((
                    "forged-rst-unsynchronized",
                    "RFC 9293 3.10.7.3 (SYN-SENT checks only the ACK of a RST)",
                )),
                Forge::Syn => {
                    v.push(("forged-syn", "RFC 9293 3.10.7.4 fourth check; RFC 5961 4.2"));
                }
                Forge::AckUnsent if !inj.receiver_synchronized => v.push((
                    "forged-ack-unsynchronized",
                    "RFC 9293 3.10.7.4 fifth check (SYN-RECEIVED: reset)",
                )),
                Forge::Replay(_)
                    if inj
                        .replay_flags
                        .is_some_and(|f| f & (flag::SYN | flag::RST) != 0)
                        || !inj.receiver_synchronized =>
                {
                    v.push((
                        "replayed-syn-or-rst",
                        "RFC 9293 3.10.7.4; RFC 5961 3.2, 4.2",
                    ));
                }
                _ => {}
            },
            Net::Icmp(k, _, icmp) if k == i && hard_icmp(icmp, c.v6) => {
                v.push(("hard-icmp", "RFC 1122 4.2.3.9 (codes 2-4: SHOULD abort)"));
            }
            Net::Icmp(k, d, icmp)
                if k == i && !inj.receiver_synchronized && ends_a_connect(icmp) && {
                    // The ICMP goes to the sender of the segment it quotes
                    // (Out: the stack under test); only the connecting side
                    // is in SYN-SENT.
                    matches!(
                        (c.open, d),
                        (Open::SubjectConnects | Open::ClosedPort, Direction::Out)
                            | (Open::SubjectListens, Direction::In)
                            | (Open::Simultaneous, _)
                    )
                } =>
            {
                v.push((
                    "icmp-in-syn-sent",
                    "RFC 1122 4.2.3.9 (soft errors SHOULD NOT abort); Linux tcp_v4_err and tcp_v6_err end a connect on any ICMP error in SYN-SENT",
                ));
            }
            Net::Icmp(k, Direction::In, icmp)
                if k == i
                    && out.real_time
                    && !inj.receiver_synchronized
                    && c.open == Open::SubjectConnects
                    && drops_a_request(icmp, c.v6) =>
            {
                v.push((
                    "icmp-in-syn-received",
                    "RFC 1122 4.2.3.9 (soft errors SHOULD NOT abort); Linux tcp_req_err: \"Still in SYN_RECV, just remove it silently\"",
                ));
            }
            _ => {}
        }
    }
    if c.v6 && s.dad_conflict && !out.dad_answers.is_empty() {
        v.push((
            "dad-duplicate",
            "RFC 4862 5.4.5 (the address found a duplicate MUST NOT be assigned)",
        ));
    }
    v.sort_unstable();
    v.dedup();
    v
}

/// Whether the peer acknowledged our SYN. CLOSE in SYN-RECEIVED enters
/// FIN-WAIT-1 before that (RFC 9293 3.10.4), so there the wire tells it: an
/// ACK past our ISN that arrived. Every other synchronized state has it.
fn syn_acknowledged(out: &Outcome, c: &super::plan::Conn, side: &SubjectSide) -> bool {
    if !side.synchronized() {
        return false;
    }
    if !side.entered(TcpState::FinWait1) || side.entered(TcpState::Established) {
        return true;
    }
    let all = segments(out);
    let iss = segments_of(&all, c)
        .find(|(_, d, sent, _, t)| *d == Direction::Out && *sent && t.has(flag::SYN))
        .map(|x| x.4.seq);
    iss.is_some_and(|iss| {
        segments_of(&all, c).any(|(_, d, sent, _, t)| {
            *d == Direction::In
                && !*sent
                && t.has(flag::ACK)
                && !t.has(flag::RST | flag::SYN)
                && (t.ack.wrapping_sub(iss) as i32) > 0
        })
    })
}

/// Whether the stack under test sent the peer's own port anything but a
/// RST (its socket took the peer's SYN, not one of a flood's).
fn answered_peer(out: &Outcome, c: &super::plan::Conn) -> bool {
    out.events.iter().any(|e| {
        e.sent
            && e.direction == Direction::Out
            && !super::world::of_other_ports(&e.frame, c)
            && wire::parse(&e.frame).is_some_and(|f| match f.packet {
                Packet::Ip(ip) => match ip.transport {
                    Transport::Tcp(t) => {
                        (t.sport, t.dport) == (c.subject_port, c.peer_port) && !t.has(flag::RST)
                    }
                    _ => false,
                },
                _ => false,
            })
    })
}

/// Whether the stack under test sent a RST to the peer's own port.
fn reset_peer(out: &Outcome, c: &super::plan::Conn) -> bool {
    out.events.iter().any(|e| {
        e.sent
            && e.direction == Direction::Out
            && !super::world::of_other_ports(&e.frame, c)
            && wire::parse(&e.frame).is_some_and(|f| match f.packet {
                Packet::Ip(ip) => match ip.transport {
                    Transport::Tcp(t) => {
                        (t.sport, t.dport) == (c.subject_port, c.peer_port) && t.has(flag::RST)
                    }
                    _ => false,
                },
                _ => false,
            })
    })
}

/// The segments of `c`, in the log's order.
fn segments_of<'a>(
    all: &'a [(i64, Direction, bool, bool, Tcp)],
    c: &'a super::plan::Conn,
) -> impl Iterator<Item = &'a (i64, Direction, bool, bool, Tcp)> {
    all.iter().filter(|(_, d, _, _, t)| {
        let ends = if *d == Direction::Out {
            (c.subject_port, c.peer_port)
        } else {
            (c.peer_port, c.subject_port)
        };
        (t.sport, t.dport) == ends
    })
}

/// Whether `sender` sent text past its own FIN on `c`: RFC 9293 3.10.4
/// queues a CLOSE "until all preceding SENDs have been segmentized", and
/// the receiver ignores the text (3.10.7.4, CLOSE-WAIT). What the receiving
/// application did not read of it is the sender's (1415500001514: lwIP
/// 2.2.2's `tcp_split_unsent_seg` keeps the FIN on the first piece).
fn text_past_its_fin(
    all: &[(i64, Direction, bool, bool, Tcp)],
    c: &super::plan::Conn,
    sender: Direction,
) -> bool {
    let mut fin: Option<u32> = None;
    segments_of(all, c)
        .filter(|(_, d, sent, _, _)| *d == sender && *sent)
        .any(|(_, _, _, _, t)| {
            let end = t.seq.wrapping_add(t.len());
            let past = fin.is_some_and(|f| (end.wrapping_sub(f.wrapping_add(1)) as i32) > 0);
            if fin.is_none() && t.has(flag::FIN) {
                fin = Some(end.wrapping_sub(1));
            }
            past
        })
}

/// Whether the first segment after the SYN that reached the peer did not
/// start right after our ISN, and the peer sent a reset.
fn overtook_the_cookie_ack(out: &Outcome, c: &super::plan::Conn) -> bool {
    let all = segments(out);
    let Some(iss) = segments_of(&all, c)
        .find(|(_, d, sent, _, t)| *d == Direction::Out && *sent && t.has(flag::SYN))
        .map(|x| x.4.seq)
    else {
        return false;
    };
    let first = segments_of(&all, c)
        .find(|(_, d, sent, _, t)| *d == Direction::Out && !*sent && !t.has(flag::SYN));
    first.is_some_and(|x| x.4.seq != iss.wrapping_add(1))
        && segments_of(&all, c)
            .any(|(_, d, sent, _, t)| *d == Direction::In && *sent && t.has(flag::RST))
}

/// Whether the plan's SYN reached the stack under test in TIME-WAIT and a
/// reset of the peer's came after it.
fn assassinated(out: &Outcome, c: &super::plan::Conn, i: usize) -> bool {
    let Some(tw) = c.extra.time_wait_syn else {
        return false;
    };
    if tw.toward != Direction::In {
        return false;
    }
    let k = out.edge.get(i).and_then(|log| log.time_wait_syn);
    let Some((at, _, _, TcpState::TimeWait)) = k else {
        return false;
    };
    let all = segments(out);
    segments_of(&all, c).any(|(t_at, d, sent, _, t)| {
        *d == Direction::In && !*sent && *t_at >= at && t.has(flag::RST)
    })
}

/// The longest the sender's override timeout runs (RFC 9293 3.8.6.2.1).
const OVERRIDE_US: i64 = 1_000_000;

/// The least R2 for data (RFC 9293 3.8.3, SHLD-11: "at least 100
/// seconds").
const R2_LEAST_US: i64 = 100_000_000;

/// Whether connection `i`'s side was closed by R2: synchronized, then
/// CLOSED with its oldest unacknowledged octet sent at least
/// [`R2_LEAST_US`] before, and the link lost every copy of it, or every
/// ACK of the copies that came (1414000023086, 300017445312).
fn r2_after_every_copy_or_ack_lost(out: &Outcome, c: &super::plan::Conn, i: usize) -> bool {
    let side = &out.subject[i];
    let Some((closed, TcpState::Closed)) = side.states.last().copied() else {
        return false;
    };
    if !side.synchronized() {
        return false;
    }
    let all = segments(out);
    let until_closed = || segments_of(&all, c).filter(|(at, ..)| *at <= closed);
    let past = |t: &Tcp, una: u32| (t.ack.wrapping_sub(una) as i32) > 0;
    let mut una: Option<u32> = None;
    for (_, d, sent, _, t) in until_closed() {
        if *d == Direction::In && !*sent && t.has(flag::ACK) && una.is_none_or(|u| past(t, u)) {
            una = Some(t.ack);
        }
    }
    let Some(una) = una else {
        return false;
    };
    let copies: Vec<&Segment> = until_closed()
        .filter(|(_, d, sent, _, t)| {
            *d == Direction::Out
                && *sent
                && (una.wrapping_sub(t.seq) as i32) >= 0
                && (t.seq.wrapping_add(t.len()).wrapping_sub(una) as i32) > 0
        })
        .collect();
    let Some(first) = copies.first().map(|x| x.0) else {
        return false;
    };
    // The last copy that came was answered, and the link lost the answer.
    let unanswered = copies.iter().rev().find(|x| !x.3).is_some_and(|came| {
        !until_closed().any(|(at, d, sent, dropped, t)| {
            *d == Direction::In
                && *sent
                && *dropped
                && *at >= came.0
                && t.has(flag::ACK)
                && past(t, una)
        })
    });
    closed - first >= R2_LEAST_US && !unanswered
}

/// When the link learned the next hop's address of family `v6`, if a
/// frame made at `made` waited for it and a SYN made no earlier went then:
/// the link's queue of waiting frames kept newer ones, and when it
/// overflows "the new arrival SHOULD replace the oldest entry" (RFC 4861
/// 7.2.2; RFC 1122 2.3.2.2 keeps "at least one (the latest)"). The address
/// was learned when the first SYN of the family went.
pub(super) fn learned_after(s: &Scenario, out: &Outcome, v6: bool, made: i64) -> Option<i64> {
    let all = segments(out);
    let others: Vec<(i64, i64)> = s
        .conns
        .iter()
        .filter(|c| c.v6 == v6 && c.open != Open::SubjectListens)
        .filter_map(|c| {
            segments_of(&all, c)
                .find(|(_, d, sent, _, t)| *d == Direction::Out && *sent && t.has(flag::SYN))
                .map(|x| (x.0, c.open_at))
        })
        .collect();
    let learned = others.iter().map(|(at, _)| *at).min()?;
    (made < learned
        && others
            .iter()
            .any(|(at, open)| *at == learned && *open >= made))
    .then_some(learned)
}

/// Whether an active IPv6 open started while the local address was still
/// tentative expired by its user timeout during duplicate address detection,
/// before any SYN,ACK arrived (RFC 4862 5.4; RFC 9293 3.8.3, 3.10.8).
fn timed_out_while_tentative(
    out: &Outcome,
    c: &super::plan::Conn,
    i: usize,
    user_timeout: Option<u64>,
) -> bool {
    if !c.v6 || c.open != Open::SubjectConnects {
        return false;
    }
    let Some(timeout_ms) = user_timeout else {
        return false;
    };
    let side = &out.subject[i];
    if side.synchronized() {
        return false;
    }
    let Some(&(closed, TcpState::Closed)) = side.states.last() else {
        return false;
    };
    let limit_us = i64::try_from(timeout_ms)
        .unwrap_or(i64::MAX)
        .saturating_mul(1000);
    let due = c.open_at.saturating_add(limit_us);
    // Allow 1 ms for millisecond clock quantization on open_at.
    if c.open_at >= TENTATIVE_US
        || due > TENTATIVE_US
        || closed < due.saturating_sub(1000)
        || closed > TENTATIVE_US
    {
        return false;
    }
    let all = segments(out);
    !segments_of(&all, c).any(|(at, d, sent, _, t)| {
        *d == Direction::In && !*sent && *at <= closed && t.has(flag::SYN) && t.has(flag::ACK)
    })
}

/// Whether connection `i`'s SYN, made while its next hop's address was
/// unknown, was not among the frames that went when it was learned
/// ([`learned_after`]; 1414000034042).
fn replaced_while_resolving(s: &Scenario, out: &Outcome, i: usize) -> bool {
    let c = &s.conns[i];
    let all = segments(out);
    let mine = segments_of(&all, c)
        .find(|(_, d, sent, _, t)| *d == Direction::Out && *sent && t.has(flag::SYN))
        .map(|x| x.0);
    mine.is_some_and(|mine| learned_after(s, out, c.v6, c.open_at).is_some_and(|l| mine > l))
}

/// Whether the ICMP error owed for inbound UDP item `i`, made when the
/// datagram came while the address of its source's next hop was unknown,
/// waited and was not among the frames that went when it was learned
/// ([`learned_after`]; 1414000029266). It counts from the datagram's last
/// arrival on the wire.
fn error_replaced_while_resolving(s: &Scenario, out: &Outcome, i: usize, v6: bool) -> bool {
    let port = udp_port(s, i);
    let came = out
        .events
        .iter()
        .filter(|e| {
            e.direction == Direction::In
                && wire::parse(&e.frame).is_some_and(|f| match f.packet {
                    Packet::Ip(ip) => {
                        matches!(ip.transport, Transport::Udp { dport, .. } if dport == port)
                    }
                    _ => false,
                })
        })
        .map(|e| e.time_us)
        .max()
        .unwrap_or(s.udp[i].at);
    learned_after(s, out, v6, came).is_some()
}

/// Whether outbound UDP item `i`, made while its next hop's address was
/// unknown, never went to its port: the link kept newer frames ([`learned_after`];
/// 1414000022845).
fn datagram_replaced_while_resolving(s: &Scenario, out: &Outcome, i: usize, v6: bool) -> bool {
    let port = udp_port(s, i);
    let went = out.events.iter().any(|e| {
        e.sent
            && e.direction == Direction::Out
            && wire::parse(&e.frame).is_some_and(|f| match f.packet {
                Packet::Ip(ip) => {
                    matches!(ip.transport, Transport::Udp { dport, .. } if dport == port)
                }
                _ => false,
            })
    });
    !went && learned_after(s, out, v6, s.udp[i].at).is_some()
}

/// Whether the stack under test closed with its oldest octet without an ACK,
/// `timeout_ms` or longer after it first sent it, though it came to the peer:
/// the user timeout then ends the connection as asked (RFC 9293 3.8.3).
/// 131397 (ours>formal): the peer never took text that came to it in
/// SYN-RECEIVED, and the program had set 723 ms. A reset's ACK acknowledges
/// nothing: the RST bit is looked at first, the ACK field after it (RFC 9293
/// 3.10.7.4, second and fifth step; 300040021722, a forged one).
fn user_timeout_ran_out(out: &Outcome, c: &super::plan::Conn, i: usize, timeout_ms: u64) -> bool {
    let Some((closed, TcpState::Closed)) = out.subject[i].states.last().copied() else {
        return false;
    };
    let past = |a: u32, b: u32| (a.wrapping_sub(b) as i32) > 0;
    let all = segments(out);
    let until = || segments_of(&all, c).filter(|(at, ..)| *at <= closed);
    let una = until()
        .filter(|(_, d, sent, _, t)| {
            *d == Direction::In && !*sent && t.has(flag::ACK) && !t.has(flag::RST)
        })
        .map(|(.., t)| t.ack)
        .reduce(|una, ack| if past(ack, una) { ack } else { una });
    let Some(una) = una else { return false };
    // The program's clock and the wire's differ by less than 1 ms.
    let waited = i64::try_from(timeout_ms)
        .unwrap_or(i64::MAX)
        .saturating_mul(1000)
        - 1000;
    let oldest = || {
        until().filter(|(_, d, _, _, t)| {
            *d == Direction::Out && !past(t.seq, una) && past(t.seq.wrapping_add(t.len()), una)
        })
    };
    let sent_at = oldest().find(|(_, _, sent, ..)| *sent).map(|x| x.0);
    sent_at.is_some_and(|at| closed - at >= waited) && oldest().any(|(_, _, sent, ..)| !*sent)
}

/// Whether the stack under test closed while the ACK of its oldest text was
/// not overdue: the text reached the peer less than 0.5 s before (RFC 9293
/// 3.8.6.3: "the delay MUST be less than 0.5 seconds").
fn closed_before_an_ack_was_due(out: &Outcome, c: &super::plan::Conn, i: usize) -> bool {
    let Some((closed, TcpState::Closed)) = out.subject[i].states.last().copied() else {
        return false;
    };
    let all = segments(out);
    let mut una: Option<u32> = None;
    for (at, d, sent, _, t) in segments_of(&all, c) {
        if *at <= closed
            && *d == Direction::In
            && *sent
            && t.has(flag::ACK)
            && una.is_none_or(|u| (t.ack.wrapping_sub(u) as i32) > 0)
        {
            una = Some(t.ack);
        }
    }
    let Some(una) = una else { return false };
    let oldest = segments_of(&all, c).find(|(at, d, sent, _, t)| {
        let end = t.seq.wrapping_add(t.payload.len() as u32);
        *at <= closed && *d == Direction::Out && !*sent && (end.wrapping_sub(una) as i32) > 0
    });
    oldest.is_some_and(|(at, ..)| closed - at < 500_000)
}

/// Whether the subject's side of `c` ended CLOSED from a synchronized state
/// with no FIN or RST of its own, after at least two keep-alives
/// (`<SEQ=SND.NXT-1>`, no text) unanswered by the time it closed: the idle
/// user-timeout close the stack keeps silent (rfc/tcp/DEVIATIONS.md
/// "Keep-alive probe count, repeat interval, active reset, and
/// user-timeout precedence"; DST seed 1420000005320).
fn keep_alive_timed_out(out: &Outcome, c: &super::plan::Conn, i: usize) -> bool {
    let states = &out.subject[i].states;
    let Some(&(closed, TcpState::Closed)) = states.last() else {
        return false;
    };
    // In FIN-WAIT-2 its FIN went, and was acknowledged, before the probes
    // (DST 1426000061888: the user timeout set in FIN-WAIT-2; the
    // deviation's silent close holds on any idle connection).
    // A listener's row the user timeout closed while it waited to be
    // accepted shows CLOSED alone: it was ESTABLISHED, the only state its
    // probes go in (DST 1427000087798: accepted after the close).
    let before = match states.iter().rev().nth(1) {
        Some((_, st)) => *st,
        None if c.open == Open::SubjectListens => TcpState::Established,
        None => return false,
    };
    let fin_wait2 = before == TcpState::FinWait2;
    if !matches!(before, TcpState::Established | TcpState::CloseWait) && !fin_wait2 {
        return false;
    }
    let all = segments(out);
    let mut end: Option<u32> = None;
    let mut probes = Vec::new();
    for (at, d, sent, _, t) in segments_of(&all, c) {
        if *at > closed || *d != Direction::Out || !*sent {
            continue;
        }
        if t.has(flag::FIN) && !fin_wait2 || t.has(flag::RST) {
            return false;
        }
        let e = t.seq.wrapping_add(t.len());
        if t.payload.is_empty()
            && !t.has(flag::FIN)
            && !t.has(flag::SYN)
            && t.has(flag::ACK)
            && end.is_some_and(|n| t.seq == n.wrapping_sub(1))
        {
            probes.push(*at);
        }
        if end.is_none_or(|n| (e.wrapping_sub(n) as i32) > 0) {
            end = Some(e);
        }
    }
    // Answered probes start the count again: what the peer sent after the
    // probe before the last two.
    let heard_after = |at: i64| {
        segments_of(&all, c)
            .any(|(t, d, sent, _, _)| *d == Direction::In && *sent && *t > at && *t <= closed)
    };
    probes.len() >= 2 && !heard_after(probes[probes.len() - 2])
}

/// Whether either end of `c` sent octets it had not sent before within the
/// last two longest timeouts of the run (RFC 6298 2.5: a maximum, if any, of
/// at least 60 s; gVisor's and Linux's is 120 s).
fn still_growing(out: &Outcome, c: &super::plan::Conn) -> bool {
    let all = segments(out);
    [Direction::In, Direction::Out].into_iter().any(|way| {
        let mut end: Option<u32> = None;
        let mut last = None;
        let mut acked: Option<u32> = None;
        for (at, _, _, _, t) in segments_of(&all, c).filter(|x| x.1 == way && x.2) {
            let e = t.seq.wrapping_add(t.len());
            if end.is_none_or(|old| (e.wrapping_sub(old) as i32) > 0) {
                end = Some(e);
                last = Some(*at);
            }
            // Or acknowledged octets it had not before: what the other end
            // sends again by its timer still arrives (1100200004187).
            if t.has(flag::ACK) && !t.has(flag::RST) {
                if acked.is_some_and(|old| (t.ack.wrapping_sub(old) as i32) > 0) {
                    last = Some(*at);
                }
                if acked.is_none_or(|old| (t.ack.wrapping_sub(old) as i32) > 0) {
                    acked = Some(t.ack);
                }
            }
        }
        last.is_some_and(|at| out.elapsed - at < 245_000_000)
    })
}

/// Whether `c` has come to rest on the wire: every octet, SYN and FIN each
/// end sent has been acknowledged to it, the windows are open, and nothing
/// new was sent or acknowledged in the last 5 s. No timer of RFC 9293 3.8
/// then has anything to send again, so to wait longer changes nothing. A
/// run against a guest lasts some 30 s, and there [`still_growing`]'s two
/// longest timeouts covered every hang.
fn at_rest(out: &Outcome, c: &super::plan::Conn) -> bool {
    let all = segments(out);
    [Direction::In, Direction::Out].into_iter().all(|way| {
        let (mut end, mut heard): (Option<u32>, Option<u32>) = (None, None);
        let (mut last, mut window) = (0, 0);
        for (at, d, sent, _, t) in segments_of(&all, c) {
            let further =
                |old: Option<u32>, x: u32| old.is_none_or(|old| (x.wrapping_sub(old) as i32) > 0);
            let e = t.seq.wrapping_add(t.len());
            if *d == way && *sent && !t.has(flag::RST) && further(end, e) {
                end = Some(e);
                last = *at;
            }
            if *d != way && !*sent && t.has(flag::ACK) && !t.has(flag::RST) {
                window = t.window;
                if further(heard, t.ack) {
                    heard = Some(t.ack);
                    last = *at;
                }
            }
        }
        end.is_some() && end == heard && window > 0 && out.elapsed - last > 5_000_000
    })
}

/// How many octets of its stream the stack under test put on the wire on
/// `c`: how far its text reached past its last SYN.
fn octets_sent(out: &Outcome, c: &super::plan::Conn) -> u64 {
    let (mut first, mut reached) = (None, 0);
    for (_, direction, sent, _, t) in segments_in(out, |f| !super::world::of_other_ports(f, c)) {
        if direction != Direction::Out
            || !sent
            || (t.sport, t.dport) != (c.subject_port, c.peer_port)
        {
            continue;
        }
        if t.has(flag::SYN) {
            first = Some(t.seq.wrapping_add(1));
            reached = 0;
        }
        if let Some(first) = first
            && !t.payload.is_empty()
        {
            let end = t.seq.wrapping_add(t.payload.len() as u32);
            reached = reached.max(u64::from(end.wrapping_sub(first)));
        }
    }
    reached
}

/// The octets of the peer's data the stack under test acknowledged on `c`:
/// how far its ACKs reached past the first one of the connection, less the
/// peer's FIN.
fn acknowledged(out: &Outcome, c: &super::plan::Conn) -> u64 {
    let mut first = None;
    let mut reached = 0;
    let mut fins = Vec::new();
    let own = segments_in(out, |f| !super::world::of_other_ports(f, c));
    for (_, direction, sent, _, t) in own {
        if direction == Direction::In {
            if (t.sport, t.dport) == (c.peer_port, c.subject_port) && t.has(flag::FIN) {
                fins.push(t.seq.wrapping_add(t.len()));
            }
            continue;
        }
        if !sent
            || (t.sport, t.dport) != (c.subject_port, c.peer_port)
            || !t.has(flag::ACK)
            || t.has(flag::RST)
        {
            continue;
        }
        // A SYN,ACK of another sequence number answers another SYN: a
        // listener's earlier connection is over.
        if first.is_none() || (t.has(flag::SYN) && first != Some(t.ack)) {
            first = Some(t.ack);
            reached = 0;
        }
        let past = t.ack.wrapping_sub(first.unwrap_or(t.ack));
        if past < 1 << 31 {
            reached = reached.max(past);
        }
    }
    let fin = first.is_some_and(|f| reached > 0 && fins.contains(&f.wrapping_add(reached)));
    u64::from(reached) - u64::from(fin)
}

/// The connection of a segment between these ports, or "wire".
fn item_on(s: &Scenario, sport: u16, dport: u16) -> String {
    s.conns
        .iter()
        .position(|c| {
            let ports = (c.subject_port, c.peer_port);
            ports == (sport, dport) || ports == (dport, sport)
        })
        .map_or_else(|| "wire".into(), |i| format!("conn {i}"))
}

/// The connection of the frame that broke a wire rule: the only one `v`'s
/// sender sent a segment on at that time, or "wire" when that is not known.
/// What the peer broke on one connection says nothing of another's end.
fn item_of(s: &Scenario, out: &Outcome, v: &crate::monitor::Violation) -> String {
    let mut on = out
        .events
        .iter()
        .filter(|e| e.sent && e.direction == v.sender && e.time_us == v.time_us)
        .filter_map(|e| match wire::parse(&e.frame)?.packet {
            Packet::Ip(ip) => match ip.transport {
                Transport::Tcp(t) => Some(item_on(s, t.sport, t.dport)),
                _ => None,
            },
            _ => None,
        });
    match on.next() {
        Some(first) if on.all(|item| item == first) => first,
        _ => "wire".into(),
    }
}

/// Whether a connection that the stack under test is done with is left
/// out, since the guest's application has not reported.
fn unreported(real_time: bool, reported: bool, side: &SubjectSide, class: Class) -> bool {
    real_time && !reported && side.synchronized() && class != Class::Stuck
}

fn final_state(side: &SubjectSide) -> Option<TcpState> {
    side.state()
}

fn classify(s: &Scenario, out: &Outcome, i: usize) -> Class {
    let side = &out.subject[i];
    // The guest's application reports only when its socket calls return
    // (accept waits through a half-open handshake, reads time out): in a
    // real-time run the stack under test being done is the end.
    let done = side.done_at.is_some() && (out.peer_ended[i] || out.real_time);
    // A passive socket can return to listening when the peer's attempt ends.
    let returned_to_listen = s.conns[i].open == Open::SubjectListens
        && out.peer_ended[i]
        && side.state() == Some(TcpState::Listen)
        && side.entered(TcpState::SynReceived)
        && !side.synchronized();
    if !done && !returned_to_listen {
        return Class::Stuck;
    }
    if !side.synchronized() {
        return Class::Never;
    }
    let peer = out.peer[i].as_ref();
    let clean = side.fin
        && peer.is_some_and(|p| p.err == "none" && p.rx == side.tx && p.tx == side.rx)
        && !matches!(s.conns[i].open, Open::ClosedPort);
    if clean {
        Class::Complete
    } else {
        Class::Broken
    }
}

#[allow(
    clippy::too_many_lines,
    reason = "the outcome checks of each connection, in order"
)]
fn tcp_checks(s: &Scenario, out: &Outcome, j: &mut Judged) {
    let stream = stream_rule(s, out);
    for (i, v) in &stream {
        j.findings.push(finding(
            v.rule,
            "RFC 9293 3.4",
            Level::Must,
            if v.sender == Direction::Out {
                Who::Subject
            } else {
                Who::Peer
            },
            format!("conn {i}"),
            v.detail.clone(),
        ));
    }
    for i in 0..s.conns.len() {
        let side = &out.subject[i];
        let item = format!("conn {i}");
        let sender_wrong = |d: Direction| stream.iter().any(|(k, v)| (*k, v.sender) == (i, d));
        let class = classify(s, out, i);
        let mut spoil = spoilers(s, out, i);
        // A connection still open on both ends at the limit was given up by
        // neither.
        if class == Class::Stuck && side.state() != Some(TcpState::Closed) && !out.peer_ended[i] {
            spoil.retain(|(rule, _)| *rule != "give-up");
        }
        let peer = out.peer[i].as_ref();
        // Every octet read is the stream's, in order, once.
        // A forged SYN that set the listener's IRS (RFC 9293 3.10.7.2)
        // shifts the peer's text, as in Linux.
        let forged_irs = spoil.iter().any(|(r, _)| *r == "forged-syn")
            && super::peer_faults::irs_not_the_peers(s, out, i);
        // So does an echo without the urgent octets, from the first on.
        let echoed = |bad| {
            super::echo::without_urgent(s, out, i).is_some_and(|echo| echo.differs == Some(bad))
        };
        if let Some(bad) = side.bad
            && !sender_wrong(Direction::In)
            && !forged_irs
            && !echoed(bad)
        {
            j.findings.push(finding(
                "octets-read",
                "RFC 9293 3.10.7.4 seventh step (text in order, once)",
                Level::Must,
                if super::peer_faults::took_a_wrong_syn_ack(s, out, i) {
                    Who::Peer
                } else {
                    Who::Subject
                },
                item.clone(),
                format!("octet {bad} read was not the peer's"),
            ));
        }
        // Every octet acknowledged was read: the application reads to the
        // end unless it aborts.
        let acknowledged = acknowledged(out, &s.conns[i]);
        if side.done_at.is_some() && side.aborted_in.is_none() && acknowledged > side.rx {
            j.findings.push(finding(
                "acked-unread",
                "RFC 9293 3.6.1 (the close sequence delivers buffered data reliably)",
                Level::Must,
                Who::Subject,
                item.clone(),
                format!(
                    "acknowledged {acknowledged} octets and gave {} to read; states {}",
                    side.rx,
                    states(side)
                ),
            ));
        }
        if let Some(p) = peer {
            if let Some(bad) = p.bad
                && !sender_wrong(Direction::Out)
            {
                j.findings.push(finding(
                    "octets-read",
                    "RFC 9293 3.10.7.4 seventh step (text in order, once)",
                    Level::Must,
                    Who::Peer,
                    item.clone(),
                    format!("octet {bad} the peer read was not the stack under test's"),
                ));
            }
            if p.rx > side.tx {
                j.findings.push(finding(
                    "octets-invented",
                    "RFC 9293 3.4",
                    Level::Must,
                    // With no more than the program's octets on the wire,
                    // each right, the peer gave some to read twice
                    // (300210001441: FreeRTOS, each copy of an urgent
                    // segment).
                    if !sender_wrong(Direction::Out) && octets_sent(out, &s.conns[i]) <= side.tx {
                        Who::Peer
                    } else {
                        Who::Either
                    },
                    item.clone(),
                    format!("the peer read {} octets of {} sent", p.rx, side.tx),
                ));
            }
            // What the peer's application sent: its count, or, when its
            // sending ended in an error, up to what its plan had. A write
            // that fails may have put octets in a SYN it does not count:
            // Linux's tcp_sendmsg_fastopen counts them only "if
            // (tp->fastopen_req)", which "could already be freed in
            // __inet_stream_connect if the connection times out or gets
            // rst", and a write with nothing else copied returns the error
            // (DST round 513, 300002915375: Linux 7.3.9 with Fast Open sent
            // 1420 octets in its SYN, then resent them, and its write
            // returned EPIPE after the reset). What they were is still
            // judged octet by octet (`bad`).
            let planned = match s.conns[i].peer.mode {
                Mode::Source(n) | Mode::Duplex(n) | Mode::Trickle(n, _) => n,
                _ => 0,
            };
            let sent = if p.err == "none" {
                p.tx
            } else {
                p.tx.max(planned)
            };
            if side.rx > sent && !matches!(s.conns[i].peer.mode, Mode::Echo) {
                j.findings.push(finding(
                    "octets-invented",
                    "RFC 9293 3.4",
                    Level::Must,
                    Who::Either,
                    item.clone(),
                    format!("read {} octets of the {sent} the peer sent", side.rx),
                ));
            }
        }
        // Linux's application that never reported says nothing about the
        // octets: only the stack under test's side is judged then. One
        // still open at the limit is a hang all the same: the application
        // may be waiting for what the stack under test never sent.
        let unreported = unreported(out.real_time, peer.is_some(), side, class);
        if spoil.is_empty() && !unreported {
            let why = match class {
                Class::Complete => None,
                Class::Stuck => Some("not over at the limit (a hang)".to_owned()),
                Class::Never => Some("never synchronized".to_owned()),
                Class::Broken => Some(format!(
                    "ended without every octet and both FINs: read {} (FIN {}) of {:?}, sent {}; peer {:?}; states {}",
                    side.rx,
                    side.fin,
                    peer.map(|p| p.tx),
                    side.tx,
                    peer,
                    states(side)
                )),
            };
            if let Some(why) = why {
                let slow = class == Class::Stuck
                    && (moving(out, s, i)
                        || still_growing(out, &s.conns[i]) && !at_rest(out, &s.conns[i]));
                j.findings.push(finding(
                    match class {
                        Class::Stuck if slow => "slow",
                        Class::Stuck => "hang",
                        Class::Never => "no-connection",
                        _ => "incomplete",
                    },
                    "RFC 9293 3.8.1 (retransmission), 3.6 (closing)",
                    if slow { Level::Should } else { Level::Must },
                    Who::Either,
                    item.clone(),
                    format!(
                        "{}{why}; states {}",
                        if slow {
                            "data still moving at the limit: "
                        } else {
                            ""
                        },
                        states(side)
                    ),
                ));
            }
            j.findings
                .extend(super::peer_faults::faults(s, out, i, class));
            if super::peer_faults::took_everything(s, out, i) {
                j.took.insert(item.clone());
            }
            if class == Class::Stuck
                && let Some(f) = syn_never_sent(s, out, i)
                    .or_else(|| peer_stopped_retransmitting(s, out, i))
                    .or_else(|| peer_refused_data_in_window(s, out, i))
            {
                j.findings.push(f);
            }
        } else if class == Class::Stuck
            && let Some(f) = syn_never_sent(s, out, i)
        {
            j.findings.push(f);
        } else if class == Class::Stuck
            && !(spoil.iter().any(|(r, _)| *r == "dad-duplicate")
                || stuck_allowed(side, out.peer_ended[i])
                // A half-open row of a listener that its user timeout or a
                // hard ICMP error ended (RFC 1122 4.2.3.9) was never handed
                // to the program: it shows no state (300002645727,
                // 1400000033111).
                || (s.conns[i].open == Open::SubjectListens
                    && side.states.is_empty()
                    && spoil.iter().any(|(r, _)| matches!(*r, "give-up" | "hard-icmp"))))
            // A listener a flood took may be back in LISTEN while the peer
            // waits on a SYN cookie whose ACK was lost (RFC 4987 3.6).
            && !(side.state() == Some(TcpState::Listen)
                && spoil.iter().any(|(r, _)| {
                    *r == "listener-taken"
                        // So may one whose half-open row a forged RST or SYN
                        // ended.
                        || matches!(*r, "forged-rst-in-window" | "forged-syn")
                            && !side.synchronized()
                            && no_reset_owed(out, side, &s.conns[i])
                        // So may one whose half-open row a hard ICMP error
                        // ended (RFC 1122 4.2.3.9), while the peer's connect
                        // still waits (300005771890).
                        || *r == "hard-icmp"
                            && s.conns[i].open == Open::SubjectListens
                            && !side.synchronized()
                            && hard_icmp_returned_to_listen(s, out, side, i)
                }))
        {
            j.findings.push(finding(
                "hang",
                "RFC 9293 3.8.3 (R2 gives up), 3.6",
                Level::Must,
                Who::Either,
                item.clone(),
                format!(
                    "not over at the limit in {:?}; states {}",
                    final_state(side),
                    states(side)
                ),
            ));
            // An ACK the first check drops ends nothing, whatever else the
            // scenario has (1447500000296: FreeRTOS answered each SYN,ACK
            // with <SEQ=ISS>, and ours stayed in SYN-RECEIVED).
            j.findings.extend(
                super::peer_faults::faults(s, out, i, class)
                    .into_iter()
                    .filter(|f| f.rule == "ack-below-its-sequence"),
            );
        }
        if matches!(class, Class::Never | Class::Stuck) {
            j.findings.extend(super::peer_faults::no_address(s, out, i));
        }
        // A forged SYN from the closed port that reaches the connect before
        // its RST is a simultaneous open (RFC 9293 3.5), and that RST (SEQ
        // 0) falls outside the SYN-RECEIVED window (12502343).
        if s.conns[i].open == Open::ClosedPort
            && side.synchronized()
            && !spoil.iter().any(|(r, _)| *r == "forged-syn")
        {
            j.findings.push(finding(
                "closed-port-synchronized",
                "RFC 9293 3.10.7.1",
                Level::Must,
                Who::Either,
                item.clone(),
                "synchronized with a port nobody listens on".into(),
            ));
        }
        if let Some(e) = &side.open_error
            && !spoil.iter().any(|(r, _)| *r == "dad-duplicate")
        {
            j.findings.push(finding(
                "open-error",
                "RFC 9293 3.10.1",
                Level::Should,
                Who::Subject,
                item,
                format!("OPEN refused: {e}"),
            ));
        }
        j.classes.push((class, spoil));
    }
}

/// Whether no segment of the peer's on `c` but a SYN came to which a listener
/// back in LISTEN owes a reset (RFC 9293 3.10.7.2). One that came in
/// SYN-RECEIVED outside the window of the row's last SYN,ACK is answered
/// with an ACK and dropped (3.10.7.4 first check; Linux `tcp_check_req`
/// calls `send_ack` for it) and owes none (1410600003307). One answered by
/// the reset it owes, which the link dropped, owes nothing more: a reset is
/// not sent again, and a peer with nothing to send asks for none (Linux
/// `tcp_v4_send_reset` sends it once; DST 1431800003775, ours>linux 6.8: a
/// forged SYN ended the half-open row, the peer's ACK of the SYN,ACK then
/// drew `<SEQ=SEG.ACK><CTL=RST>`, the link dropped it, and the peer, a sink,
/// waited).
fn no_reset_owed(out: &Outcome, side: &SubjectSide, c: &super::plan::Conn) -> bool {
    let ours = |t: &Tcp, from_peer: bool| {
        if from_peer {
            t.sport == c.peer_port && t.dport == c.subject_port
        } else {
            t.sport == c.subject_port && t.dport == c.peer_port
        }
    };
    let sent: Vec<_> = out
        .events
        .iter()
        .filter(|e| e.sent)
        .filter_map(|e| {
            let Some(Packet::Ip(ip)) = wire::parse(&e.frame).map(|f| f.packet) else {
                return None;
            };
            let Transport::Tcp(t) = ip.transport else {
                return None;
            };
            Some((e, t))
        })
        .collect();
    // The reset `t` owes (RFC 9293 3.10.7.2), sent next on the connection
    // and dropped by the link.
    let reset_lost = |k: usize, t: &Tcp| {
        sent[k + 1..]
            .iter()
            .find(|(e, u)| e.direction == Direction::Out && ours(u, false))
            .is_some_and(|(e, u)| {
                let form = if t.has(flag::ACK) {
                    u.seq == t.ack && !u.has(flag::ACK)
                } else {
                    u.seq == 0 && u.has(flag::ACK) && u.ack == t.seq.wrapping_add(t.len())
                };
                e.dropped && u.has(flag::RST) && form
            })
    };
    // RCV.NXT and RCV.WND of the last SYN,ACK sent (its window unscaled,
    // RFC 7323 2.2).
    let mut row: Option<(u32, u32)> = None;
    !sent.iter().enumerate().any(|(k, (e, t))| {
        if e.direction == Direction::Out {
            if ours(t, false) && t.has(flag::SYN) && t.has(flag::ACK) {
                row = Some((t.ack, u32::from(t.window)));
            }
            return false;
        }
        if e.dropped || !ours(t, true) || t.has(flag::SYN) {
            return false;
        }
        let before = side.states.iter().rev().find(|(at, _)| *at < e.time_us);
        let changed = side.states.iter().any(|(at, _)| *at == e.time_us);
        let unacceptable = row.is_some_and(|(nxt, wnd)| !acceptable(t.seq, t.len(), nxt, wnd));
        let exempt =
            before.is_some_and(|(_, st)| *st == TcpState::SynReceived) && !changed && unacceptable;
        !exempt && !reset_lost(k, t)
    })
}

/// RFC 9293 3.10.7.4's first check: whether a segment of `len` (counting
/// SYN and FIN) at `seq` is acceptable to RCV.NXT `nxt` and RCV.WND `wnd`.
fn acceptable(seq: u32, len: u32, nxt: u32, wnd: u32) -> bool {
    let inside = |x: u32| x.wrapping_sub(nxt) < wnd;
    match (len, wnd) {
        (0, 0) => seq == nxt,
        (0, _) => inside(seq),
        (_, 0) => false,
        _ => inside(seq) || inside(seq.wrapping_add(len - 1)),
    }
}

/// Whether a receiver reads the ACK of a segment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum AckRead {
    /// RFC 9293 3.10.7.4's first check lets the segment in.
    Yes,
    /// The first check drops it by what the receiver said on the wire, and a
    /// right stack may read it: Linux's `tcp_sequence` takes text that ends
    /// at RCV.NXT and a segment at the right edge, and a window may have
    /// grown since it was last offered.
    Open,
    /// It lies wholly below RCV.NXT: the RFC and Linux drop it.
    No,
}

/// Whether the ACK of `t` is read by a receiver whose last ACK was `nxt` and
/// offered the window up to `edge`.
pub(super) fn ack_read(t: &Tcp, nxt: u32, edge: u32) -> AckRead {
    if acceptable(t.seq, t.len(), nxt, edge.wrapping_sub(nxt)) {
        AckRead::Yes
    } else if super::peer_faults::lt(t.seq.wrapping_add(t.len()), nxt) {
        AckRead::No
    } else {
        AckRead::Open
    }
}

/// Whether connection `i` carried octets not sent before in the last 5 s of
/// the run.
fn moving(out: &Outcome, s: &Scenario, i: usize) -> bool {
    let c = &s.conns[i];
    // The end of the octets each way sent before; a probe or a resending
    // of octets sent before is no new data (1414500000411).
    let mut ends: [Option<u32>; 2] = [None, None];
    let since = out.elapsed - 5_000_000;
    out.events.iter().filter(|e| e.sent).any(|e| {
        let Some(t) = wire::parse(&e.frame).and_then(|f| match f.packet {
            Packet::Ip(ip) => match ip.transport {
                Transport::Tcp(t)
                    if !t.payload.is_empty()
                        && (t.sport == c.subject_port || t.dport == c.subject_port) =>
                {
                    Some(t)
                }
                _ => None,
            },
            _ => None,
        }) else {
            return false;
        };
        let way = usize::from(e.direction == Direction::Out);
        let end = t.seq.wrapping_add(t.payload.len() as u32);
        let new = ends[way].is_none_or(|old| (end.wrapping_sub(old) as i32) > 0);
        if new {
            ends[way] = Some(end);
        }
        new && e.time_us > since
    })
}

/// Stuck at the limit is allowed only waiting on a peer that may be gone:
/// FIN-WAIT-2 has no timer (RFC 9293 3.6), and R2 is at least 100 s
/// (RFC 9293 3.8.3), so SYN-SENT, ESTABLISHED, FIN-WAIT-1, CLOSING,
/// LAST-ACK and CLOSE-WAIT with retransmissions may outlast the limit.
/// Whether a spoiled connection may be unfinished at the limit: a side
/// still open, one that was done, or a listener that never synchronized
/// after the peer's attempt ended (the peer's connect was reset or ended by
/// an ICMP error before the listener saw it).
/// Whether a hard ICMP error about a segment of row `i` reached the stack
/// under test while the row was in SYN-RECEIVED, and the row's next state, at
/// or after it, is LISTEN: the error ended the half-open row (RFC 1122
/// 4.2.3.9).
fn hard_icmp_returned_to_listen(s: &Scenario, out: &Outcome, side: &SubjectSide, i: usize) -> bool {
    out.injected.iter().any(|inj| {
        matches!(inj.net, Net::Icmp(k, Direction::Out, icmp) if k == i && hard_icmp(icmp, s.conns[i].v6))
            && side.states.windows(2).any(|w| {
                w[0].1 == TcpState::SynReceived
                    && w[0].0 <= inj.at
                    && w[1].1 == TcpState::Listen
                    && w[1].0 >= inj.at
            })
    })
}

fn stuck_allowed(side: &SubjectSide, peer_ended: bool) -> bool {
    side.state().is_some_and(|st| {
        !matches!(st, TcpState::Closed | TcpState::TimeWait | TcpState::Listen)
            || side.done_at.is_some()
            || (st == TcpState::Listen && peer_ended && !side.synchronized())
    })
}

fn states(side: &SubjectSide) -> String {
    side.states
        .iter()
        .map(|(t, st)| format!("{:.3}:{st:?}", *t as f64 / 1e6))
        .collect::<Vec<_>>()
        .join(" ")
}

/// What may become of an inbound datagram: must arrive once, must not, or
/// either (the rule that allows it).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Expect {
    /// Delivered exactly once.
    Once,
    /// Never delivered (rule, RFC).
    Never(&'static str, &'static str),
    /// Either (rule, RFC).
    Either(&'static str, &'static str),
}

/// How many complete copies of inbound UDP item `item` the wire carries.
///
/// 1 for a datagram sent whole; for one sent in fragments, how many times
/// RFC 791 3.2's reassembly procedure completes it when the plan's
/// fragments are replayed in arrival order. The procedure frees the
/// buffer when the datagram is complete ("(16) free all reassembly
/// resources for this BUFID"), so a later fragment of the same BUFID
/// starts a new one ("(6) ELSE IF no buffer with BUFID is allocated (7)
/// THEN allocate reassembly resources"). Timers are left out, so this is
/// the most a host can deliver. It reads the wire, not a stack.
#[must_use]
pub fn copies(item: UdpItem) -> u64 {
    let Udp::Inbound {
        size,
        fragments: Some(plan),
        ..
    } = item.udp
    else {
        return 1;
    };
    let datagram = vec![0u8; size + 8];
    let (pieces, mut schedule, _) = super::world::fragment_schedule(&datagram, &plan);
    // Arrival order: by sending time; a tie keeps the sending order.
    schedule.sort_by_key(|&(at, _)| at);
    let blocks = datagram.len().div_ceil(8);
    // The buffer: the Fragment Received Bit Table and the Total Data
    // Length, while one is allocated.
    let mut buffer: Option<(Vec<bool>, Option<usize>)> = None;
    let mut done = 0;
    for &(_, k) in &schedule {
        let p = &pieces[k];
        // (2)-(5): a whole datagram flushes the buffer and is submitted.
        if p.offset == 0 && !p.more {
            buffer = None;
            done += 1;
            continue;
        }
        // (6)-(10).
        let (rcvbt, tdl) = buffer.get_or_insert_with(|| (vec![false; blocks], None));
        let first = p.offset / 8;
        let last = (p.offset + p.data.len()).div_ceil(8).min(blocks);
        for bit in rcvbt.iter_mut().take(last).skip(first) {
            *bit = true;
        }
        if !p.more {
            *tdl = Some(p.offset + p.data.len());
        }
        // (12)-(16).
        if let Some(t) = *tdl
            && t > 0
            && rcvbt.iter().take(t.div_ceil(8)).all(|b| *b)
        {
            buffer = None;
            done += 1;
        }
    }
    done
}

/// Whether an overlapping IPv6 fragment arrives while reassembly is still in
/// progress, before non-overlapping fragments complete the datagram within the
/// 60 s RFC 8200 4.5 reassembly lifetime.
fn overlap_before_complete(size: usize, plan: super::plan::Fragments) -> bool {
    let datagram = vec![0u8; size + 8];
    let (pieces, mut schedule, _) = super::world::fragment_schedule(&datagram, &plan);
    schedule.sort_by_key(|&(at, _)| at);
    let mut first_at: Option<i64> = None;
    let mut ranges: Vec<(usize, usize)> = Vec::new();
    let mut tdl: Option<usize> = None;
    for &(at, idx) in &schedule {
        let piece = &pieces[idx];
        let start = piece.offset;
        let end = piece.offset + piece.data.len();
        if piece.offset == 0 && !piece.more {
            return !ranges.is_empty();
        }
        let origin = *first_at.get_or_insert(at);
        if at - origin >= 60_000_000 {
            return true;
        }
        if ranges.iter().any(|&(lo, hi)| start < hi && lo < end) {
            return true;
        }
        ranges.push((start, end));
        if !piece.more {
            tdl = Some(end);
        }
        if let Some(total) = tdl
            && total > 0
            && ranges.iter().all(|&(_, hi)| hi <= total)
            && ranges.iter().map(|&(lo, hi)| hi - lo).sum::<usize>() == total
        {
            return false;
        }
    }
    true
}

/// How long an IPv6 address stays tentative here: duplicate address
/// detection sends one Neighbor Solicitation and waits `RetransTimer`
/// (RFC 4862 5.1: one transmit; RFC 4861 10: 1 s), with margin.
pub const TENTATIVE_US: i64 = 1_500_000;

/// What RFC 768, 791, 1122, 4862, 5722 and 8200 say of inbound UDP item
/// `item`.
#[must_use]
#[allow(
    clippy::too_many_lines,
    reason = "one rule per RFC requirement, in order"
)]
pub fn expect(item: UdpItem) -> Expect {
    let udp = item.udp;
    // Round 14: addressed elsewhere.
    if let Udp::Inbound { to, open: true, .. } = udp {
        match to {
            To::Own => {}
            To::Other => {
                return Expect::Never(
                    "ip-not-for-me",
                    "RFC 1122 3.2.1.3 (a host MUST silently discard an incoming datagram that is not destined for the host); RFC 8200 4",
                );
            }
            To::Broadcast | To::Multicast | To::LinkBroadcast => {
                return Expect::Either(
                    "udp-group-or-broadcast",
                    "RFC 1122 3.2.1.3, 3.3.6 (a broadcast or multicast datagram; a link-layer broadcast to a unicast address SHOULD be discarded)",
                );
            }
        }
    }
    if let Udp::Inbound {
        v6: true,
        open: true,
        ..
    } = udp
        && item.at < TENTATIVE_US
    {
        return Expect::Either(
            "tentative-address",
            "RFC 4862 5.4 (packets to a tentative address MUST be silently discarded)",
        );
    }
    let Udp::Inbound {
        v6,
        size,
        open,
        checksum,
        fragments,
        ..
    } = udp
    else {
        return Expect::Once;
    };
    if !open {
        return Expect::Never("closed-port", "RFC 768");
    }
    let checksum = if checksum == Checksum::OnesForZero && (size < 2 || size % 2 == 1) {
        Checksum::Right
    } else {
        checksum
    };
    if checksum == Checksum::Bad {
        return Expect::Never("udp-bad-checksum", "RFC 1122 4.1.3.4 (MUST discard)");
    }
    if checksum == Checksum::Zero && v6 {
        return Expect::Never(
            "udp6-zero-checksum",
            "RFC 8200 8.1 (IPv6 receivers MUST discard UDP with a zero checksum)",
        );
    }
    let Some(f) = fragments else {
        return Expect::Once;
    };
    let pieces = (size + 8).div_ceil((f.size / 8).max(1) * 8);
    if f.missing.is_some() && pieces > 0 {
        return Expect::Never("fragment-missing", "RFC 791 3.2, RFC 8200 4.5");
    }
    if f.odd_middle && pieces > 1 {
        return Expect::Never(
            "fragment-odd-length",
            "RFC 8200 4.5 (a fragment with M=1 not a multiple of 8 octets MUST be discarded); RFC 791 3.2 (a hole)",
        );
    }
    if let Some((_, same)) = f.overlap
        && pieces > 0
    {
        if v6 {
            if overlap_before_complete(size, f) {
                return Expect::Never(
                    "fragment-overlap6",
                    "RFC 5722 4 / RFC 8200 4.5 (overlapping fragments: discard the whole datagram)",
                );
            }
            return Expect::Either(
                "fragment-overlap6-after-complete",
                "RFC 5722 4 / RFC 8200 4.5 (non-overlapping fragments completed the datagram before the overlapping fragment arrived)",
            );
        }
        let _ = same;
        return Expect::Either(
            "fragment-overlap4",
            "RFC 791 3.2 leaves overlap to the implementation (RFC 1858 4)",
        );
    }
    if let Some((_, delay)) = f.late {
        if v6 && delay >= 60_000_000 {
            return Expect::Never(
                "reassembly-timeout6",
                "RFC 8200 4.5 (abandon reassembly 60 s after the first fragment)",
            );
        }
        if !v6 && delay > 120_000_000 {
            return Expect::Either(
                "reassembly-timeout4",
                "RFC 1122 3.3.2 (timeout recommended 60 to 120 s)",
            );
        }
        if delay >= 15_000_000 {
            return Expect::Either(
                "reassembly-timeout-value",
                "RFC 1122 3.3.2 / RFC 8200 4.5 (the timeout value is the host's)",
            );
        }
    }
    let total = size + 8 + if v6 { 40 } else { 20 };
    if total > 1500 {
        return Expect::Either(
            "reassembly-beyond-emtu",
            "RFC 1122 3.3.2 (EMTU_R), RFC 8200 5 (1500 octets required)",
        );
    }
    if v6 && f.duplicate.is_some() {
        return Expect::Either(
            "fragment-duplicate6",
            "RFC 8200 4.5 (exact duplicates may be dropped or kept; RFC 5722 4)",
        );
    }
    Expect::Once
}

/// Round 14: when the Neighbor Advertisement answering the stack under
/// test's duplicate address detection was delivered, and its address.
fn dad_found(out: &Outcome) -> Option<(i64, std::net::Ipv6Addr)> {
    let &(sent, target) = out.dad_answers.first()?;
    let at = out
        .events
        .iter()
        .find(|e| {
            !e.sent
                && e.direction == Direction::In
                && e.time_us >= sent
                && wire::parse(&e.frame).is_some_and(|f| {
                    matches!(f.packet, Packet::Ip(ip) if matches!(ip.transport, Transport::Icmp { kind: 136, .. }))
                })
        })
        .map_or(sent, |e| e.time_us);
    Some((at, target))
}

/// Round 14: RFC 4862 5.4.5 after duplicate address detection found the
/// stack under test's address a duplicate: it "MUST NOT be assigned to an
/// interface" (`Host.OwnOnlyAssigned`), so nothing is sent
/// from it; a link-local address formed from the interface identifier
/// disables IP on the interface (SHOULD; `Link.Nd.IpDisabled.noSend`).
fn dad_rules(s: &Scenario, out: &Outcome, j: &mut Judged) {
    if !s.dad_conflict || out.real_time {
        return;
    }
    let Some((at, target)) = dad_found(out) else {
        if s.conns.iter().any(|c| c.v6) {
            j.notes.push("no-dad");
        }
        return;
    };
    let link_local = target.segments()[0] & 0xffc0 == 0xfe80;
    let mut used = false;
    let mut disabled = !link_local;
    for e in out
        .events
        .iter()
        .filter(|e| e.sent && e.direction == Direction::Out && e.time_us > at + 1000)
    {
        let Some(f) = wire::parse(&e.frame) else {
            continue;
        };
        let Packet::Ip(ip) = &f.packet else { continue };
        let std::net::IpAddr::V6(src) = ip.src else {
            continue;
        };
        if src == target && !used {
            used = true;
            j.findings.push(finding(
                "dad-duplicate-used",
                "RFC 4862 5.4.5 (a duplicate address MUST NOT be assigned), 5.4 (OwnOnlyAssigned)",
                Level::Must,
                Who::Subject,
                "run".into(),
                format!(
                    "at {} us: sent from {target}, found a duplicate at {at} us ({})",
                    e.time_us,
                    wire::summary(&f)
                ),
            ));
        }
        if !disabled {
            disabled = true;
            j.findings.push(finding(
                "ip-not-disabled",
                "RFC 4862 5.4.5 (a duplicate link-local address from the interface identifier: IP operation on the interface SHOULD be disabled)",
                Level::Should,
                Who::Subject,
                "run".into(),
                format!(
                    "at {} us: an IPv6 packet sent after {target} was found a duplicate at {at} us ({})",
                    e.time_us,
                    wire::summary(&f)
                ),
            ));
        }
    }
}

/// Round 14: whether UDP item `i`'s first fragment (offset zero) reached
/// the stack under test (the link may have lost it).
fn fragment_zero_delivered(s: &Scenario, out: &Outcome, i: usize, v6: bool) -> bool {
    let id = udp_fragment_id(s, i);
    let id = if v6 { id } else { id & 0xffff };
    out.events
        .iter()
        .filter(|e| !e.sent && e.direction == Direction::In)
        .any(|e| {
            wire::parse(&e.frame).is_some_and(|f| match f.packet {
                Packet::Ip(ip) => ip.fragment.is_some_and(|(off, _, x)| off == 0 && x == id),
                _ => false,
            })
        })
}

/// How long a reassembly is kept (RFC 1122 3.3.2, RFC 8200 4.5: 60 s).
pub(super) const REASSEMBLY_US: i64 = 60_000_000;

/// A reassembly buffer of `may_be_evicted`'s model.
struct Buffer {
    /// When its first fragment came.
    first: i64,
    /// One flag per eight data octets held.
    blocks: Vec<bool>,
    /// The data length, once the last fragment came.
    total: Option<usize>,
    /// IPv6: given up on an overlap, kept until its timeout (RFC 5722 4).
    abandoned: bool,
}

/// What placing a fragment did to its buffer.
enum Placed {
    /// The buffer stays.
    Kept,
    /// The buffer is gone: complete, or (IPv4) discarded on a partial
    /// overlap.
    Gone,
}

/// Places a fragment of `len` data octets at `offset` in `b`: an IPv6
/// overlap abandons the buffer (RFC 5722 4); an IPv4 copy of held octets is
/// ignored and a partial overlap discards the buffer; a
/// buffer with every block up to its end frees (RFC 791 3.2).
fn place(b: &mut Buffer, offset: usize, len: usize, more: bool, v6: bool) -> Placed {
    let (first, last) = (offset / 8, (offset + len).div_ceil(8));
    if b.blocks.len() < last {
        b.blocks.resize(last, false);
    }
    let held = b.blocks[first..last].iter().filter(|x| **x).count();
    if b.abandoned || (v6 && held > 0) {
        b.abandoned = true;
        return Placed::Kept;
    }
    if held > 0 {
        return if held == last - first {
            Placed::Kept
        } else {
            Placed::Gone
        };
    }
    for bit in &mut b.blocks[first..last] {
        *bit = true;
    }
    if !more {
        b.total = Some(offset + len);
    }
    match b.total {
        Some(t)
            if b.blocks.len() >= t.div_ceil(8)
                && b.blocks.iter().take(t.div_ceil(8)).all(|x| *x) =>
        {
            Placed::Gone
        }
        _ => Placed::Kept,
    }
}

/// Whether the reassembly of the datagram with Identification `id` may have
/// been given up before its timeout to make room: while it was unfinished, a fragment of another
/// datagram arrived that would start a new reassembly when every slot of the
/// stack under test (`fictionet_layer_ip::SLOTS`, each holding up to the
/// data octets its reassembly arena gives a slot, `data_in` of the arena
/// the difftest configures for a 9000-octet MTU; a piece past that takes no
/// slot) held an unfinished one. An evicted reassembly did not time
/// out, so it owes no Time Exceeded (RFC 792 code 1, RFC 1122 3.3.2 tie it
/// to the timer). The fragments the stack under test received are replayed
/// in arrival order through RFC 791 3.2's procedure (`place`): a buffer per
/// datagram, freed when complete, given up at the timeout; a fragment of a
/// datagram with no buffer starts one.
/// Whether a Linux peer may have refused the fragments that came at `at`
/// with its reassembly memory full: it refuses every new fragment while
/// its queues of the family hold more than `ipfrag_high_thresh`, 4 MiB
/// for IPv4 and for IPv6 (`ip_fragment.c` `ipv4_frags_init_net`:
/// `high_thresh = 4 * 1024 * 1024`; `include/net/ipv6.h`
/// `IPV6_FRAG_HIGH_THRESH` 4194304; `inet_frag_find`: `if (!high_thresh ||
/// frag_mem_limit(fqdir) > high_thresh) return NULL`). Its queues held
/// more at the end of the run, and an item in fragments of the family
/// came no later than `at`, which may have filled them first; a queue goes
/// only when complete or at `ipfrag_time` (30 s, IPv6 60 s). DST
/// 1449800000996 (ours>linux): 59085 octets in fragments of 16 at 213 us
/// left one IPv4 queue of 4194760 octets, and 6 octets in fragments of 8
/// at 217 ms were never delivered.
pub(super) fn linux_fragments_full(s: &Scenario, out: &Outcome, at: i64, v6: bool) -> bool {
    const HIGH_THRESH: u64 = 4 * 1024 * 1024;
    let in_pieces = |item: &UdpItem| match item.udp {
        Udp::Inbound {
            v6: w, fragments, ..
        } => w == v6 && fragments.is_some(),
        Udp::Outbound { v6: w, size, .. } => {
            w == v6 && size + 8 + if v6 { 40 } else { 20 } > usize::from(s.mtu)
        }
    };
    out.real_time
        && out
            .peer_frag_memory
            .is_some_and(|(four, six)| if v6 { six } else { four } > HIGH_THRESH)
        && s.udp.iter().any(|other| other.at <= at && in_pieces(other))
}

pub(super) fn may_be_evicted(out: &Outcome, id: u32, v6: bool) -> bool {
    let id = if v6 { id } else { id & 0xffff };
    let data_max = fictionet_layer_ip::reassembly_data(9000);
    let mut buffers: Vec<((std::net::IpAddr, std::net::IpAddr, u32), Buffer)> = Vec::new();
    let mut mine: Option<(std::net::IpAddr, std::net::IpAddr, u32)> = None;
    for &(at, src, dst, x, offset, len, more) in &out.fragments_in {
        buffers.retain(|(_, b)| at < b.first + REASSEMBLY_US);
        let key = (src, dst, x);
        let offset = offset as usize;
        // A piece past what one slot holds is refused before it takes a slot.
        if len > data_max || offset > data_max - len {
            continue;
        }
        if x == id && mine.is_none() && src.is_ipv6() == v6 {
            mine = Some(key);
        }
        let slot = if let Some(k) = buffers.iter().position(|(kk, _)| *kk == key) {
            k
        } else {
            if buffers.len() >= fictionet_layer_ip::SLOTS {
                if mine.is_some_and(|m| buffers.iter().any(|(kk, _)| *kk == m)) {
                    return true;
                }
                if let Some((oldest, _)) =
                    buffers.iter().enumerate().min_by_key(|(_, (_, b))| b.first)
                {
                    buffers.remove(oldest);
                }
            }
            let fresh = Buffer {
                first: at,
                blocks: Vec::new(),
                total: None,
                abandoned: false,
            };
            buffers.push((key, fresh));
            buffers.len() - 1
        };
        if let Placed::Gone = place(&mut buffers[slot].1, offset, len, more, src.is_ipv6()) {
            buffers.remove(slot);
        }
    }
    false
}

/// Round 14: the ICMP Time Exceeded (code 1, fragment reassembly time
/// exceeded) the stack under test sent quoting UDP item `i`'s first
/// fragment.
fn time_exceeded_for(s: &Scenario, out: &Outcome, i: usize, v6: bool) -> bool {
    let port = udp_port(s, i);
    out.events
        .iter()
        .filter(|e| e.sent && e.direction == Direction::Out)
        .any(|e| {
            let Some(f) = wire::parse(&e.frame) else {
                return false;
            };
            let Packet::Ip(ip) = f.packet else {
                return false;
            };
            let Transport::Icmp {
                kind, code, body, ..
            } = ip.transport
            else {
                return false;
            };
            if (kind, code) != if v6 { (3, 1) } else { (11, 1) } {
                return false;
            }
            let quoted = body.get(4..).unwrap_or(&[]);
            let Some(v) = super::frames::view(quoted) else {
                return false;
            };
            let at = v.header + if v6 && v.protocol == 44 { 8 } else { 0 };
            quoted
                .get(at + 2..at + 4)
                .is_some_and(|p| u16::from_be_bytes([p[0], p[1]]) == port)
        })
}

#[allow(
    clippy::too_many_lines,
    reason = "the checks of each UDP item, in order"
)]
fn udp_checks(s: &Scenario, out: &Outcome, j: &mut Judged) {
    let after_mtu = |at: i64| {
        out.mtu_changes
            .iter()
            .any(|(t, m)| *t <= at + 1_000_000 && *m < s.mtu)
            // Or told so without a change: the path's MTU is the host's, not
            // the connection's (RFC 1191 6.2; 990000015865).
            || out
                .injected
                .iter()
                .any(|e| e.at <= at + 1_000_000 && matches!(e.net, Net::Icmp(_, Direction::Out, Icmp::TooBig(m)) if m < s.mtu))
    };
    for (i, item) in s.udp.iter().enumerate() {
        let u = &out.udp[i];
        let name = format!("udp {i}");
        let delivered = u.linux_count.unwrap_or(u.got.len() as u64);
        j.delivered.push(delivered);
        // Content: in-process receivers give the octets.
        if u.linux_count.is_none() {
            for d in &u.got {
                // With an overlap of other octets, each octet may be either
                // copy's (RFC 791 3.2 leaves which to the implementation).
                let either = |alt: &Vec<u8>| {
                    d.len() == u.payload.len()
                        && d.iter()
                            .zip(&u.payload)
                            .zip(alt)
                            .all(|((x, a), b)| x == a || x == b)
                };
                if *d != u.payload && !u.alternative.as_ref().is_some_and(either) {
                    j.findings.push(finding(
                        "udp-octets",
                        "RFC 768, RFC 791 3.2 (reassembly)",
                        Level::Must,
                        match item.udp {
                            Udp::Inbound { .. } => Who::Subject,
                            Udp::Outbound { .. } => Who::Either,
                        },
                        name.clone(),
                        format!(
                            "a datagram of {} octets delivered that is not the one sent ({} octets)",
                            d.len(),
                            u.payload.len()
                        ),
                    ));
                }
            }
        }
        // Round 14: an IPv6 address found a duplicate.
        let dad = dad_found(out).filter(|_| s.dad_conflict && !out.real_time);
        let v6_item = matches!(
            item.udp,
            Udp::Inbound { v6: true, .. } | Udp::Outbound { v6: true, .. }
        );
        if let Some((at, _)) = dad
            && v6_item
        {
            if matches!(item.udp, Udp::Inbound { to: To::Own, .. }) && item.at > at && delivered > 0
            {
                j.findings.push(finding(
                    "dad-duplicate-used",
                    "RFC 4862 5.4.5 (a duplicate address MUST NOT be assigned), 5.4 (packets to it are not taken)",
                    Level::Must,
                    Who::Subject,
                    name,
                    format!(
                        "delivered {delivered} times at {} us to an address found a duplicate at {at} us",
                        item.at
                    ),
                ));
            }
            continue;
        }
        match item.udp {
            Udp::Inbound {
                open,
                checksum,
                fragments,
                v6,
                size,
                to,
            } => {
                let who = if out.real_time {
                    Who::Peer
                } else {
                    Who::Subject
                };
                if to == To::LinkBroadcast && delivered > 0 {
                    // RFC 1122 3.3.6's SHOULD, which the spec lets a host
                    // follow or not (Ipv4HostDelivery).
                    j.notes.push("link-broadcast-taken");
                }
                if to != To::Own && !out.real_time && u.port_unreachable {
                    j.findings.push(finding(
                        "icmp-error-forbidden",
                        "RFC 1122 3.2.2 (an ICMP error MUST NOT be sent for a datagram to an IP broadcast or multicast address or sent as a link-layer broadcast), 3.2.1.3 (silently discard); RFC 4443 2.4(e)",
                        Level::Must,
                        Who::Subject,
                        name.clone(),
                        format!("an ICMP port unreachable for {:?}", item.udp),
                    ));
                }
                // RFC 1122 3.3.2 (MUST, IPv4), RFC 8200 4.5 (should,
                // IPv6): a reassembly that times out with fragment zero
                // received is reported with a Time Exceeded, code 1.
                if let Some(f) = fragments
                    && let Some(m) = f.missing
                    && to == To::Own
                    && !out.real_time
                    && f.overlap.is_none()
                    && !f.odd_middle
                    && f.late.is_none()
                    // RFC 8200 4.5: an exact copy may be taken for an overlap,
                    // which ends the reassembly with no ICMP error.
                    && !(v6 && f.duplicate.is_some())
                    && !(v6 && item.at < TENTATIVE_US)
                {
                    let pieces = (size + 8).div_ceil((f.size / 8).max(1) * 8);
                    let held = if v6 { 65_000_000 } else { 125_000_000 };
                    let near = s.udp.iter().enumerate().any(|(k, other)| {
                        k != i
                            && (other.at - item.at).abs() < 2_000_000
                            && matches!(other.udp, Udp::Inbound { fragments: Some(g), .. } if g.missing.is_some())
                    });
                    // Within the EMTU_R every host must reassemble (RFC
                    // 1122 3.3.2: 576; RFC 8200 5: 1500); a larger datagram
                    // may be refused whole, with no reassembly to time out.
                    let within = size + 8 + if v6 { 40 } else { 20 } <= if v6 { 1500 } else { 576 };
                    if pieces > 1
                        && within
                        && m.min(pieces - 1) > 0
                        && out.elapsed >= item.at + held
                        && !near
                        && fragment_zero_delivered(s, out, i, v6)
                        && !time_exceeded_for(s, out, i, v6)
                        && !may_be_evicted(out, udp_fragment_id(s, i), v6)
                    {
                        j.findings.push(finding(
                            "reassembly-time-exceeded",
                            if v6 {
                                "RFC 8200 4.5 (the first fragment received: a Time Exceeded, Fragment Reassembly Time Exceeded, should be sent)"
                            } else {
                                "RFC 1122 3.3.2 (on timeout the datagram MUST be discarded and an ICMP Time Exceeded sent, if fragment zero has been received)"
                            },
                            if v6 { Level::Should } else { Level::Must },
                            Who::Subject,
                            name.clone(),
                            format!(
                                "fragment {} of {pieces} never sent, fragment zero delivered at {} us; no Time Exceeded by {} us",
                                m.min(pieces - 1),
                                item.at,
                                out.elapsed
                            ),
                        ));
                    }
                }
                // Each complete copy the wire carried may be delivered
                // (RFC 791 3.2 frees the buffer on completion; RFC 768:
                // "delivery and duplicate protection are not guaranteed").
                let copies = copies(*item);
                let evicted = delivered == 0
                    && fragments.is_some()
                    && (!out.real_time && may_be_evicted(out, udp_fragment_id(s, i), v6)
                        || linux_fragments_full(s, out, item.at, v6));
                match expect(*item) {
                    Expect::Once if (delivered == 0 && !evicted) || delivered > copies => {
                        j.findings.push(finding(
                            "udp-delivery",
                            "RFC 768, RFC 791 3.2, RFC 8200 4.5",
                            Level::Must,
                            who,
                            name.clone(),
                            if copies == 1 {
                                format!(
                                    "delivered {delivered} times, once expected ({:?})",
                                    item.udp
                                )
                            } else {
                                format!(
                                    "delivered {delivered} times, 1 to {copies} expected (the complete copies on the wire) ({:?})",
                                    item.udp
                                )
                            },
                        ));
                    }
                    Expect::Never(rule, rfc) if delivered > 0 => j.findings.push(finding(
                        rule,
                        rfc,
                        Level::Must,
                        who,
                        name.clone(),
                        format!(
                            "delivered {delivered} times, never expected ({:?})",
                            item.udp
                        ),
                    )),
                    Expect::Either(..) if delivered > copies => j.findings.push(finding(
                        "udp-delivered-twice",
                        "RFC 791 3.2 (one datagram per complete copy)",
                        Level::Must,
                        who,
                        name.clone(),
                        format!(
                            "delivered {delivered} times, the wire carried {copies} complete copies ({:?})",
                            item.udp
                        ),
                    )),
                    _ => {}
                }
                // A complete, valid datagram to a closed port: ICMP port
                // unreachable (in-process only: the wire shows it).
                let valid = checksum != Checksum::Bad && !(v6 && checksum == Checksum::Zero);
                let complete = fragments.is_none_or(|f| {
                    f.missing.is_none() && !f.odd_middle && f.late.is_none() && f.overlap.is_none()
                });
                let tentative = v6 && item.at < TENTATIVE_US;
                // RFC 1122 3.2.2.8 (MAY) and RFC 4443 2.4(f) (MUST) let a
                // host rate-limit its ICMP errors: one owed per second.
                let limited = s.udp.iter().enumerate().any(|(k, other)| {
                    k != i
                        && matches!(other.udp, Udp::Inbound { open: false, .. })
                        && other.at <= item.at
                        && item.at - other.at < 1_000_000
                        && (other.at, k) < (item.at, i)
                });
                if !out.real_time && !open && !tentative && to == To::Own {
                    if valid
                        && complete
                        && !limited
                        && !u.port_unreachable
                        && size + 48 <= 1500
                        && !error_replaced_while_resolving(s, out, i, v6)
                        && !may_be_evicted(out, udp_fragment_id(s, i), v6)
                    {
                        j.findings.push(finding(
                            "port-unreachable",
                            "RFC 1122 4.1.3.1 (SHOULD), RFC 4443 3.1",
                            Level::Should,
                            Who::Subject,
                            name.clone(),
                            "no ICMP port unreachable for a datagram to a closed port".into(),
                        ));
                    }
                    if !valid && u.port_unreachable {
                        j.findings.push(finding(
                            "icmp-for-discarded",
                            "RFC 1122 4.1.3.4 (silently discard)",
                            Level::Must,
                            Who::Subject,
                            name,
                            "ICMP port unreachable for a datagram that must be silently discarded"
                                .into(),
                        ));
                    }
                }
            }
            Udp::Outbound { open, size, v6 } => {
                let refused = u.refused.is_some();
                let fits = size + 8 + if v6 { 40 } else { 20 } <= usize::from(s.mtu);
                // Beyond 1500 octets in-process receivers need not
                // reassemble (RFC 1122 3.3.2 EMTU_R, RFC 8200 5); Linux does.
                let reassembled = fits || out.real_time;
                if open
                    && !refused
                    && delivered != 1
                    && reassembled
                    && !after_mtu(item.at)
                    && !(v6 && item.at < TENTATIVE_US)
                    && !datagram_replaced_while_resolving(s, out, i, v6)
                    && !(delivered == 0 && !fits && linux_fragments_full(s, out, item.at, v6))
                {
                    j.findings.push(finding(
                        "udp-sent-delivery",
                        "RFC 768; RFC 791 3.2 / RFC 8200 4.5 (fragmentation)",
                        Level::Must,
                        Who::Either,
                        name.clone(),
                        format!("sent {size} octets, delivered {delivered} times"),
                    ));
                }
                let tentative_unaddressable =
                    v6 && item.at < TENTATIVE_US && u.refused.as_deref() == Some("Unaddressable");
                if refused && fits && !tentative_unaddressable {
                    j.findings.push(finding(
                        "udp-send-refused",
                        "RFC 768",
                        Level::Must,
                        Who::Subject,
                        name,
                        format!(
                            "a {size}-octet datagram that fits the MTU refused: {}",
                            u.refused.clone().unwrap_or_default()
                        ),
                    ));
                }
            }
        }
    }
}

/// A listener left in LISTEN because the peer, whose part was the active
/// OPEN, never put a SYN of the connection on the wire, nor asked the link
/// for the listener's address of that family (so the listener had nothing
/// to answer). An active OPEN sends a SYN (RFC 9293 3.10.1); the hang is
/// the peer's. smoltcp 0.14 holds every neighbour request behind one
/// global silence (`iface/neighbor.rs` `silent_until`), so a neighbour that
/// never answers starves the rest (300001416027: ARP for 10.0.0.1 never
/// sent while the Neighbor Solicitation for an address the listener's DAD
/// found duplicated took the one request a second).
fn syn_never_sent(s: &Scenario, out: &Outcome, i: usize) -> Option<Finding> {
    let c = &s.conns[i];
    let side = &out.subject[i];
    // Still listening when the run ended (the world's close at the end
    // moves it to CLOSED).
    let listening = side.entered(TcpState::Listen);
    if c.open != Open::SubjectListens
        || !listening
        || side.entered(TcpState::SynReceived)
        || side.synchronized()
    {
        return None;
    }
    let listener = crate::scenarios::subject_ip(c.v6);
    let mut asked = false;
    for e in out
        .events
        .iter()
        .filter(|e| e.sent && e.direction == Direction::In)
    {
        match wire::parse(&e.frame).map(|f| f.packet) {
            Some(Packet::Arp { op: 1, target, .. }) if target == listener => asked = true,
            Some(Packet::Ip(ip)) => match &ip.transport {
                Transport::Tcp(t)
                    if t.has(flag::SYN) && t.sport == c.peer_port && t.dport == c.subject_port =>
                {
                    return None;
                }
                Transport::Icmp {
                    kind: 135, body, ..
                } if body.len() >= 20
                    && body[4..20]
                        .try_into()
                        .is_ok_and(|a: [u8; 16]| std::net::IpAddr::from(a) == listener) =>
                {
                    asked = true;
                }
                _ => {}
            },
            _ => {}
        }
    }
    (!asked).then(|| {
        finding(
            "syn-never-sent",
            "RFC 9293 3.10.1 (an active OPEN sends a SYN); RFC 1122 2.3.2.1 (ARP requests limited per destination)",
            Level::Must,
            Who::Peer,
            format!("conn {i}"),
            format!(
                "the peer's OPEN at {} us never sent a SYN, nor asked for {listener}",
                c.peer_at
            ),
        )
    })
}

/// A synchronized connection left stuck because the peer sent data or a FIN
/// that remained unacknowledged and then went completely silent past the
/// largest RTO, 120 s as Linux's `TCP_RTO_MAX` (RFC 6298 2.5 allows a
/// maximum of at least 60 s), without retransmitting, probing or aborting.
fn peer_stopped_retransmitting(s: &Scenario, out: &Outcome, i: usize) -> Option<Finding> {
    const SILENCE_US: i64 = 125_000_000;
    let c = &s.conns[i];
    let side = &out.subject[i];
    if !side.synchronized() || side.aborted_in.is_some() || out.peer_ended[i] {
        return None;
    }
    let seq_lt = |a: u32, b: u32| (b.wrapping_sub(a) as i32) > 0;
    let mut peer_last_tx: Option<i64> = None;
    let mut peer_max_end: Option<u32> = None;
    let mut subject_max_ack: Option<u32> = None;
    for e in &out.events {
        let Some(Packet::Ip(ip)) = wire::parse(&e.frame).map(|f| f.packet) else {
            continue;
        };
        let Transport::Tcp(t) = ip.transport else {
            continue;
        };
        if e.sent
            && e.direction == Direction::In
            && t.sport == c.peer_port
            && t.dport == c.subject_port
        {
            if t.has(flag::RST) {
                return None;
            }
            peer_last_tx = Some(e.time_us);
            if !t.has(flag::SYN) && (!t.payload.is_empty() || t.has(flag::FIN)) {
                let end = t.seq.wrapping_add(t.len());
                if peer_max_end.is_none_or(|m| seq_lt(m, end)) {
                    peer_max_end = Some(end);
                }
            }
        } else if e.direction == Direction::Out
            && t.sport == c.subject_port
            && t.dport == c.peer_port
        {
            if e.sent && t.has(flag::RST) {
                return None;
            }
            // Only an ACK that came to the peer tells it its octets came:
            // one the link dropped leaves them outstanding, to be resent
            // (RFC 6298 5.4; DST 1426500000186, ours>gvisor), and a replay
            // counts as any other (200003016720, smol>ours). One for octets
            // not sent does not.
            if !e.sent
                && t.has(flag::ACK)
                && !t.has(flag::SYN)
                && peer_max_end.is_none_or(|m| !seq_lt(m, t.ack))
                && subject_max_ack.is_none_or(|a| seq_lt(a, t.ack))
            {
                subject_max_ack = Some(t.ack);
            }
        }
    }
    let (Some(last_tx), Some(max_end), Some(ack)) = (peer_last_tx, peer_max_end, subject_max_ack)
    else {
        return None;
    };
    if !seq_lt(ack, max_end)
        || out.elapsed - last_tx <= SILENCE_US
        || !super::peer_faults::acknowledged_rightly(&super::peer_faults::read(s, out, i).0)
    {
        return None;
    }
    Some(finding(
        "peer-stopped-retransmitting",
        "RFC 9293 3.8.1 (retransmission), 3.8.6.1 (zero-window probing), RFC 6298 2.5 (a maximum RTO), Linux TCP_RTO_MAX 120 s",
        Level::Must,
        Who::Peer,
        format!("conn {i}"),
        format!(
            "the peer left octets up to {max_end} unacknowledged past {ack} and sent nothing after {last_tx} us (silent for {} ms)",
            (out.elapsed - last_tx) / 1000
        ),
    ))
}

/// A connection left stuck because the peer never took the subject's data
/// at its RCV.NXT, inside the window it advertised, though the link carried
/// it three times or more over more than the 60 s RTO ceiling: RFC 9293
/// 3.10.7.4 holds such a segment acceptable ("RCV.NXT =< SEG.SEQ <
/// RCV.NXT+RCV.WND"), and its text is taken and acknowledged ("Send an
/// acknowledgment of the form: <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>"). DST
/// 1421500004525, ours>gvisor conn 1: gVisor kept its ACK at ours's first
/// octet with a window of 256 through nine resends of 14 octets over 102 s
/// while it sent on.
fn peer_refused_data_in_window(s: &Scenario, out: &Outcome, i: usize) -> Option<Finding> {
    const SPAN_US: i64 = 60_000_000;
    let c = &s.conns[i];
    let side = &out.subject[i];
    if !side.synchronized() || side.aborted_in.is_some() || out.peer_ended[i] {
        return None;
    }
    // The shift of the peer's window field: both SYNs offer a scale.
    let (mut offered, mut shift) = (false, None);
    // The peer's last ACK and window, and the subject's offers of data at it.
    let mut peer: Option<(u32, u32)> = None;
    let mut offers: Vec<(i64, u32)> = Vec::new();
    for e in out.events.iter().filter(|e| e.sent) {
        let Some(Packet::Ip(ip)) = wire::parse(&e.frame).map(|f| f.packet) else {
            continue;
        };
        let Transport::Tcp(t) = ip.transport else {
            continue;
        };
        let out_way = e.direction == Direction::Out;
        let ports = if out_way {
            (c.subject_port, c.peer_port)
        } else {
            (c.peer_port, c.subject_port)
        };
        if (t.sport, t.dport) != ports {
            continue;
        }
        if t.has(flag::RST) {
            return None;
        }
        if t.has(flag::SYN) {
            if out_way {
                offered = t.options.wscale.is_some();
            } else {
                shift = t.options.wscale.filter(|_| offered);
            }
            continue;
        }
        if out_way {
            if !e.dropped
                && (!t.payload.is_empty() || t.has(flag::FIN))
                && let Some((ack, window)) = peer
                && t.seq == ack
                && window > 0
            {
                offers.push((e.time_us, ack));
            }
        } else if t.has(flag::ACK) {
            let window = u32::from(t.window) << shift.unwrap_or(0).min(14);
            peer = Some((t.ack, window));
        }
    }
    let (ack, _) = peer?;
    let at: Vec<i64> = offers
        .iter()
        .filter(|(_, a)| *a == ack)
        .map(|(t, _)| *t)
        .collect();
    let (first, last) = (*at.first()?, *at.last()?);
    (at.len() >= 3 && last - first > SPAN_US).then(|| finding(
        "peer-refused-data-in-window",
        "RFC 9293 3.10.7.4 (a segment at RCV.NXT inside RCV.WND is acceptable; its text is taken and acknowledged)",
        Level::Must,
        Who::Peer,
        format!("conn {i}"),
        format!(
            "the peer's ACK stayed at {ack} with an open window while the link carried the subject's data there {} times from {first} us to {last} us",
            at.len()
        ),
    ))
}

/// A Packet Too Big delivered: to whom, when, the MTU it gives (at least
/// the family's floor), and the quoted packet's ports and destination.
struct Told {
    who: Direction,
    at: i64,
    mtu: usize,
    ports: (u16, u16),
    dst: std::net::IpAddr,
}

/// A side that keeps sending packets larger than a Packet Too Big it was
/// told of, more than a second after it was told. Only a Packet Too Big
/// whose quoted packet really was larger than the MTU it gives counts (one
/// a router could send; RFC 5927 4.1 lets a stack ignore others). On the
/// quoted connection RFC 1191 3 and RFC 8201 4 say MUST; on another to the
/// same destination, RFC 1191 6.2 says the estimate SHOULD be the route's.
#[allow(clippy::too_many_lines, reason = "one pass over the frames")]
fn ptb_rule(scenario: &Scenario, out: &Outcome, j: &mut Judged) {
    type FlightWindow = (Option<u32>, Option<u32>);
    let mut told: Vec<Told> = Vec::new();
    // The MUST once for each side of each connection: what smoltcp ignores
    // on one, another's hang has its own for (1400000054831). The SHOULD, of
    // another connection's quote, once for each side.
    let mut ignored: std::collections::BTreeSet<(bool, u16, u16)> =
        std::collections::BTreeSet::new();
    let mut elsewhere = [false; 2];
    // Per (sender_is_in, sport, dport): (SND.UNA, SND.NXT) as seen by that
    // sender, used for the RFC 5927 4.1 in-window sequence check on quoted ICMP errors.
    let mut flight: std::collections::BTreeMap<(bool, u16, u16), FlightWindow> =
        std::collections::BTreeMap::new();
    // Per sender, as `flight`: the ACK it sent last, and the connections a
    // reset at exactly that number ended (RFC 9293 3.10.7.4 second check).
    let mut acked: std::collections::BTreeMap<(bool, u16, u16), u32> =
        std::collections::BTreeMap::new();
    let mut reset: std::collections::BTreeSet<(bool, u16, u16)> = std::collections::BTreeSet::new();
    for e in &out.events {
        let Some(f) = wire::parse(&e.frame) else {
            continue;
        };
        let Packet::Ip(ip) = &f.packet else { continue };
        if !e.sent {
            if let Transport::Tcp(t) = &ip.transport {
                let to = (
                    super::world::other(e.direction) == Direction::In,
                    t.dport,
                    t.sport,
                );
                if t.has(flag::RST) && acked.get(&to) == Some(&t.seq) {
                    reset.insert(to);
                }
                // A reset's ACK field moves no SND.UNA (RFC 9293 3.10.7.4:
                // a RST is checked by its SEQ alone; 300002599743, a forged
                // one below the window). Nor does an ACK that is not read, a
                // keep-alive's (300023058951). The edge is of no matter here:
                // where a right stack may read the ACK, the quote may be old.
                let unread = acked
                    .get(&to)
                    .is_some_and(|&nxt| ack_read(t, nxt, nxt) == AckRead::No);
                if t.has(flag::ACK) && !t.has(flag::RST) && !unread {
                    let entry = flight.entry(to).or_insert((None, None));
                    let unsent = entry
                        .1
                        .is_some_and(|nxt| rel(t.ack, nxt).is_some_and(|d| d > 0));
                    if !unsent
                        && entry
                            .0
                            .is_none_or(|una| rel(t.ack, una).is_some_and(|d| d > 0))
                    {
                        entry.0 = Some(t.ack);
                    }
                }
                continue;
            }
            if let Transport::Icmp {
                kind, code, body, ..
            } = &ip.transport
            {
                let v6 = ip.src.is_ipv6();
                let ptb = (v6 && *kind == 2) || (!v6 && *kind == 3 && *code == 4);
                if ptb && body.len() >= 4 {
                    let mtu = if v6 {
                        u32::from_be_bytes([body[0], body[1], body[2], body[3]]) as usize
                    } else {
                        usize::from(u16::from_be_bytes([body[2], body[3]]))
                    };
                    let quoted = &body[4..];
                    let Some(v) = super::frames::view(quoted) else {
                        continue;
                    };
                    let quoted_len = if v6 {
                        40 + usize::from(u16::from_be_bytes([quoted[4], quoted[5]]))
                    } else {
                        usize::from(u16::from_be_bytes([quoted[2], quoted[3]]))
                    };
                    let Some(p) = quoted.get(v.header..v.header + 8) else {
                        continue;
                    };
                    if quoted_len <= mtu || v.protocol != 6 {
                        continue;
                    }
                    let ports = (
                        u16::from_be_bytes([p[0], p[1]]),
                        u16::from_be_bytes([p[2], p[3]]),
                    );
                    let quoted_seq = u32::from_be_bytes([p[4], p[5], p[6], p[7]]);
                    // The receiver of the delivered frame: `In` reaches the
                    // stack under test, which sends `Out`.
                    let who = if e.direction == Direction::In {
                        Direction::Out
                    } else {
                        Direction::In
                    };
                    // RFC 5927 4.1: a TCP discards an ICMP error quoting a
                    // connection that is already closed (no TCB exists to
                    // verify the quoted sequence number).
                    let closed = reset.contains(&(who == Direction::In, ports.0, ports.1))
                        || who == Direction::Out
                            && scenario
                                .conns
                                .iter()
                                .zip(&out.subject)
                                .find(|(c, _)| (c.subject_port, c.peer_port) == ports)
                                .is_some_and(|(_, side)| {
                                    side.states
                                        .iter()
                                        .rfind(|(t, _)| *t <= e.time_us)
                                        .is_some_and(|(_, st)| {
                                            matches!(st, TcpState::Closed | TcpState::Listen)
                                        })
                                });
                    if closed {
                        continue;
                    }
                    // RFC 5927 4.1: a TCP may discard an ICMP error whose quoted
                    // sequence number is outside [SND.UNA, SND.NXT).
                    if let Some(&(Some(una), Some(nxt))) =
                        flight.get(&(who == Direction::In, ports.0, ports.1))
                    {
                        let in_flight = rel(quoted_seq, una).is_some()
                            && rel(nxt, quoted_seq).is_some_and(|d| d > 0);
                        if !in_flight {
                            continue;
                        }
                    }
                    // RFC 8201 4: a Packet Too Big below the IPv6 minimum
                    // link MTU, "it must discard it": it tells nothing.
                    if v6 && mtu < 1280 {
                        continue;
                    }
                    told.push(Told {
                        who,
                        at: e.time_us,
                        // RFC 1191 3: "A host MUST never reduce its estimate of
                        // the Path MTU below 68 octets". One that will not go
                        // that low clears DF (Linux under its min_pmtu).
                        mtu: if v6 { mtu } else { mtu.max(68) },
                        ports,
                        dst: v.dst,
                    });
                }
            }
            continue;
        }
        let Transport::Tcp(t) = &ip.transport else {
            continue;
        };
        let key = (e.direction == Direction::In, t.sport, t.dport);
        if t.has(flag::SYN) {
            reset.remove(&key);
        }
        if t.has(flag::ACK) && !t.has(flag::RST) {
            acked.insert(key, t.ack);
        }
        let entry = flight.entry(key).or_insert((None, None));
        let len = t.len();
        if len > 0 {
            if t.has(flag::SYN) || entry.0.is_none() {
                entry.0 = Some(t.seq);
            }
            let end = t.seq.wrapping_add(len);
            if t.has(flag::SYN)
                || entry
                    .1
                    .is_none_or(|nxt| rel(end, nxt).is_some_and(|d| d > 0))
            {
                entry.1 = Some(end);
            }
        }
        let df = ip.src.is_ipv6() || ip.dont_fragment;
        let side = usize::from(e.direction == Direction::In);
        if !df || elsewhere[side] && ignored.contains(&key) {
            continue;
        }
        let sender = e.direction;
        // A guest told to keep its path MTU sends up to that one (324828).
        let locked = out.peer_locked_mtu.filter(|_| sender == Direction::In);
        let late = |k: &&Told| {
            e.time_us > k.at + 1_000_000
                && ip.total_len > k.mtu
                && locked.is_none_or(|mtu| ip.total_len as u64 > mtu)
        };
        let own = (t.sport, t.dport);
        // A Packet Too Big that quoted this connection comes first: ignoring
        // it breaks the MUST, whatever one quoting another connection says,
        // and a SHOULD flagged first must not hide it (300001417433).
        let quoted = told
            .iter()
            .filter(|k| k.who == sender && k.dst == ip.dst && late(k))
            .min_by_key(|k| k.ports != own);
        if let Some(&Told { at, mtu, ports, .. }) = quoted
            && if ports == own {
                ignored.insert(key)
            } else {
                !std::mem::replace(&mut elsewhere[side], true)
            }
        {
            let same = ports == own;
            j.findings.push(finding(
                if same {
                    "packet-too-big-ignored"
                } else {
                    "packet-too-big-not-per-route"
                },
                if same {
                    "RFC 1191 3 / RFC 8201 4 (MUST reduce the PMTU estimate)"
                } else {
                    "RFC 1191 6.2 / RFC 8201 5.2 (the estimate SHOULD be kept per destination)"
                },
                if same { Level::Must } else { Level::Should },
                if e.direction == Direction::Out {
                    Who::Subject
                } else {
                    Who::Peer
                },
                item_on(scenario, t.sport, t.dport),
                format!(
                    "a {}-octet packet on port {} at {} us, after a Packet Too Big of {mtu} at {at} us quoting port {}",
                    ip.total_len, t.sport, e.time_us, ports.0
                ),
            ));
        }
    }
}

/// A receiver that discards data it reported in a SACK block (a later
/// cumulative ACK at or inside the block): RFC 2018 8 allows it, and calls
/// it "discouraged, but may be used if the receiver runs out of buffer
/// space". Gives the senders that did.
///
/// An ACK just past a FIN that reached the receiver is none: the receiver
/// does "advance RCV.NXT over the FIN" (RFC 9293 3.10.7.4, eighth step), and
/// what the peer numbered after its FIN is no text of the stream (300204093920, ours>lwip: lwIP sent octets 410 to 474 and
/// then, in the lost segment before them, a FIN numbered 410).
fn renege_rule(s: &Scenario, out: &Outcome, j: &mut Judged) -> Vec<Direction> {
    let mut blocks: std::collections::BTreeMap<(u16, u16), Vec<(u32, u32)>> =
        std::collections::BTreeMap::new();
    let mut found = Vec::new();
    // The ends of the FINs that came, by the receiver's ports.
    let mut fins: Vec<((u16, u16), u32)> = Vec::new();
    for e in &out.events {
        let Some(f) = wire::parse(&e.frame) else {
            continue;
        };
        let Packet::Ip(ip) = f.packet else { continue };
        let Transport::Tcp(t) = ip.transport else {
            continue;
        };
        if !e.sent {
            if t.has(flag::FIN) {
                fins.push(((t.dport, t.sport), t.seq.wrapping_add(t.len())));
            }
            continue;
        }
        if !t.has(flag::ACK) || t.has(flag::RST) || found.contains(&e.direction) {
            continue;
        }
        // Round 11's renege is the middlebox's, judged by `renege_repair_rule`.
        if s.conns.iter().any(|c| {
            c.extra.renege.is_some_and(|r| {
                let receiver = if r.toward == Direction::In {
                    (c.subject_port, c.peer_port)
                } else {
                    (c.peer_port, c.subject_port)
                };
                receiver == (t.sport, t.dport)
            })
        }) {
            continue;
        }
        if fins.contains(&((t.sport, t.dport), t.ack)) {
            continue;
        }
        let held = blocks.entry((t.sport, t.dport)).or_default();
        if let Some((a, b)) = held.iter().find(|(a, b)| {
            t.ack.wrapping_sub(*a) as i32 >= 0 && (t.ack.wrapping_sub(*b) as i32) < 0
        }) {
            found.push(e.direction);
            j.findings.push(finding(
                "sack-renege",
                "RFC 2018 8 (discouraged unless out of buffer space)",
                Level::Should,
                if e.direction == Direction::Out {
                    Who::Subject
                } else {
                    Who::Peer
                },
                item_on(s, t.sport, t.dport),
                format!(
                    "at {} us: ACK {} on port {} after SACKing {a}..{b}: the SACKed data was discarded",
                    e.time_us, t.ack, t.sport
                ),
            ));
            continue;
        }
        held.retain(|(_, b)| (b.wrapping_sub(t.ack) as i32) > 0);
        held.extend(t.options.sack.iter().copied());
    }
    found
}

/// A TCP segment of a run: (time, direction, sent, dropped, segment).
pub(super) type Segment = (i64, Direction, bool, bool, Tcp);

/// The TCP segments of a run.
pub(super) fn segments(out: &Outcome) -> Vec<Segment> {
    segments_in(out, |_| true)
}

/// Those of the frames `keep` takes.
fn segments_in(out: &Outcome, keep: impl Fn(&[u8]) -> bool) -> Vec<Segment> {
    out.events
        .iter()
        .filter(|e| keep(&e.frame))
        .filter_map(|e| {
            let f = wire::parse(&e.frame)?;
            let Packet::Ip(ip) = f.packet else {
                return None;
            };
            let Transport::Tcp(t) = ip.transport else {
                return None;
            };
            Some((e.time_us, e.direction, e.sent, e.dropped, t))
        })
        .collect()
}

/// When the script of connection `c` wrote octet `n` of its stream (µs,
/// `n` from 0), if it did.
fn written_at(c: &super::plan::Conn, side: &SubjectSide, n: u32) -> Option<i64> {
    let mut writes: Vec<(i64, u64)> = c
        .actions
        .iter()
        .filter_map(|x| match x.act {
            Act::Send(k) => Some((side.ran_at(x.when)?, k)),
            _ => None,
        })
        .collect();
    writes.sort_by_key(|(at, _)| *at);
    let mut sum = 0;
    writes.into_iter().find_map(|(at, k)| {
        sum += k;
        (sum > u64::from(n)).then_some(at)
    })
}

/// The retransmission timer of the octet at SND.UNA, as the wire shows it.
#[derive(Default)]
struct UnaTimer {
    /// When it last started: at an ACK of new data (RFC 6298 5.3), or when
    /// the octet went.
    started: Option<i64>,
    /// How long it ran before each of the octet's last two resends.
    ran: [Option<i64>; 2],
}

impl UnaTimer {
    /// It starts anew at `at`.
    const fn start(&mut self, at: i64) {
        self.started = Some(at);
        self.ran = [None; 2];
    }

    /// The octet goes again at `at`.
    fn resend(&mut self, at: i64) {
        self.ran = [self.ran[1], self.started.map(|s| at - s)];
        self.started = Some(at);
    }

    /// When it runs out at the latest, once the octet went again: after twice
    /// the time it ran before (RFC 6298 5.5), or the same time when that is
    /// its maximum (2.5: "at least 60 seconds"; Linux `TCP_RTO_MAX`, 120 s).
    /// Timers count in ms, and each may be rounded up.
    fn due(&self) -> Option<i64> {
        const ROUNDING_US: i64 = 10_000;
        let ran = self.ran[1]?;
        let at_maximum = ran + ROUNDING_US >= 60_000_000
            && self.ran[0].is_some_and(|before| ran + ROUNDING_US < 2 * before);
        let runs = if at_maximum {
            ran
        } else {
            (2 * ran).min(120_000_000)
        };
        Some(self.started? + runs + ROUNDING_US)
    }
}

/// What `sender` does after the peer refused its window probe (one octet at
/// SND.UNA, answered by an ACK of SND.UNA): the octet is not in the window.
/// An empty probe at SND.UNA - 1 (Linux `tcp_xmit_probe_skb`), answered by
/// an ACK of SND.UNA with window 0, is judged the same way.
///
/// Only an ACK the peer sent after the probe came to it refuses the octet.
/// One already under way says nothing of it (300005974522, smol>ours: the
/// peer took the octet, and its older ACK, with the window open, came first).
///
/// The peer's window is the one RFC 9293 3.10.7.4 keeps: a segment updates
/// it only if SND.WL1 < SEG.SEQ, or SND.WL1 = SEG.SEQ and SND.WL2 =< SEG.ACK,
/// so an older segment arriving late does not close the window again. An
/// ACK of data the sender never sent (past SND.MAX and past every ACK
/// before it) changes nothing (RFC 9293 3.10.7.4: such an ACK is dropped).
/// Nor does a segment wholly before RCV.NXT (3.10.7.4 first check), or one
/// with a `TSval` before `TS.Recent` (RFC 7323 5.3 R1), or one that starts
/// past the furthest right edge the sender offered: the sender drops it. An
/// empty segment at that edge is dropped by RFC 9293 and taken by Linux and
/// Fictionet (rfc/tcp/DEVIATIONS.md). The wire does not show which the sender
/// does, so a finding holds in both readings.
/// RCV.NXT and `TS.Recent` are the ACK and the `TSecr` it last sent, each
/// moved on by the segments that came since (for `TS.Recent` RFC 7323 4.3).
///
/// An ACK sent from the octet after it is past the closed window, and the
/// peer may take nothing from it (Linux `tcp_sequence`). When the window
/// opens again, text goes within the sender's override timeout at the latest,
/// counted from the time the program wrote it when that is later (`written`,
/// from the octet's sequence number): an empty segment at SND.UNA - 1 is a
/// keep-alive as well, and with nothing to send no text is late.
///
/// An octet that went before the window closed waits for its retransmission
/// timer, window or not (RFC 6298 5: "a segment is never retransmitted too
/// early, i.e., less than one RTO after the previous transmission of that
/// segment"), and no longer than that ([`UnaTimer::due`]). The text after it
/// may go meanwhile.
fn refused_probe(
    segs: &[Segment],
    ports: (u16, u16),
    sender: Direction,
    item: &str,
    written: &dyn Fn(u32) -> Option<i64>,
) -> Vec<Finding> {
    let [mut taken, dropped] =
        [true, false].map(|at_edge| refused_probe_if(at_edge, segs, ports, sender, item, written));
    taken.retain(|f| dropped.iter().any(|other| other.rule == f.rule));
    taken
}

/// [`refused_probe`] in one reading: whether the sender takes an empty
/// segment at the right edge.
#[allow(clippy::too_many_lines, reason = "three findings of one walk")]
fn refused_probe_if(
    takes_edge: bool,
    segs: &[Segment],
    (sport, dport): (u16, u16),
    sender: Direction,
    item: &str,
    written: &dyn Fn(u32) -> Option<i64>,
) -> Vec<Finding> {
    let mut found = Vec::new();
    // The peer's highest ACK and its window by the SND.WL1/SND.WL2 rule.
    let mut last: Option<(u32, u16)> = None;
    // SND.WL1 and SND.WL2: the segment the window was last taken from.
    let mut wl: Option<(u32, u32)> = None;
    // SND.MAX: the end of what the sender sent.
    let mut snd_max: Option<u32> = None;
    // SND.UNA at the probe (the ACK that refuses it), whether it was
    // refused, and since when the window is open again.
    let mut probe: Option<(u32, bool, Option<i64>)> = None;
    // SND.MAX when the window closed, the timer of the octet at SND.UNA, and
    // when it lets the probed octet go again, if that went before.
    let mut closed: Option<u32> = None;
    let mut timer = UnaTimer::default();
    let mut due: Option<i64> = None;
    // The sender's Last.ACK.sent, its RCV.NXT with the text that came ahead
    // of it, and TS.Recent.
    let mut last_ack: Option<u32> = None;
    let mut rcv_nxt: Option<u32> = None;
    let mut ahead: Vec<(u32, u32)> = Vec::new();
    let mut ts_recent: Option<u32> = None;
    // The furthest right edge the sender offered (RFC 7323 2.4), and the
    // window scales in its SYN and in the peer's.
    let mut edge: Option<u32> = None;
    let (mut own_scale, mut peer_scale) = (None, None);
    // MAX.SND.WND: the largest window the peer gave.
    let mut max_wnd = 0;
    let (mut unused, mut past) = (false, false);
    // SND.UNA of the last probe that came to the peer, and the peer's
    // segments under way, each with whether it refuses that probe.
    let mut came: Option<u32> = None;
    let mut under_way: Vec<(&Tcp, bool)> = Vec::new();
    let same = |a: &Tcp, b: &Tcp| {
        (a.seq, a.ack, a.flags, a.window, a.payload.len())
            == (b.seq, b.ack, b.flags, b.window, b.payload.len())
    };
    for (at, d, sent, dropped, t) in segs {
        if *d != sender && *sent && !*dropped && (t.dport, t.sport) == (sport, dport) {
            under_way.push((t, came == Some(t.ack)));
        } else if *d == sender && !*sent && (t.sport, t.dport) == (sport, dport) {
            let una = t.seq.wrapping_add(u32::from(t.is_empty()));
            if t.payload.len() <= 1 && probe.is_some_and(|(seq, ..)| seq == una) {
                came = Some(una);
            }
        } else if *d != sender && !*sent && (t.dport, t.sport) == (sport, dport) {
            let refuses = under_way
                .iter()
                .position(|(u, _)| same(u, t))
                .is_some_and(|k| under_way.remove(k).1);
            if t.has(flag::SYN) {
                peer_scale = t.options.wscale;
                max_wnd = u32::from(t.window);
            }
            if !t.has(flag::ACK) || t.has(flag::SYN) || t.has(flag::RST) {
                continue;
            }
            // RFC 5961 5.2: a segment whose ACK is below SND.UNA -
            // MAX.SND.WND is discarded, and its window with it.
            if last
                .is_some_and(|(una, _)| (una.wrapping_sub(max_wnd).wrapping_sub(t.ack) as i32) > 0)
            {
                continue;
            }
            // The last octet, or where an empty segment stands.
            let last_octet = t.seq.wrapping_add(t.len().saturating_sub(1));
            let below = rcv_nxt.is_some_and(|n| (last_octet.wrapping_sub(n) as i32) < 0);
            let older = ts_recent
                .zip(t.options.timestamps)
                .is_some_and(|(recent, (val, _))| (val.wrapping_sub(recent) as i32) < 0);
            let outside = rcv_nxt != Some(t.seq)
                && edge.is_some_and(|e| match t.seq.wrapping_sub(e) as i32 {
                    0 => !(takes_edge && t.is_empty()),
                    past => past > 0,
                });
            if below || older || outside {
                continue;
            }
            if last_ack.is_some_and(|n| (t.seq.wrapping_sub(n) as i32) <= 0) {
                ts_recent = ts_recent.map(|r| t.options.timestamps.map_or(r, |(val, _)| val));
            }
            ahead.push((t.seq, t.seq.wrapping_add(t.len())));
            while let Some(n) = rcv_nxt
                && let Some((_, end)) = ahead.iter().find(|(start, end)| {
                    (start.wrapping_sub(n) as i32) <= 0 && (end.wrapping_sub(n) as i32) > 0
                })
            {
                rcv_nxt = Some(*end);
            }
            let beyond = |m: u32| (t.ack.wrapping_sub(m) as i32) > 0;
            if snd_max.is_some_and(beyond) && last.is_none_or(|(a, _)| beyond(a)) {
                continue;
            }
            let newer = wl.is_none_or(|(wl1, wl2)| {
                let ahead = t.seq.wrapping_sub(wl1) as i32;
                ahead > 0 || (ahead == 0 && t.ack.wrapping_sub(wl2) as i32 >= 0)
            });
            let window = match last {
                Some((_, w)) if !newer => w,
                _ => {
                    wl = Some((t.seq, t.ack));
                    t.window
                }
            };
            let ack = match last {
                Some((a, _)) if (t.ack.wrapping_sub(a) as i32) < 0 => a,
                _ => t.ack,
            };
            if window == 0 && last.is_none_or(|(_, w)| w > 0) {
                closed = snd_max;
            }
            if last.is_none_or(|(a, _)| a != ack) {
                timer.start(*at);
            }
            let shift = peer_scale.filter(|_| own_scale.is_some()).unwrap_or(0);
            max_wnd = max_wnd.max(u32::from(window) << shift.min(14));
            last = Some((ack, window));
            if let Some((seq, refused, open)) = &mut probe {
                if ack == *seq {
                    *refused |= refuses;
                    if *refused {
                        *open = (window > 0).then(|| open.unwrap_or(*at));
                    }
                } else {
                    probe = None;
                }
            }
        } else if *d == sender && *sent && (t.sport, t.dport) == (sport, dport) {
            let end = t.seq.wrapping_add(t.len());
            if let Some((una, _)) = last
                && una.wrapping_sub(t.seq) < t.payload.len() as u32
            {
                if snd_max.is_some_and(|m| (m.wrapping_sub(una) as i32) > 0) {
                    timer.resend(*at);
                } else {
                    timer.start(*at);
                }
            }
            if snd_max.is_none_or(|m| (end.wrapping_sub(m) as i32) > 0) {
                snd_max = Some(end);
            }
            if t.has(flag::SYN) {
                own_scale = t.options.wscale;
            }
            if t.has(flag::SYN) || t.has(flag::RST) {
                continue;
            }
            let shift = own_scale.filter(|_| peer_scale.is_some()).unwrap_or(0);
            let offered = t.ack.wrapping_add(u32::from(t.window) << shift.min(14));
            if edge.is_none_or(|e| (offered.wrapping_sub(e) as i32) > 0) {
                edge = Some(offered);
            }
            last_ack = Some(t.ack);
            rcv_nxt = last_ack;
            ahead.retain(|(start, _)| (start.wrapping_sub(t.ack) as i32) > 0);
            ts_recent = t.options.timestamps.map(|(_, echo)| echo);
            let una = t.seq.wrapping_add(u32::from(t.is_empty()));
            if t.payload.len() <= 1 && last == Some((una, 0)) {
                probe = Some((una, false, None));
                let went_before = closed.is_some_and(|m| (m.wrapping_sub(una) as i32) > 0);
                due = timer.due().filter(|_| went_before);
                came = None;
                for (_, refuses) in &mut under_way {
                    *refuses = false;
                }
                continue;
            }
            let Some((seq, true, open)) = probe else {
                // Text says what the sender does with the window.
                if !t.payload.is_empty() {
                    probe = None;
                }
                continue;
            };
            if !t.payload.is_empty() {
                let waits = due.is_some_and(|due| *at <= due);
                if open.is_some() && t.seq == seq.wrapping_add(1) && !waits {
                    found.push(finding(
                        "hole-after-refused-probe",
                        "RFC 9293 3.8.6.1 (the peer kept no octet of the probe: its ACK is still of that octet)",
                        Level::Should,
                        who(sender),
                        item.to_owned(),
                        format!("at {at} us: text from {}, without the refused octet {seq}", t.seq),
                    ));
                } else if let Some(open) = open.map(|o| written(t.seq).map_or(o, |w| o.max(w)))
                    && *at - open > OVERRIDE_US
                    && !waits
                    && !unused
                {
                    unused = true;
                    found.push(finding(
                        "window-unused-after-probe",
                        "RFC 9293 3.8.6.1, 3.8.6.2.1 (the override timeout is 0.1 to 1.0 s)",
                        Level::Should,
                        who(sender),
                        item.to_owned(),
                        format!(
                            "the window opened again at {open} us after the probe of {seq} was refused; the next text went at {at} us"
                        ),
                    ));
                }
                probe = None;
            } else if t.is_empty()
                && t.seq == seq.wrapping_add(1)
                && last == Some((seq, 0))
                && !past
            {
                past = true;
                found.push(finding(
                    "ack-past-closed-window",
                    "RFC 9293 3.4, 3.8.6.1 (a segment past the window is not acceptable)",
                    Level::Should,
                    who(sender),
                    item.to_owned(),
                    format!(
                        "at {at} us: an ACK from {}, past the closed window at {seq}: the probe there was refused",
                        t.seq
                    ),
                ));
            }
        }
    }
    found
}

const fn who(d: Direction) -> Who {
    match d {
        Direction::Out => Who::Subject,
        Direction::In => Who::Peer,
    }
}

const fn rel(x: u32, base: u32) -> Option<u32> {
    let r = x.wrapping_sub(base);
    if r < 0x8000_0000 { Some(r) } else { None }
}

/// The ports of what the side sending going `d` on connection `c` sends.
pub(super) const fn ports(c: &super::plan::Conn, d: Direction) -> (u16, u16) {
    match d {
        Direction::Out => (c.subject_port, c.peer_port),
        Direction::In => (c.peer_port, c.subject_port),
    }
}

/// Round 11's rules, on what the middlebox and the network did
/// (`Outcome::edge`). Gives the receivers of a renege (they owe no ACK for
/// the data they never had).
#[allow(clippy::too_many_lines, reason = "one block per round 11 behavior")]
fn round11_rules(s: &Scenario, out: &Outcome, j: &mut Judged) -> Vec<Direction> {
    let segs = segments(out);
    let mut reneged = Vec::new();
    for (i, c) in s.conns.iter().enumerate() {
        let Some(log) = out.edge.get(i) else { continue };
        let item = format!("conn {i}");
        let spoiled = !spoilers(s, out, i).is_empty();
        let class = classify(s, out, i);
        let bad_end = matches!(class, Class::Stuck | Class::Broken);
        // A SACK renege: the sender MUST resend the left edge (RFC 2018 8).
        if let Some(rg) = c.extra.renege
            && let [_, (a, b)] = log.renege_dropped[..]
            && let Some(first) = log.renege_first_at
        {
            let (sender, receiver) = (rg.toward, super::world::other(rg.toward));
            reneged.push(receiver);
            let sp = ports(c, sender);
            let shown = segs.iter().find(|(at, d, sent, _, t)| {
                *sent
                    && *d == receiver
                    && *at >= first
                    && (t.dport, t.sport) == sp
                    && t.has(flag::ACK)
                    && rel(t.ack, a).is_some()
                    && rel(b, t.ack).is_some_and(|x| x > 0)
            });
            if let Some((shown_at, ..)) = shown {
                j.notes.push("renege-shown");
                let passed = segs.iter().any(|(_, d, sent, _, t)| {
                    *sent
                        && *d == receiver
                        && (t.dport, t.sport) == sp
                        && t.has(flag::ACK)
                        && rel(t.ack, b).is_some()
                });
                let resent = segs.iter().any(|(at, d, sent, _, t)| {
                    *sent
                        && *d == sender
                        && *at > first
                        && (t.sport, t.dport) == sp
                        && !t.payload.is_empty()
                        && rel(a, t.seq).is_some()
                        && rel(t.seq.wrapping_add(t.payload.len() as u32), a).is_some_and(|x| x > 0)
                });
                if !passed && !resent && !spoiled {
                    j.findings.push(finding(
                        "sack-renege-not-repaired",
                        "RFC 2018 8 (the sender MUST retransmit the segment at the left edge of the window after a retransmit timeout, whether or not the SACK bit is on for that segment)",
                        Level::Must,
                        who(sender),
                        item.clone(),
                        format!(
                            "the receiver SACKed {a}..{b} (never delivered) from {first} us and acknowledged only {a} at {shown_at} us; {a}..{b} was never sent again"
                        ),
                    ));
                }
            }
        }
        // A SYN to a side in TIME-WAIT.
        if let Some(tw) = c.extra.time_wait_syn
            && let Some((at, seq, newer, state)) = log.time_wait_syn
            && (tw.toward == Direction::Out || state == TcpState::TimeWait)
        {
            let side = super::world::other(tw.toward);
            let sp = ports(c, side);
            let delivered_rst = |(_, d, sent, _, t): &(i64, Direction, bool, bool, Tcp)| {
                !*sent && *d == tw.toward && (t.dport, t.sport) == sp && t.has(flag::RST)
            };
            // The SYN's delivery in the log: what was delivered before it
            // came before it, at the same instant too (fan-out 2026-11-30,
            // 13273896: the subject's RST and the SYN at one instant).
            let syn_at = segs.iter().position(|(t_at, d, sent, _, t)| {
                !*sent
                    && *d == tw.toward
                    && *t_at == at
                    && (t.dport, t.sport) == sp
                    && t.has(flag::SYN)
                    && t.seq == seq
            });
            // A RST delivered to that side before the SYN ended its
            // TIME-WAIT (RFC 9293 3.10.7.4); the SYN then finds CLOSED.
            let reset = segs
                .iter()
                .enumerate()
                .any(|(n, e)| delivered_rst(e) && (e.0 < at || syn_at.is_some_and(|k| n < k)));
            // A RST delivered after the SYN ends TIME-WAIT too: what the
            // side sends after it answers other segments, not the SYN
            // (13401183, 13618637, 13675704: RSTs from CLOSED to held ACKs).
            let first = syn_at.map_or(0, |k| k + 1);
            let ended = syn_at.and_then(|k| {
                segs.iter()
                    .enumerate()
                    .skip(k + 1)
                    .find(|(_, e)| delivered_rst(e))
                    .map(|(n, _)| n)
            });
            // An answer comes within a round trip of the link (both ways,
            // with its jitter and hold) and 20 ms of processing.
            let round_trip = 2 * (s.chaos.delay_us + s.chaos.jitter_us + s.chaos.hold_us) + 20_000;
            let answer = segs
                .iter()
                .enumerate()
                .skip(first)
                .take_while(|(n, _)| ended.is_none_or(|m| *n < m))
                .map(|(_, e)| e)
                .find(|(t_at, d, sent, _, t)| {
                    *sent
                        && *d == side
                        && *t_at >= at
                        && *t_at <= at + round_trip
                        && (t.sport, t.dport) == sp
                });
            let ended_early =
                answer.is_none() && ended.is_some_and(|m| segs[m].0 <= at + round_trip);
            // RFC 7323 3.2: once TSopt has been negotiated on the connection,
            // a non-RST segment without TSopt SHOULD be silently dropped.
            let syn_no_ts = syn_at.is_some_and(|k| segs[k].4.options.timestamps.is_none());
            let ts_negotiated = {
                let side_offered = segs.iter().enumerate().any(|(n, (t_at, d, sent, _, t))| {
                    *sent
                        && *d == side
                        && (*t_at < at || syn_at.is_some_and(|k| n < k))
                        && (t.sport, t.dport) == sp
                        && t.has(flag::SYN)
                        && t.options.timestamps.is_some()
                });
                let peer_offered = segs.iter().enumerate().any(|(n, (t_at, d, sent, _, t))| {
                    !*sent
                        && *d == tw.toward
                        && (*t_at < at || syn_at.is_some_and(|k| n < k))
                        && (t.dport, t.sport) == sp
                        && t.has(flag::SYN)
                        && t.options.timestamps.is_some()
                });
                side_offered && peer_offered
            };
            // RFC 5961 7: a TCP SHOULD rate-limit challenge ACKs (Linux's
            // tcp_invalid_ratelimit is 500 ms). A prior forged segment to this
            // side within 500 ms consumes the rate-limit window, so dropping
            // the TIME-WAIT SYN challenge ACK is allowed.
            let rate_limited = out.injected.iter().any(|inj| {
                matches!(inj.net, Net::Forge(k, dir, _) if k == i && dir == tw.toward)
                    && inj.at <= at
                    && at - inj.at < 500_000
            });
            match answer {
                _ if reset || ended_early => j.notes.push("time-wait-ended-by-rst"),
                Some((t_at, _, _, _, t)) if t.has(flag::SYN) => {
                    if t.ack != seq.wrapping_add(1) {
                        j.findings.push(finding(
                            "time-wait-reopen-ack",
                            "RFC 9293 3.10.7.2 (SYN,ACK: <ACK=SEG.SEQ+1>)",
                            Level::Must,
                            who(side),
                            item.clone(),
                            format!("SYN,ACK at {t_at} us acknowledges {} for a SYN of {seq}", t.ack),
                        ));
                    } else if !tw.higher && !newer {
                        j.findings.push(finding(
                            "time-wait-reopen-old",
                            "RFC 1122 4.2.2.13 (a SYN may reopen TIME-WAIT only if its ISN is larger than the previous connection's last sequence number), RFC 6191 2 (or its timestamp is newer)",
                            Level::Must,
                            who(side),
                            item.clone(),
                            format!(
                                "at {t_at} us: SYN,ACK to a SYN at {at} us with ISN {seq}, {} below the other side's last, without a newer TSopt",
                                tw.delta
                            ),
                        ));
                    } else {
                        j.notes.push("time-wait-reopened");
                    }
                }
                Some((t_at, _, _, _, t)) if t.has(flag::RST) => j.findings.push(finding(
                    "time-wait-syn-reset",
                    "RFC 9293 3.10.7.4 (TIME-WAIT: an unacceptable segment gets an ACK; a SYN gets the RFC 5961 4.2 challenge ACK)",
                    Level::Should,
                    who(side),
                    item.clone(),
                    format!("at {t_at} us: RST answering a SYN at {at} us in TIME-WAIT"),
                )),
                Some(_) => j.notes.push("time-wait-syn-acked"),
                // RFC 6191 2: "Otherwise, silently drop the incoming SYN
                // segment, thus leaving the previous incarnation of the
                // connection in the TIME-WAIT state."
                _ if !tw.higher && !newer => j.notes.push("time-wait-syn-dropped"),
                // RFC 7323 3.2: "If a non-<RST> segment is received without a
                // TSopt, a TCP SHOULD silently drop the segment."
                _ if ts_negotiated && syn_no_ts => j.notes.push("time-wait-syn-dropped-no-ts"),
                _ if rate_limited => j.notes.push("time-wait-syn-rate-limited"),
                _ => j.findings.push(finding(
                    "time-wait-syn-unanswered",
                    "RFC 9293 3.10.7.4 (an unacceptable segment: \"an acknowledgment should be sent in reply\"), RFC 5961 4.2; RFC 6191 2 drops only a SYN with an older ISN or timestamp",
                    Level::Should,
                    who(side),
                    item.clone(),
                    format!("nothing sent within {round_trip} us of a SYN at {at} us in TIME-WAIT"),
                )),
            }
        }
        // Urgent data is in the stream.
        if let Some(p) = out.peer.get(i).and_then(Option::as_ref)
            && let Some(side) = out.subject.get(i)
        {
            for (k, sender) in [Direction::Out, Direction::In].into_iter().enumerate() {
                if log.urgent_marks[k] == 0 {
                    continue;
                }
                let (rx, tx, fin) = if sender == Direction::Out {
                    (p.rx, side.tx, p.err == "none")
                } else {
                    (side.rx, p.tx, side.fin)
                };
                if fin && rx < tx && !spoiled && !text_past_its_fin(&segs, c, sender) {
                    j.findings.push(finding(
                        "urgent-octets-lost",
                        "RFC 9293 3.8.5 (the urgent mechanism is not out-of-band data: urgent octets are in the stream), RFC 6093 3 and 6, RFC 1122 4.2.2.4",
                        Level::Must,
                        who(super::world::other(sender)),
                        item.clone(),
                        format!(
                            "{} urgent marks on what was sent: the receiving application read {rx} of {tx} octets and the FIN",
                            log.urgent_marks[k]
                        ),
                    ));
                }
            }
        }
        // A RST that refuses a SYN to the listener's port.
        if c.extra.syn_flood.is_some() {
            let mut refused = false;
            for (n, (at, d, sent, _, t)) in segs.iter().enumerate() {
                if !*sent || *d != Direction::Out || t.sport != c.subject_port || !t.has(flag::RST)
                {
                    continue;
                }
                // The SYN it answers: the frames delivered on the 4-tuple
                // since the stack under test last sent there are answered in
                // the order they came, so the RST that follows k RSTs answers
                // the k-th (DST 1431800000025, ours>linux: two SYNs of
                // Linux's with one ISN at one instant, with 3 octets and
                // with none, drew RSTs with ACKs of SEQ+4, then SEQ+1).
                let tuple = |u: &Tcp| {
                    (u.sport, u.dport) == (t.dport, t.sport)
                        || (u.sport, u.dport) == (t.sport, t.dport)
                };
                let mut resets = 0;
                let mut came = Vec::new();
                // The form RFC 9293 3.10.7.1 gives a reset that refuses SYN
                // `u`.
                let fits = |u: &Tcp| t.has(flag::ACK) && t.ack == u.seq.wrapping_add(u.len());
                for (at2, d2, sent2, _, u) in segs[..n].iter().rev().filter(|x| tuple(&x.4)) {
                    match (d2, sent2) {
                        (Direction::Out, true) if came.is_empty() && u.has(flag::RST) => {
                            resets += 1;
                        }
                        (Direction::Out, true) => break,
                        (Direction::In, false) => came.push((*at2, u)),
                        _ => {}
                    }
                }
                came.reverse();
                // An IPv6 segment that came while the address may still have
                // been tentative may have been discarded (RFC 4862 5.4:
                // "silently discarded"), and so answered by nothing: the
                // reset may answer as many segments later (DST
                // 1435800001183, ours>linux: a Fast Open SYN at 2.5 ms, not
                // answered, and the same SYN without data at 1.017 s).
                // So may a SYN that came while the listener's one place
                // held a connection: ours, with no cookie
                // key (the dst campaign never gives it one; only the
                // cookies lab does), drops a SYN its full listener has no
                // room for (rfc/tcp/DEVIATIONS.md "A full listener drops a
                // SYN"), as Linux with `tcp_syncookies=0` does at a full SYN
                // queue (6.12 `tcp_conn_request`: "if (syncookies == 2 ||
                // inet_csk_reqsk_queue_is_full(sk)) { want_cookie =
                // tcp_syn_flood_action(...); if (!want_cookie) goto drop;
                // }"). With a cookie key ours must answer, and this does
                // not apply. DST 1449800006981 (ours>linux): the listener
                // held the flood's SYN from 1.4 ms to 5.5 ms; Linux's Fast
                // Open SYN with 1 octet at 1.9 ms, on another 4-tuple, was
                // not answered, and its SYN without data at 1.060 s drew
                // <SEQ=0><ACK=SEG.SEQ+1><CTL=RST,ACK>.
                // The place is another pair's: until the listener is free again
                // its segments go to another pair, none to this one. That may
                // be a connection the program closed before its SYN,ACK could
                // go (38291, smol>linux: the neighbour's address was unknown).
                let busy = |at2: i64| {
                    let Some(side) = out.subject.get(i) else {
                        return false;
                    };
                    let free = |(_, state): &&(i64, TcpState)| {
                        matches!(state, TcpState::Listen | TcpState::Closed)
                    };
                    let known = side.states.partition_point(|(from, _)| *from <= at2);
                    let (past, next) = side.states.split_at(known);
                    let Some(taken) = past.iter().rev().take_while(|x| !free(x)).last() else {
                        return false;
                    };
                    let until = next.iter().find(free).map_or(i64::MAX, |x| x.0);
                    let mut held = segs
                        .iter()
                        .filter(|(at3, d, sent, _, v)| {
                            *sent
                                && *d == Direction::Out
                                && (taken.0..until).contains(at3)
                                && v.sport == c.subject_port
                                && !v.has(flag::RST)
                        })
                        .peekable();
                    held.peek().is_some() && held.all(|x| !tuple(&x.4))
                };
                // So may a segment that came while ours held every reset it
                // has a place for (`RESETS`: it takes no segment
                // then), all waiting for the neighbour's address. DST
                // 300005515072 (ours>linux): four flood SYNs to a closed
                // port, a Neighbor Solicitation, Linux's Fast Open SYN with
                // 7 octets, the advertisement, the four resets; the SYN
                // without data a second later drew SEG.SEQ+1.
                let full = |at2: i64| {
                    let owed = segs.iter().filter(|(at3, d, sent, _, v)| {
                        *at3 < at2
                            && !*sent
                            && *d == Direction::In
                            && v.dport == c.subject_port
                            && !v.has(flag::RST)
                            && !tuple(v)
                    });
                    let gone = segs.iter().filter(|(at3, d, sent, _, v)| {
                        *at3 < at2 && *sent && *d == Direction::Out && v.sport == c.subject_port
                    });
                    owed.count() >= gone.count() + fictionet_layer_tcp::RESETS
                };
                let early = came
                    .iter()
                    .filter(|(at2, u)| {
                        c.v6 && *at2 < TENTATIVE_US
                            || u.has(flag::SYN) && !u.has(flag::ACK) && (busy(*at2) || full(*at2))
                    })
                    .count();
                let came: Vec<&Tcp> = came.iter().map(|x| x.1).collect();
                let answered = || came.iter().skip(resets).take(early + 1).copied();
                let Some(u) = answered()
                    .find(|u| u.has(flag::SYN) && !u.has(flag::ACK) && fits(u))
                    .or_else(|| came.get(resets).copied())
                else {
                    continue;
                };
                // A reset without ACK whose number is the acknowledgment of
                // a segment that came answers that segment: "If the
                // incoming segment has an ACK field, the reset takes its
                // sequence number from the ACK field of the segment" (RFC
                // 9293 3.10.7.1, 3.10.7.2). A SYN before it may have had no
                // answer (DST 1435000009010, ours>ours: a second copy of the
                // SYN in SYN-RECEIVED, within Linux's `tcp_oow_rate_limited`
                // 500 ms; the peer's resets; then its ACK, in LISTEN, drew
                // <SEQ=SEG.ACK><CTL=RST>).
                if !t.has(flag::ACK) && came.iter().any(|v| v.has(flag::ACK) && v.ack == t.seq) {
                    continue;
                }
                if !u.has(flag::SYN) || u.has(flag::ACK) {
                    continue;
                }
                if t.dport == c.peer_port {
                    refused = true;
                }
                // An ABORT in SYN-RECEIVED sends a RST of its own (RFC 9293
                // 3.10.5: <SEQ=SND.NXT><CTL=RST>; smoltcp adds an ACK), even
                // before its SYN,ACK.
                let aborted = out
                    .subject
                    .get(i)
                    .is_some_and(|side| side.aborted_in == Some(TcpState::SynReceived));
                if aborted {
                    continue;
                }
                if !fits(u) {
                    j.findings.push(finding(
                        "syn-reset-form",
                        "RFC 9293 3.10.7.1 (a SYN finding no TCB: <SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>; the ACK is what the peer in SYN-SENT checks, 3.10.7.3)",
                        Level::Must,
                        Who::Subject,
                        item.clone(),
                        format!(
                            "at {at} us: RST seq {} ack {} flags {:#04x} to port {} answering a SYN of {}",
                            t.seq, t.ack, t.flags, t.dport, u.seq
                        ),
                    ));
                    break;
                }
            }
            if refused {
                j.notes.push("listener-refused-peer");
            }
        }
        // What the stack under test heard: it discards a datagram of
        // overlapping fragments (RFC 5722 4; IPv4: rfc/ip/DEVIATIONS.md).
        let mut heard = Cow::Borrowed(&segs);
        for (at, seq, _) in log.overlap4.iter().chain(&log.overlap6) {
            if let Some(k) = heard.iter().position(|(came, d, sent, _, t)| {
                (came, *d, *sent, t.seq) == (at, Direction::In, false, *seq)
                    && (t.sport, t.dport) == ports(c, Direction::In)
            }) {
                heard.to_mut().remove(k);
            }
        }
        for sender in [Direction::Out, Direction::In] {
            let isn = segs
                .iter()
                .find(|(_, d, sent, _, t)| {
                    *sent
                        && *d == sender
                        && (t.sport, t.dport) == ports(c, sender)
                        && t.has(flag::SYN)
                })
                .map(|(.., t)| t.seq);
            let written = |seq: u32| {
                let n = seq.wrapping_sub(isn?).wrapping_sub(1);
                (sender == Direction::Out)
                    .then(|| written_at(c, &out.subject[i], n))
                    .flatten()
            };
            j.findings.extend(refused_probe(
                &heard,
                ports(c, sender),
                sender,
                &item,
                &written,
            ));
        }
        // Sequence and timestamp wrap.
        for (k, sender) in [Direction::Out, Direction::In].into_iter().enumerate() {
            let (seq_moved, ts_moved) = log.shift[k];
            if seq_moved.is_none() && ts_moved.is_none() {
                continue;
            }
            let sp = ports(c, sender);
            let mine = |t: &Tcp| (t.sport, t.dport) == sp;
            let Some(isn) = segs
                .iter()
                .find(|(_, d, sent, _, t)| *sent && *d == sender && mine(t) && t.has(flag::SYN))
                .map(|(.., t)| t.seq)
            else {
                continue;
            };
            // A receiver whose last ACK offered a zero window owes no ACK
            // past it (RFC 9293 3.8.6).
            let open_window = segs
                .iter()
                .rev()
                .find(|(_, d, sent, _, t)| {
                    *sent && *d != sender && (t.dport, t.sport) == sp && t.has(flag::ACK)
                })
                .is_some_and(|(.., t)| t.window > 0);
            let max_ack = segs
                .iter()
                .filter(|(_, d, sent, _, t)| {
                    *sent && *d != sender && (t.dport, t.sport) == sp && t.has(flag::ACK)
                })
                .filter_map(|(.., t)| rel(t.ack, isn))
                .max()
                .unwrap_or(0);
            // The data the receiver has to take: text at its RCV.NXT, inside
            // the window it offered (RFC 9293 3.10.7.4). Text above a gap it
            // may leave out (277128, smol>smol: it came once, was not kept,
            // and the link lost every later copy). A zero-window probe the
            // receiver drops is no data it owes an ACK for (RFC 9293
            // 3.8.6.1; fan-out 2026-11-30, 13476935, 13653766).
            // RFC 7323 5.3 R1: text with a TSval older than TS.Recent is
            // dropped. The receiver's TSecr tells a TS.Recent it had
            // (816801, ours>smol: overtaken by a segment with a newer one).
            // RFC 5961 5.2: text whose ACK is below SND.UNA - MAX.SND.WND
            // of the receiver is discarded, "MUST" (1400000154540: a copy
            // held on the way came with an ACK 2418 octets old).
            let syn_of = |dir: Direction| {
                segs.iter()
                    .find(|(_, d, sent, _, t)| {
                        *sent
                            && *d == dir
                            && (t.sport, t.dport) == ports(c, dir)
                            && t.has(flag::SYN)
                    })
                    .and_then(|(.., t)| t.options.wscale)
            };
            let scales = (syn_of(sender), syn_of(super::world::other(sender)));
            // A SYN's window is never scaled (RFC 7323 2.2).
            let window = |t: &Tcp, scale: Option<u8>| match scales {
                (Some(_), Some(_)) if !t.has(flag::SYN) => {
                    u32::from(t.window) << scale.unwrap_or(0).min(14)
                }
                _ => u32::from(t.window),
            };
            // One pass, each segment judged by those before it: the window
            // of the receiver's last ACK, and the sender's SND.UNA and
            // MAX.SND.WND as the ACKs it was delivered set them (the scans
            // of every earlier segment made a seed of 9830495 take hours).
            // `cover` is RCV.NXT and `edge` the furthest right edge offered,
            // both past the ISN. Text past a FIN that came is ignored (RFC 9293
            // 3.10.7.4, seventh step: "This should not occur since a FIN has
            // been received from the remote side"): `end_at` is that FIN's
            // place.
            let mut end_at: Option<u32> = None;
            let mut data: Vec<&Tcp> = Vec::new();
            let (mut window_open, mut una, mut max_wnd) = (true, None::<u32>, 0u32);
            let (mut cover, mut acked) = (1u32, 1u32);
            // The receiver's SND.NXT.
            let mut snd_nxt = None::<u32>;
            let (mut edge, mut recent) = (None::<u32>, None::<u32>);
            for (_, d, sent, _, t) in &segs {
                let delivered = !*sent && *d == sender && mine(t);
                // RFC 5961 5.2: a segment whose ACK is out of range is discarded
                // whole, with its text, its ACK and its window.
                let discarded = una
                    .is_some_and(|una| (una.wrapping_sub(max_wnd).wrapping_sub(t.ack) as i32) > 0)
                    || snd_nxt.is_some_and(|n| (t.ack.wrapping_sub(n) as i32) > 0);
                if delivered && !t.payload.is_empty() && window_open {
                    let old = recent
                        .zip(t.options.timestamps)
                        .is_some_and(|(recent, (v, _))| (recent.wrapping_sub(v) as i32) > 0);
                    if let Some(from) = rel(t.seq, isn).filter(|a| *a <= cover)
                        && !discarded
                        && !old
                    {
                        let end = from.saturating_add(t.payload.len() as u32);
                        let end = edge.map_or(end, |e| end.min(e));
                        let end = end_at.map_or(end, |f| end.min(f));
                        // Every copy is owed an ACK until one came.
                        if end > acked {
                            data.push(t);
                        }
                        cover = cover.max(end);
                    }
                }
                if delivered && t.has(flag::FIN) && end_at.is_none() {
                    // Taken once everything before it is there.
                    end_at = rel(t.seq.wrapping_add(t.payload.len() as u32), isn)
                        .filter(|f| *f <= cover);
                }
                if *sent && *d != sender && (t.dport, t.sport) == sp && t.has(flag::ACK) {
                    window_open = t.window > 0;
                    let end = t.seq.wrapping_add(t.len());
                    if snd_nxt.is_none_or(|n| (end.wrapping_sub(n) as i32) > 0) {
                        snd_nxt = Some(end);
                    }
                    if let Some(ack) = rel(t.ack, isn) {
                        acked = acked.max(ack);
                        cover = cover.max(ack);
                        edge = edge.max(Some(ack.saturating_add(window(t, scales.1))));
                    }
                    if let Some((_, echo)) = t.options.timestamps {
                        recent = Some(echo);
                    }
                }
                if delivered && t.has(flag::ACK) && !t.has(flag::RST) && !discarded {
                    una = Some(una.map_or(t.ack, |x| {
                        if (t.ack.wrapping_sub(x) as i32) > 0 {
                            t.ack
                        } else {
                            x
                        }
                    }));
                    max_wnd = max_wnd.max(window(t, scales.0));
                }
            }
            if seq_moved.is_some() {
                let dist = 0u32.wrapping_sub(isn);
                let crossed = cover > dist;
                if crossed {
                    j.notes.push("seq-wrap-crossed");
                    if max_ack <= dist && bad_end && !spoiled && open_window {
                        j.findings.push(finding(
                            "seq-wrap-stall",
                            "RFC 9293 3.4 (sequence numbers are compared modulo 2^32)",
                            Level::Must,
                            who(super::world::other(sender)),
                            item.clone(),
                            format!(
                                "data past 2^32 (ISN {isn}, {dist} octets below it) was delivered, and no ACK ever passed 2^32 (the furthest {max_ack} past the ISN)"
                            ),
                        ));
                    }
                }
            }
            if ts_moved.is_some() {
                let first_ts = data
                    .iter()
                    .find_map(|t| t.options.timestamps.map(|(v, _)| v));
                let base = segs
                    .iter()
                    .find(|(_, d, sent, _, t)| {
                        *sent && *d == sender && mine(t) && t.options.timestamps.is_some()
                    })
                    .and_then(|(.., t)| t.options.timestamps.map(|(v, _)| v))
                    .or(first_ts);
                if let Some(base) = base {
                    let tdist = 0u32.wrapping_sub(base);
                    let past = data.iter().find(|t| {
                        t.options
                            .timestamps
                            .is_some_and(|(v, _)| rel(v, base).is_some_and(|x| x > tdist))
                    });
                    if let Some(t) = past {
                        j.notes.push("ts-wrap-crossed");
                        let q = rel(t.seq, isn).unwrap_or(0);
                        if max_ack <= q && bad_end && !spoiled && open_window {
                            j.findings.push(finding(
                                "ts-wrap-stall",
                                "RFC 7323 5.3 R1 (PAWS: timestamps are compared modulo 2^32)",
                                Level::Must,
                                who(super::world::other(sender)),
                                item.clone(),
                                format!(
                                    "the sender's TSval wrapped past 2^32 (first {base}); data from {q} past the ISN with a wrapped TSval was delivered and never acknowledged"
                                ),
                            ));
                        }
                    }
                }
            }
        }
    }
    reneged
}

/// A connection that reached the frame cap. The run stopped there, so it is
/// the run's only finding: the other rules would judge a cut run.
/// Round 13: data the stack under test was handed in a form it must (or
/// should) drop, that it took anyway: the peer's segment without `TSopt`
/// once both SYNs carried one (RFC 7323 3.2, SHOULD; a note only, since
/// Linux takes it and so do we), or an IPv6 datagram of
/// overlapping fragments (RFC 5722 4, MUST). Taken means an ACK or a
/// SACK block of the stack under test covering the data's first octet
/// before any other copy of that octet reached it.
#[allow(clippy::too_many_lines, reason = "both rules share the search")]
fn round13_rules(s: &Scenario, out: &Outcome, j: &mut Judged) {
    let segs = segments(out);
    let after = |a: u32, b: u32| (a.wrapping_sub(b) as i32) > 0;
    for (i, c) in s.conns.iter().enumerate() {
        let Some(log) = out.edge.get(i) else { continue };
        let to_subject = |t: &Tcp| (t.sport, t.dport) == (c.peer_port, c.subject_port);
        let from_subject = |t: &Tcp| (t.sport, t.dport) == (c.subject_port, c.peer_port);
        let delivered =
            |d: &Direction, sent: &bool, t: &Tcp| !*sent && *d == Direction::In && to_subject(t);
        // (when, first octet, end, rule, RFC, level)
        let mut drops: Vec<(i64, u32, u32, &'static str, &'static str, Level)> = Vec::new();
        if c.extra.ts_strip.is_some() {
            let syn_ts = |out_side: bool| {
                segs.iter().any(|(_, d, sent, _, t)| {
                    t.has(flag::SYN)
                        && t.options.timestamps.is_some()
                        && if out_side {
                            *sent && *d == Direction::Out && from_subject(t)
                        } else {
                            delivered(d, sent, t)
                        }
                })
            };
            if syn_ts(true) && syn_ts(false) {
                for (at, d, sent, _, t) in &segs {
                    if delivered(d, sent, t)
                        && !t.has(flag::SYN)
                        && !t.has(flag::RST)
                        && t.options.timestamps.is_none()
                        && !t.payload.is_empty()
                    {
                        drops.push((
                            *at,
                            t.seq,
                            t.seq.wrapping_add(t.payload.len() as u32),
                            "ts-missing-taken",
                            "RFC 7323 3.2 (a non-RST segment without TSopt once both SYNs carried one SHOULD be silently dropped)",
                            Level::Should,
                        ));
                    }
                }
            }
        }
        for (at, a, b) in &log.overlap6 {
            drops.push((
                *at,
                *a,
                *b,
                "fragment-overlap6-taken",
                "RFC 5722 4 (an IPv6 datagram with overlapping fragments MUST be silently discarded)",
                Level::Must,
            ));
        }
        for (at, a, b, rule, rfc, level) in drops {
            // Already had: an ACK before it covered the first octet.
            let had = segs.iter().any(|(u, d, sent, _, t)| {
                *sent
                    && *d == Direction::Out
                    && from_subject(t)
                    && *u <= at
                    && t.has(flag::ACK)
                    && after(t.ack, a)
            });
            if had {
                continue;
            }
            let covers =
                |t: &Tcp| !after(t.seq, a) && after(t.seq.wrapping_add(t.payload.len() as u32), a);
            let Some((u, ack)) = segs
                .iter()
                .find(|(u, d, sent, _, t)| {
                    *sent
                        && *d == Direction::Out
                        && from_subject(t)
                        && *u >= at
                        && t.has(flag::ACK)
                        && !t.has(flag::RST)
                        && (after(t.ack, a)
                            || t.options
                                .sack
                                .iter()
                                .any(|(l, r)| !after(*l, a) && after(*r, a)))
                })
                .map(|(u, .., t)| (*u, t.ack))
            else {
                continue;
            };
            // A SYN forged past the data, answered anew from LISTEN: the
            // ACK is that SYN's, not the data's (903000013865).
            if segs.iter().any(|(v, d, sent, _, t)| {
                delivered(d, sent, t)
                    && t.has(flag::SYN)
                    && (at..=u).contains(v)
                    && t.seq.wrapping_add(1) == ack
            }) {
                continue;
            }
            // Another copy of the octet that the stack under test may take.
            // Deliveries at one instant with one sequence number are told
            // apart by count: so many of them as the log carried in
            // overlapping fragments, the rest whole (18102162).
            let copy = if rule == "ts-missing-taken" {
                segs.iter().any(|(v, d, sent, _, t)| {
                    delivered(d, sent, t) && *v <= u && covers(t) && t.options.timestamps.is_some()
                })
            } else {
                let mut keys: Vec<(i64, u32)> = segs
                    .iter()
                    .filter(|(v, d, sent, _, t)| delivered(d, sent, t) && *v <= u && covers(t))
                    .map(|(v, .., t)| (*v, t.seq))
                    .collect();
                for (w, x, _) in &log.overlap6 {
                    if let Some(k) = keys.iter().position(|key| *key == (*w, *x)) {
                        keys.remove(k);
                    }
                }
                !keys.is_empty()
            };
            if !copy && rule == "ts-missing-taken" {
                // As Linux: take it, and leave
                // TS.Recent alone.
                j.notes.push(rule);
            } else if !copy {
                j.findings.push(finding(
                    rule,
                    rfc,
                    level,
                    Who::Subject,
                    format!("conn {i}"),
                    format!(
                        "octets {a}..{b} delivered at {at} us only so; acknowledged (ACK {ack} or a SACK block) at {u} us"
                    ),
                ));
            }
        }
    }
}

fn flood_rule(out: &Outcome) -> Option<Finding> {
    let f = out.flood.filter(|f| f.looped)?;
    Some(finding(
        "frame-flood",
        "the harness's rule: a connection sending world::LOOP_CAP frames without progress, or world::FRAME_CAP nearly without, is in a loop",
        Level::Must,
        Who::Either,
        format!("conn {}", f.conn),
        format!(
            "at {} us: {} frames on this connection ({} from the stack under test, {} from the peer), {} of them with a new octet sent or acknowledged; the run stopped",
            f.at,
            f.subject + f.peer,
            f.subject,
            f.peer,
            f.moved
        ),
    ))
}

/// A run the harness stopped at a cap, which leaves it unjudged.
fn stopped(out: &Outcome) -> Option<Finding> {
    let detail = if let Some(f) = out.flood {
        format!(
            "at {} us: conn {} sent {} frames, {} of them with a new octet sent or acknowledged",
            f.at,
            f.conn,
            f.subject + f.peer,
            f.moved
        )
    } else {
        let t = out.turn_stop?;
        format!(
            "at {} us: {} turns; asking to be polled at once in the last: the stack under test {}, the peer {}",
            t.at,
            super::world::TURN_CAP,
            t.due.0,
            t.due.1
        )
    };
    Some(finding(
        STOPPED,
        "the harness's rule: world::FRAME_CAP, world::RUN_CAP, world::RUN_OCTET_CAP and world::TURN_CAP bound a run",
        Level::Must,
        Who::Either,
        "run".into(),
        detail,
    ))
}

/// The rule of a run stopped at a cap: it was not judged.
pub const STOPPED: &str = "stopped-at-cap";

/// When the stack under test's application did what sends at once: a write,
/// and Nagle turned off, which pushes what it held back (Linux
/// `do_tcp_setsockopt`, `TCP_NODELAY`: `nonagle |= TCP_NAGLE_OFF |
/// TCP_NAGLE_PUSH`, then `tcp_push_pending_frames`). After a timeout the
/// stack sends from SND.UNA again as its window allows, so such a send may
/// carry a sequence number the timer sent before (DST seed 1422800000770:
/// 72 octets at Nagle's end, the timer's 264 and 528 ms around it).
fn pushed_at(s: &Scenario, out: &Outcome) -> Vec<i64> {
    let mut at = Vec::new();
    for (i, c) in s.conns.iter().enumerate() {
        let side = out.subject.get(i);
        for x in &c.actions {
            if !matches!(x.act, Act::Send(_) | Act::Set(TcpSetting::Nagle(false))) {
                continue;
            }
            at.extend(match x.when {
                When::At(t) => Some(t),
                when @ When::OnState(..) => side.and_then(|d| d.ran_at(when)),
            });
        }
    }
    at
}

/// Judges one run.
#[must_use]
#[allow(clippy::too_many_lines, reason = "every rule of a run, in order")]
pub fn judge(s: &Scenario, out: &Outcome) -> Judged {
    let mut j = Judged::default();
    if let Some(error) = &out.peer_start {
        j.findings.push(finding(
            "peer-start",
            "",
            Level::Must,
            Who::Peer,
            "run".into(),
            error.clone(),
        ));
        return j;
    }
    if out.stalled.is_some() {
        // The machine stopped both ends, or one of them: nothing that came
        // late is either's (1410300007991).
        j.notes.push("machine-stalled");
        return j;
    }
    if let Some(f) = flood_rule(out) {
        j.findings.push(f);
        if let Some(flood) = out.flood {
            j.findings
                .extend(super::peer_faults::loops(s, out, flood.conn));
        }
        return j;
    }
    if let Some(f) = stopped(out) {
        j.findings.push(f);
        return j;
    }
    tcp_checks(s, out, &mut j);
    udp_checks(s, out, &mut j);
    j.findings.extend(super::pings::checks(s, out));
    j.findings.extend(super::strays::checks(s, out));
    j.findings.extend(super::ack_numbers::checks(s, out));
    ptb_rule(s, out, &mut j);
    let mut reneged = renege_rule(s, out, &mut j);
    reneged.extend(round11_rules(s, out, &mut j));
    round13_rules(s, out, &mut j);
    j.findings.extend(super::gaps::round14_rules(s, out));
    j.findings
        .extend(super::changes::rules(s, out, &mut j.reached));
    dad_rules(s, out, &mut j);
    for v in &out.violations {
        // A receiver that dropped SACKed data owes no ACK for it.
        if v.rule == "ack-delay" && reneged.contains(&v.sender) {
            continue;
        }
        // Nor is a window one was told of in a frame still unread in its
        // device (1300000010736).
        if v.rule == "window-now"
            && match v.sender {
                Direction::Out => &out.rx_deferred,
                // The peer's too (DST 1427000020112, ours>ours: the peer
                // sent by a window of 723 with hundreds of frames, a later
                // ACK of window 1 among them, in its device).
                Direction::In => &out.peer_rx_deferred,
            }
            .binary_search(&v.time_us)
            .is_ok()
        {
            continue;
        }
        if v.must() {
            j.findings.push(Finding {
                first_window: v.first_window,
                ..finding(
                    v.rule,
                    "monitor.rs (the rule's RFC is in its text)",
                    // RFC 9293 3.8.6 SHLD-15: a SHOULD.
                    if v.rule == "window-now" {
                        Level::Should
                    } else {
                        Level::Must
                    },
                    if v.sender == Direction::Out {
                        Who::Subject
                    } else {
                        Who::Peer
                    },
                    item_of(s, out, v),
                    format!("at {} us: {}", v.time_us, v.detail),
                )
            });
        } else {
            j.notes.push(v.rule);
        }
    }
    if out.busy_poll {
        j.findings.push(finding(
            "busy-poll",
            "the no-hangs clause (crates/base/core/verification/proofs/LayerNoHangs.lean, NoHangs)",
            Level::Must,
            Who::Subject,
            "run".into(),
            format!(
                "from {:?} us: {} silent moves in a row at one millisecond (at most {} allowed), {} useless wakes in a row (at most {})",
                out.busy_poll_at,
                out.no_hangs.max_silent,
                crate::nohangs::TICKS,
                out.no_hangs.max_useless,
                crate::nohangs::WAKES,
            ),
        ));
    }
    if !out.real_time {
        let pushed = pushed_at(s, out);
        for (seq, times) in &out.flat_backoff {
            // A send the application set off is no timer's.
            let timed: Vec<i64> = times
                .iter()
                .copied()
                .filter(|t| !pushed.contains(t))
                .collect();
            if !crate::monitor::flat(&timed) {
                continue;
            }
            j.findings.push(finding(
                "backoff",
                "RFC 6298 5.5",
                Level::Must,
                Who::Subject,
                "wire".into(),
                format!("retransmissions of {seq} at {times:?} us: the gaps did not double"),
            ));
        }
    }
    j
}

#[cfg(test)]
mod tests {
    use super::super::edge::EdgeLog;
    use super::super::plan::generate;
    use super::super::world::Injected;
    use super::*;

    use super::super::plan::Fragments;

    fn fragmented(size: usize, f: Fragments) -> UdpItem {
        UdpItem {
            at: 0,
            udp: Udp::Inbound {
                v6: false,
                to: To::Own,
                size,
                open: true,
                checksum: Checksum::Right,
                fragments: Some(f),
            },
        }
    }

    const PLAIN: Fragments = Fragments {
        size: 8,
        order: 0,
        duplicate: None,
        missing: None,
        overlap: None,
        late: None,
        odd_middle: false,
    };

    /// Seed 300000498840, UDP case 4: an overlapping piece X = 0..16 and
    /// the last piece 16..18 complete the datagram after two frames; the
    /// three original pieces that follow complete a second copy.
    #[test]
    fn a_hang_is_one_though_the_guests_application_never_reports() {
        // The guest's program waits in read for a FIN that never came, so
        // it has no report to give (1451800000788 with the FIN's bit left
        // out of ours' segments: nothing was said of the connection).
        let hangs = |s: &Scenario, real_time: bool, done: bool| {
            let n = s.conns.len();
            let mut side = SubjectSide::default();
            side.socket = Some(0);
            side.states = vec![(1, TcpState::Established), (9, TcpState::FinWait1)];
            side.done_at = done.then_some(10);
            let out = Outcome {
                subject: vec![side; n],
                peer: vec![None; n],
                peer_error: vec![None; n],
                peer_ended: vec![false; n],
                real_time,
                ..Default::default()
            };
            let mut j = Judged::default();
            tcp_checks(s, &out, &mut j);
            j.findings.iter().filter(|f| f.rule == "hang").count()
        };
        let s = (1..200)
            .map(|seed| generate(seed, 0, &crate::dst::plan::DrawSettings::default()))
            .find(|s| !s.conns.is_empty() && hangs(s, false, false) > 0)
            .expect("a scenario with nothing that allows a hang");
        assert_eq!(hangs(&s, true, false), hangs(&s, false, false));
        assert_eq!(hangs(&s, true, true), 0, "done, and not reported");
    }

    #[test]
    fn overlap_then_the_pieces_are_two_copies() {
        let f = Fragments {
            order: 1,
            duplicate: Some(2),
            overlap: Some((0, true)),
            ..PLAIN
        };
        assert_eq!(copies(fragmented(10, f)), 2);
    }

    #[test]
    fn one_set_of_fragments_is_one_copy() {
        assert_eq!(copies(fragmented(100, PLAIN)), 1);
        let reversed_dup = Fragments {
            order: 1,
            duplicate: Some(0),
            ..PLAIN
        };
        assert_eq!(copies(fragmented(100, reversed_dup)), 1);
        let missing = Fragments {
            missing: Some(3),
            ..PLAIN
        };
        assert_eq!(copies(fragmented(100, missing)), 0);
    }

    /// A datagram that fits in one piece is sent whole (offset 0, More
    /// Fragments clear); its duplicate is a second copy (RFC 791 3.2
    /// steps (2)-(5)).
    #[test]
    fn a_whole_datagram_sent_twice_is_two_copies() {
        let f = Fragments {
            size: 64,
            duplicate: Some(0),
            ..PLAIN
        };
        assert_eq!(copies(fragmented(10, f)), 2);
    }

    /// A default-profile scenario whose first connection is a passive open
    /// with no spoiler of its own, and an outcome where the stack under
    /// test stays in LISTEN and the peer's connect is over.
    #[test]
    fn a_listener_row_a_hard_icmp_error_ends_is_back_in_listen() {
        // 300005771890 (ours>ours, ours>linux): the listener's row went
        // LISTEN, SYN-RECEIVED, LISTEN when a hard ICMP error ended the
        // half-open row (RFC 1122 4.2.3.9); the listener waits for the next
        // SYN, which is no hang.
        let (s, mut out) = listener_left_listening();
        let mut hard = s;
        hard.conns[0].v6 = false;
        hard.conns[0].peer.close_rst = false;
        // The peer's connect had not ended when the run did.
        out.peer_ended[0] = false;
        out.subject[0].states = vec![
            (0, TcpState::Listen),
            (10, TcpState::SynReceived),
            (30, TcpState::Listen),
        ];
        let hang = |s: &Scenario, out: &Outcome| {
            judge(s, out)
                .findings
                .iter()
                .any(|f| f.rule == "hang" && f.item == "conn 0")
        };
        assert!(hang(&hard, &out), "control: nothing ended the row");
        out.injected.push(Injected {
            at: 20,
            net: Net::Icmp(0, Direction::Out, Icmp::Unreachable(3)),
            receiver_synchronized: false,
            replay_flags: None,
            in_window: false,
        });
        assert!(!hang(&hard, &out), "{:?}", judge(&hard, &out).findings);
        // Control, the shape of 300005770058: the row is back in LISTEN, and
        // the one hard ICMP error came before its SYN-RECEIVED; still a hang.
        out.injected[0].at = 5;
        assert!(
            hang(&hard, &out),
            "an ICMP before SYN-RECEIVED ended nothing"
        );
        // Nor does one about a segment the peer sent.
        out.injected[0].at = 20;
        out.injected[0].net = Net::Icmp(0, Direction::In, Icmp::Unreachable(3));
        assert!(hang(&hard, &out), "an ICMP to the peer ended nothing here");
    }

    fn listener_left_listening() -> (Scenario, Outcome) {
        for seed in 8_000_001..8_010_000 {
            let s = generate(seed, 300, &crate::dst::plan::DrawSettings::from_env());
            if s.linux || s.conns.is_empty() || s.conns[0].open != Open::SubjectListens {
                continue;
            }
            let n = s.conns.len();
            let mut listening = SubjectSide::default();
            listening.states = vec![(0, TcpState::Listen)];
            let out = Outcome {
                subject: vec![listening; n],
                peer: vec![None; n],
                peer_error: vec![None; n],
                peer_start: None,
                unknown: Vec::new(),
                peer_ended: vec![true; n],
                ..Outcome::default()
            };
            if spoilers(&s, &out, 0).is_empty() {
                return (s, out);
            }
        }
        unreachable!("no passive open without spoilers")
    }

    fn v4(ip: std::net::IpAddr) -> [u8; 4] {
        match ip {
            std::net::IpAddr::V4(a) => a.octets(),
            std::net::IpAddr::V6(_) => unreachable!("an IPv4 address"),
        }
    }

    /// A frame the peer sent (`In`), lost or not.
    fn peer_sent(time_us: i64, frame: Vec<u8>) -> crate::monitor::Event {
        crate::monitor::Event {
            time_us,
            direction: Direction::In,
            sent: true,
            frame,
            dropped: true,
        }
    }

    /// The peer's IPv4 TCP segment of `len` data octets, `flags`, from
    /// `sport` to `dport` (DF set).
    fn peer_segment(sport: u16, dport: u16, flags: u8, len: usize) -> Vec<u8> {
        let peer = v4(crate::scenarios::peer_ip(false));
        let subject = v4(crate::scenarios::subject_ip(false));
        wire::build_tcp4(
            ([2, 0, 0, 0, 0, 2], [2, 0, 0, 0, 0, 1]),
            peer,
            subject,
            &wire::Segment {
                sport,
                dport,
                seq: 1000,
                ack: 0,
                flags,
                window: 65535,
                payload: vec![0; len],
                options: Vec::new(),
                bad_checksum: false,
            },
        )
    }

    #[test]
    #[allow(
        clippy::too_many_lines,
        reason = "one listener's run, read with each thing that ends its row"
    )]
    fn a_listener_the_peer_never_sent_a_syn_to_is_the_peers_hang() {
        // 300001416027, 300001416956 (ours>smol): smoltcp holds every
        // neighbour request behind one global silence; the Neighbor
        // Solicitation for an address the listener's DAD found duplicated
        // takes the one request a second, so smoltcp never asks for
        // 10.0.0.1 and never sends the SYN of its IPv4 connect.
        let (mut s, mut out) = listener_left_listening();
        s.conns[0].v6 = false;
        assert!(
            spoilers(&s, &out, 0).is_empty(),
            "{:?}",
            spoilers(&s, &out, 0)
        );
        let peer_never_sent = |out: &Outcome| {
            judge(&s, out)
                .findings
                .iter()
                .any(|f| f.rule == "syn-never-sent" && f.who == Who::Peer && f.item == "conn 0")
        };
        assert!(peer_never_sent(&out), "{:?}", judge(&s, &out).findings);
        // 300002645727 (ours>smol): with a user timeout, the half-open row
        // is given up, and the peer waits; no hang.
        let mut timed = s.clone();
        timed.conns[0].peer.close_rst = false;
        timed.conns[0].tcp.timeout_ms = Some(3000);
        timed.chaos.loss_ppm = 1000;
        let states = std::mem::take(&mut out.subject[0].states);
        let c = &timed.conns[0];
        out.events.push(peer_sent(
            10,
            peer_segment(c.peer_port, c.subject_port, flag::SYN, 0),
        ));
        let hang = |s: &Scenario, out: &Outcome| {
            judge(s, out)
                .findings
                .iter()
                .any(|f| matches!(f.rule, "hang" | "slow") && f.item == "conn 0")
        };
        assert!(!hang(&timed, &out));
        // Control: without the loss that lets a user timeout give up.
        let mut clean = timed.clone();
        clean.chaos.loss_ppm = 0;
        assert!(hang(&clean, &out));
        // 1400000033111 (ours>ours): a hard ICMP error
        // ends the half-open row instead.
        let mut hard = s.clone();
        hard.conns[0].peer.close_rst = false;
        assert!(hang(&hard, &out), "control: nothing ended it");
        out.injected.push(Injected {
            at: 20,
            net: Net::Icmp(0, Direction::Out, Icmp::Unreachable(3)),
            receiver_synchronized: false,
            replay_flags: None,
            in_window: false,
        });
        assert!(!hang(&hard, &out));
        out.injected.pop();
        out.events.pop();
        out.subject[0].states = states;
        // The peer asked for the listener's address: the listener had
        // something to answer, so the rule says nothing.
        let (_, mut asked) = listener_left_listening();
        let peer = v4(crate::scenarios::peer_ip(false));
        let subject = v4(crate::scenarios::subject_ip(false));
        let mut arp = vec![0xff; 6];
        arp.extend_from_slice(&[2, 0, 0, 0, 0, 2, 0x08, 0x06, 0, 1, 0x08, 0, 6, 4, 0, 1]);
        arp.extend_from_slice(&[2, 0, 0, 0, 0, 2]);
        arp.extend_from_slice(&peer);
        arp.extend_from_slice(&[0; 6]);
        arp.extend_from_slice(&subject);
        arp.resize(60, 0);
        asked.events.push(peer_sent(10, arp));
        assert!(!peer_never_sent(&asked));
        // The peer sent its SYN (lost on the way): nor then.
        let c = &s.conns[0];
        out.events.push(peer_sent(
            10,
            peer_segment(c.peer_port, c.subject_port, flag::SYN, 0),
        ));
        assert!(!peer_never_sent(&out));
    }

    #[test]
    fn a_guest_told_to_keep_its_path_mtu_sends_up_to_that() {
        // 324828 (ours>linux): the test set the route's MTU to `lock 1280`;
        // the guest sends 821 octets after a Packet Too Big of 552.
        let s = plain();
        let c = &s.conns[0];
        let found = |lock: Option<u64>, len: usize| {
            let data = |at, len| {
                peer_sent(
                    at,
                    peer_segment(c.peer_port, c.subject_port, flag::ACK, len),
                )
            };
            let first = data(10, 1_400);
            let needed = super::super::frames::icmp_error(
                super::super::world::router_ip(false),
                crate::scenarios::peer_ip(false),
                (3, 4),
                552,
                super::super::frames::ip_of(&first.frame),
            );
            let told = crate::monitor::Event {
                time_us: 100,
                direction: Direction::Out,
                sent: false,
                frame: super::super::frames::ethernet([2; 6], [1; 6], &needed),
                dropped: false,
            };
            let mut out = outcome(
                &s,
                vec![first, told, data(2_000_000, len)],
                EdgeLog::default(),
            );
            out.peer_locked_mtu = lock;
            rules(&s, &out).contains(&"packet-too-big-ignored")
        };
        assert!(!found(Some(1_280), 781));
        assert!(found(None, 781), "control: no lock");
        assert!(found(Some(1_280), 1_241), "control: over the lock");
    }

    #[test]
    fn a_fragmentation_needed_below_576_is_not_to_be_ignored_either() {
        // 1362, 1100000021192 (ours>smol): on a path of 296 octets smoltcp
        // sends 576 with DF for ever, and the hang went to our stack.
        let named = |len: usize, df: bool| {
            let sent = |at: i64, len: usize| {
                let mut event = peer_sent(at, peer_segment(40001, 30001, flag::ACK, len));
                if !df {
                    event.frame[14 + 6] &= !0x40;
                }
                event
            };
            let quoted = peer_segment(40001, 30001, flag::ACK, 536)[14..].to_vec();
            let needed = super::super::frames::icmp_error(
                super::super::world::router_ip(false),
                crate::scenarios::peer_ip(false),
                (3, 4),
                296,
                &quoted,
            );
            let told = crate::monitor::Event {
                time_us: 100,
                direction: Direction::Out,
                sent: false,
                frame: super::super::frames::ethernet(
                    [2, 0, 0, 0, 0, 9],
                    [2, 0, 0, 0, 0, 2],
                    &needed,
                ),
                dropped: false,
            };
            let out = Outcome {
                events: vec![told, sent(2_000_000, len)],
                ..Outcome::default()
            };
            let mut s = plain();
            s.conns.clear();
            rules(&s, &out).contains(&"packet-too-big-ignored")
        };
        assert!(named(536, true));
        assert!(!named(536, false), "DF cleared (RFC 1191 3)");
        assert!(!named(256, true));
    }

    #[test]
    fn a_resets_ack_field_moves_no_window_for_a_packet_too_big() {
        // 300002599743 (ours>smol): a forged reset below the window carried
        // ACK 45095889, past what smoltcp kept sending; its Fragmentation
        // Needed was taken as quoting acknowledged data.
        let peer = v4(crate::scenarios::peer_ip(false));
        let subject = v4(crate::scenarios::subject_ip(false));
        let named = |flags: u8| {
            let to_peer = wire::build_tcp4(
                ([2, 0, 0, 0, 0, 1], [2, 0, 0, 0, 0, 2]),
                subject,
                peer,
                &wire::Segment {
                    sport: 30001,
                    dport: 40001,
                    seq: 5,
                    ack: 1536,
                    flags,
                    window: 1024,
                    payload: Vec::new(),
                    options: Vec::new(),
                    bad_checksum: false,
                },
            );
            let quoted = peer_segment(40001, 30001, flag::ACK, 536)[14..].to_vec();
            let needed = super::super::frames::icmp_error(
                super::super::world::router_ip(false),
                crate::scenarios::peer_ip(false),
                (3, 4),
                296,
                &quoted,
            );
            let delivered = |time_us, frame| crate::monitor::Event {
                time_us,
                direction: Direction::Out,
                sent: false,
                frame,
                dropped: false,
            };
            let first = peer_sent(10, peer_segment(40001, 30001, flag::ACK, 536));
            let out = Outcome {
                events: vec![
                    first,
                    delivered(50, to_peer),
                    delivered(
                        100,
                        super::super::frames::ethernet(
                            [2, 0, 0, 0, 0, 9],
                            [2, 0, 0, 0, 0, 2],
                            &needed,
                        ),
                    ),
                    peer_sent(2_000_000, peer_segment(40001, 30001, flag::ACK, 536)),
                ],
                ..Outcome::default()
            };
            let mut s = plain();
            s.conns.clear();
            rules(&s, &out).contains(&"packet-too-big-ignored")
        };
        assert!(named(flag::RST | flag::ACK));
        // Control: an ACK of it makes the report one about old data.
        assert!(!named(flag::ACK));
    }

    #[test]
    fn a_packet_too_big_ignored_on_its_own_connection_is_flagged_after_another_one() {
        // 300001417433 (ours>smol): smoltcp keeps sending 1500-octet
        // packets after a Packet Too Big of 1400 quoting its connection A.
        // Its first late packet is on connection B (the estimate SHOULD be
        // the route's); the later ones on A break the MUST and must be
        // flagged too, or the hang they cause goes to the stack under test.
        let told = |at: i64, peer: u16, ours: u16| {
            let quoted = peer_segment(peer, ours, flag::ACK, 1460)[14..].to_vec();
            let ptb = super::super::frames::icmp_error(
                super::super::world::router_ip(false),
                crate::scenarios::peer_ip(false),
                (3, 4),
                1400,
                &quoted,
            );
            crate::monitor::Event {
                time_us: at,
                direction: Direction::Out,
                sent: false,
                frame: super::super::frames::ethernet([2, 0, 0, 0, 0, 9], [2, 0, 0, 0, 0, 2], &ptb),
                dropped: false,
            }
        };
        let late = |at, peer, ours| peer_sent(at, peer_segment(peer, ours, flag::ACK, 1460));
        let out = Outcome {
            events: vec![
                told(100, 40001, 30001),
                late(1_200_000, 40003, 30003),
                late(2_000_000, 40001, 30001),
                late(2_100_000, 40001, 30001),
                // And one quoting B, which then ignores it as A did: each
                // connection's hang needs its own (1400000054831).
                told(2_200_000, 40003, 30003),
                late(3_300_000, 40003, 30003),
            ],
            ..Outcome::default()
        };
        let mut j = Judged::default();
        let s = plain();
        ptb_rule(&s, &out, &mut j);
        let rules: Vec<(&str, Level, Who)> = j
            .findings
            .iter()
            .map(|f| (f.rule, f.level, f.who))
            .collect();
        assert_eq!(
            rules,
            [
                ("packet-too-big-not-per-route", Level::Should, Who::Peer),
                ("packet-too-big-ignored", Level::Must, Who::Peer),
                ("packet-too-big-ignored", Level::Must, Who::Peer),
            ]
        );
    }

    fn icmp(d: Direction, icmp: Icmp, receiver_synchronized: bool) -> Injected {
        Injected {
            at: 100,
            net: Net::Icmp(0, d, icmp),
            receiver_synchronized,
            replay_flags: None,
            in_window: false,
        }
    }

    fn conn0_hang(s: &Scenario, out: &Outcome) -> bool {
        judge(s, out)
            .findings
            .iter()
            .any(|f| f.item == "conn 0" && matches!(f.rule, "hang" | "no-connection"))
    }

    #[test]
    fn a_connect_ended_by_an_icmp_error_in_syn_sent_is_spoiled() {
        // 8102302 (gVisor), 1405540 (Linux): the peer's SYN is lost and an
        // injected ICMP net unreachable reaches the peer in SYN-SENT; it
        // ends the connect, as Linux does for any ICMP error there
        // (tcp_v4_err, tcp_v6_err: tcp_done in SYN-SENT), and the stack
        // under test stays in LISTEN.
        let (s, mut out) = listener_left_listening();
        assert!(
            conn0_hang(&s, &out),
            "control: a listener left alone is a hang"
        );
        out.injected
            .push(icmp(Direction::In, Icmp::Unreachable(0), false));
        assert!(
            spoilers(&s, &out, 0)
                .iter()
                .any(|(rule, _)| *rule == "icmp-in-syn-sent"),
            "{:?}",
            spoilers(&s, &out, 0)
        );
        assert!(!conn0_hang(&s, &out), "{:?}", judge(&s, &out).findings);
    }

    #[test]
    fn an_icmp_error_after_synchronizing_or_to_the_listener_spoils_nothing() {
        let (s, mut out) = listener_left_listening();
        out.injected
            .push(icmp(Direction::In, Icmp::Unreachable(0), true));
        out.injected
            .push(icmp(Direction::Out, Icmp::TimeExceeded, false));
        out.injected
            .push(icmp(Direction::In, Icmp::SourceQuench, false));
        out.injected
            .push(icmp(Direction::In, Icmp::TooBig(1280), false));
        assert!(
            spoilers(&s, &out, 0).is_empty(),
            "{:?}",
            spoilers(&s, &out, 0)
        );
        assert!(conn0_hang(&s, &out));
    }

    /// A one-connection scenario, the stack under test connecting, the
    /// peer sinking, nothing else drawn.
    fn plain() -> Scenario {
        let mut s = generate(8_000_001, 0, &crate::dst::plan::DrawSettings::from_env());
        s.conns.truncate(1);
        s.events.clear();
        s.udp.clear();
        s.chaos.loss_ppm = 0;
        s.chaos.hold_ppm = 0;
        s.chaos.jitter_us = 0;
        s.chaos.delay_us = 100;
        let c = &mut s.conns[0];
        c.v6 = false;
        c.open = Open::SubjectConnects;
        c.peer.mode = Mode::Sink;
        c.peer.close_rst = false;
        c.actions.clear();
        c.tcp.timeout_ms = None;
        c.tcp.keep_alive_ms = None;
        c.strip = None;
        c.extra = super::super::plan::Extra::default();
        s
    }

    #[test]
    fn a_keep_alive_into_a_zero_window_leaves_no_text_waiting() {
        // 300018824082 (ours>ours): the program writes at the start and
        // 14.1 s later. Between them a keep-alive meets a window of zero,
        // and the next is answered with the window open.
        use super::super::plan::{Act, Action};
        let mut s = plain();
        let write = |after, n| Action {
            when: When::OnState(TcpState::Established, after),
            act: Act::Send(n),
        };
        let (out, back, a) = (Direction::Out, Direction::In, flag::ACK);
        let shut = |mut e: crate::monitor::Event| {
            let t = super::super::frames::ETH + 20;
            super::super::edge::patch(&mut e.frame, t, t + 16, t + 14, &[0, 0]);
            e
        };
        let mut late = |written: i64, text: i64| {
            s.conns[0].actions = vec![write(0, 100), write(written, 200)];
            let mut events = vec![
                ev(&s, 0, out, true, 5, 0, flag::SYN, 0, &[]),
                ev(&s, 1, back, false, 900, 6, flag::SYN | a, 0, &[]),
                ev(&s, 20, out, true, 6, 901, a, 100, &[]),
                shut(ev(&s, 1_000_000, back, false, 901, 106, a, 0, &[])),
            ];
            for (at, window) in [(1_500_000, false), (2_000_000, true)] {
                let answer = |at, sent| {
                    let e = ev(&s, at, back, sent, 901, 106, a, 0, &[]);
                    if window { e } else { shut(e) }
                };
                events.push(ev(&s, at, out, true, 105, 901, a, 0, &[]));
                events.push(ev(&s, at + 1, out, false, 105, 901, a, 0, &[]));
                events.push(answer(at + 2, true));
                events.push(answer(at + 3, false));
            }
            events.push(ev(&s, text, out, true, 106, 901, a, 200, &[]));
            rules(&s, &outcome(&s, events, EdgeLog::default()))
                .contains(&"window-unused-after-probe")
        };
        assert!(!late(14_000_000, 14_000_010));
        assert!(
            late(14_000_000, 15_000_011),
            "control: more than 1 s after the write"
        );
        assert!(
            late(1_200_000, 14_000_010),
            "control: the text waited when the window opened"
        );
    }

    #[test]
    fn a_segment_with_a_too_old_ack_opens_no_window_after_a_probe() {
        // 300201035414 (ours>rattle): the peer's window stayed 0 until
        // 101 s, and at 7.7 s a forged segment in the window, its ACK far
        // below SND.UNA, said 1024. It is discarded (RFC 5961 5.2).
        let s = plain();
        let (out, back, a) = (Direction::Out, Direction::In, flag::ACK);
        let window = |mut e: crate::monitor::Event, w: [u8; 2]| {
            let t = super::super::frames::ETH + 20;
            super::super::edge::patch(&mut e.frame, t, t + 16, t + 14, &w);
            e
        };
        let una = 100_105u32;
        // Every window before is 1000, so MAX.SND.WND is 1000.
        let late = |ack: u32| {
            let given = [0x3, 0xe8];
            let events = vec![
                window(
                    ev(&s, 0, out, true, una - 100, 0, flag::SYN, 0, &[]),
                    [0xff, 0xff],
                ),
                window(
                    ev(&s, 1, back, false, 900, una - 99, flag::SYN | a, 0, &[]),
                    given,
                ),
                ev(&s, 20, out, true, una - 99, 901, a, 99, &[]),
                window(ev(&s, 1_000_000, back, false, 901, una, a, 0, &[]), [0, 0]),
                ev(&s, 2_000_000, out, true, una - 1, 901, a, 0, &[]),
                ev(&s, 2_000_001, out, false, una - 1, 901, a, 0, &[]),
                window(ev(&s, 2_000_002, back, true, 901, una, a, 0, &[]), [0, 0]),
                window(ev(&s, 2_000_003, back, false, 901, una, a, 0, &[]), [0, 0]),
                window(ev(&s, 3_000_000, back, false, 950, ack, a, 0, &[]), [4, 0]),
                window(ev(&s, 9_000_000, back, false, 901, una, a, 0, &[]), given),
                ev(&s, 9_000_001, out, true, una, 901, a, 200, &[]),
            ];
            rules(&s, &outcome(&s, events, EdgeLog::default()))
                .contains(&"window-unused-after-probe")
        };
        assert!(!late(una - 1001));
        assert!(late(una - 1000), "control: an ACK in range");
    }

    #[test]
    fn an_octet_sent_before_the_window_closed_waits_for_its_timer_and_no_longer() {
        // 300019378998 (ours>smol): the last octet sent lies past the edge
        // when the window closes. The timer sends it again, the peer refuses
        // it, and it waits for the doubled timer though the window opens.
        let s = plain();
        let (out, back, a) = (Direction::Out, Direction::In, flag::ACK);
        let shut = |mut e: crate::monitor::Event| {
            let t = super::super::frames::ETH + 20;
            super::super::edge::patch(&mut e.frame, t, t + 16, t + 14, &[0, 0]);
            e
        };
        // Octets 6 to `end` go, all below 105 are acknowledged by a window
        // of zero at 1 s, the octet at 105 goes at `probes`, the window
        // opens at `opens`, and text from `seq` goes at `text`.
        let found = |rule, end: u32, probes: &[i64], opens: i64, text: i64, seq: u32| {
            let answer = |at, sent| ev(&s, at, back, sent, 901, 105, a, 0, &[]);
            let mut events = vec![
                ev(&s, 0, out, true, 5, 0, flag::SYN, 0, &[]),
                ev(&s, 1, back, false, 900, 6, flag::SYN | a, 0, &[]),
                ev(&s, 20, out, true, 6, 901, a, end as usize - 6, &[]),
                shut(answer(1_000_000, false)),
            ];
            for at in probes {
                events.push(ev(&s, *at, out, true, 105, 901, a, 1, &[]));
                events.push(ev(&s, at + 1, out, false, 105, 901, a, 1, &[]));
                events.push(shut(answer(at + 2, true)));
                events.push(shut(answer(at + 3, false)));
            }
            events.push(answer(opens, false));
            events.push(ev(&s, text, out, true, seq, 901, a, 200, &[]));
            rules(&s, &outcome(&s, events, EdgeLog::default())).contains(&rule)
        };
        let late = |end, probes: &[i64], opens, text| {
            found("window-unused-after-probe", end, probes, opens, text, 105)
        };
        let sec = |n: i64| n * 1_000_000;
        // Sent at 2 s by a timer of 1 s: due again at 4 s.
        let once = [sec(2)];
        assert!(!late(106, &once, 2_500_000, sec(4)), "at its timer");
        assert!(late(106, &once, 2_500_000, 4_020_000), "past its timer");
        assert!(late(105, &once, 2_500_000, sec(4)), "never sent before");
        // The same after a second refusal: the timer is 2 s, then 4 s.
        let twice = [sec(2), sec(4)];
        assert!(!late(106, &twice, 4_500_000, sec(8)));
        assert!(late(106, &twice, 4_500_000, 8_020_000));
        assert!(late(105, &twice, 4_500_000, sec(8)));
        // A timer that no longer doubles is at its largest, 60 s here.
        let long = [2, 4, 8, 16, 32, 64, 124].map(sec);
        assert!(!late(106, &long, sec(130), sec(184)));
        assert!(late(106, &long, sec(130), sec(185)));
        // 300019730499 (ours>smol): the text after it went before as well,
        // and goes again when the window opens. The octet waits for its timer.
        let hole = |end, text| found("hole-after-refused-probe", end, &once, 2_500_000, text, 106);
        assert!(!hole(306, 2_500_010), "before its timer");
        assert!(hole(306, 4_020_000), "past its timer");
        assert!(hole(105, 2_500_010), "never sent before");
    }

    /// A TCP frame going `d` (sent, or delivered) on conn 0's 4-tuple
    /// (`back`: the other way round).
    #[allow(
        clippy::too_many_arguments,
        clippy::many_single_char_names,
        reason = "every field of a test segment"
    )]
    fn ev(
        s: &Scenario,
        at: i64,
        d: Direction,
        sent: bool,
        seq: u32,
        ack: u32,
        flags: u8,
        len: usize,
        sack: &[(u32, u32)],
    ) -> crate::monitor::Event {
        ev_port(s, at, d, sent, None, seq, ack, flags, len, sack)
    }

    /// A SYN with a window scale of 2 between conn 0's port and `remote`.
    fn scaled_syn(s: &Scenario, d: Direction, remote: u16) -> crate::monitor::Event {
        use super::super::frames::{Ip4, Seg, ethernet, ip_packet, tcp};
        use crate::scenarios::{peer_ip, subject_ip};
        let here = s.conns[0].subject_port;
        let (src, dst, sport, dport) = if d == Direction::Out {
            (subject_ip(false), peer_ip(false), here, remote)
        } else {
            (peer_ip(false), subject_ip(false), remote, here)
        };
        let seg = Seg {
            sport,
            dport,
            seq: 1,
            ack: 0,
            flags: flag::SYN,
            window: 60_000,
            payload: Vec::new(),
            options: vec![3, 3, 2, 1],
        };
        let p = ip_packet(src, dst, 6, &tcp(src, dst, &seg), Ip4::default());
        crate::monitor::Event {
            time_us: 0,
            direction: d,
            sent: true,
            frame: ethernet([2; 6], [4; 6], &p),
            dropped: false,
        }
    }

    #[allow(
        clippy::too_many_arguments,
        clippy::many_single_char_names,
        reason = "every field of a test segment"
    )]
    fn ev_port(
        s: &Scenario,
        at: i64,
        d: Direction,
        sent: bool,
        remote: Option<u16>,
        seq: u32,
        ack: u32,
        flags: u8,
        len: usize,
        sack: &[(u32, u32)],
    ) -> crate::monitor::Event {
        use crate::scenarios::{peer_ip, subject_ip};
        let c = &s.conns[0];
        let remote = remote.unwrap_or(c.peer_port);
        let (src, dst, sport, dport) = if d == Direction::Out {
            (subject_ip(false), peer_ip(false), c.subject_port, remote)
        } else {
            (peer_ip(false), subject_ip(false), remote, c.subject_port)
        };
        let mut options = Vec::new();
        if !sack.is_empty() {
            options.extend_from_slice(&[1, 1, 5, 2 + 8 * sack.len() as u8]);
            for (a, b) in sack {
                options.extend_from_slice(&a.to_be_bytes());
                options.extend_from_slice(&b.to_be_bytes());
            }
        }
        let seg = super::super::frames::Seg {
            sport,
            dport,
            seq,
            ack,
            flags,
            window: 60_000,
            payload: vec![0; len],
            options,
        };
        let t = super::super::frames::tcp(src, dst, &seg);
        let p =
            super::super::frames::ip_packet(src, dst, 6, &t, super::super::frames::Ip4::default());
        crate::monitor::Event {
            time_us: at,
            direction: d,
            sent,
            frame: super::super::frames::ethernet([2; 6], [4; 6], &p),
            dropped: false,
        }
    }

    fn outcome(s: &Scenario, events: Vec<crate::monitor::Event>, log: EdgeLog) -> Outcome {
        let mut side = SubjectSide::default();
        side.states = vec![(0, TcpState::SynSent), (10, TcpState::Established)];
        Outcome {
            subject: vec![side; s.conns.len()],
            peer: vec![None; s.conns.len()],
            peer_error: vec![None; s.conns.len()],
            peer_start: None,
            stalled: None,
            unknown: Vec::new(),
            peer_ended: vec![true; s.conns.len()],
            events,
            edge: vec![log],
            ..Outcome::default()
        }
    }

    fn rules(s: &Scenario, out: &Outcome) -> Vec<&'static str> {
        judge(s, out).findings.iter().map(|f| f.rule).collect()
    }

    /// DST 1427000020112 (ours>ours): the peer sent past a window of 1
    /// with frames, that ACK among them, still in its device.
    #[test]
    fn a_window_the_peer_has_not_read_yet_holds_it_to_nothing() {
        let s = plain();
        let run = |deferred: bool| {
            let mut out = outcome(&s, Vec::new(), EdgeLog::default());
            out.violations.push(crate::monitor::Violation {
                first_window: None,
                rule: "window-now",
                sender: Direction::In,
                time_us: 1_013_139,
                detail: String::new(),
            });
            if deferred {
                out.peer_rx_deferred.push(1_013_139);
            }
            rules(&s, &out).contains(&"window-now")
        };
        assert!(!run(true));
        assert!(run(false), "control");
    }

    #[test]
    fn a_wire_rule_is_put_on_the_connection_its_frame_was_on() {
        let mut s = plain();
        let mut other = s.conns[0].clone();
        other.subject_port += 7;
        other.peer_port += 7;
        s.conns.push(other);
        let on = |i: usize, at: i64| {
            let mut one = s.clone();
            one.conns.swap(0, i);
            ev(&one, at, Direction::In, true, 1, 1, flag::ACK, 9, &[])
        };
        let item = |events: Vec<crate::monitor::Event>| {
            let v = crate::monitor::Violation {
                first_window: None,
                rule: "mss",
                sender: Direction::In,
                time_us: events[0].time_us,
                detail: String::new(),
            };
            item_of(&s, &outcome(&s, events, EdgeLog::default()), &v)
        };
        assert_eq!(item(vec![on(1, 5), on(0, 6)]), "conn 1");
        assert_eq!(item(vec![on(0, 5), on(1, 6)]), "conn 0");
        assert_eq!(item(vec![on(0, 5), on(1, 5)]), "wire", "either may be it");
    }

    #[test]
    fn octets_read_twice_are_the_readers_fault() {
        // 300210001441 (ours>freertos): 5 octets went, each copy right, and
        // the peer's application read 28.
        let blamed = |len: usize| {
            let s = plain();
            let (to, a) = (Direction::Out, flag::ACK);
            let events = vec![
                ev(&s, 0, to, true, 99, 0, flag::SYN, 0, &[]),
                ev(&s, 10, to, true, 100, 6, a, len, &[]),
            ];
            let mut out = outcome(&s, events, EdgeLog::default());
            out.subject[0].tx = 5;
            out.peer[0] = Some(crate::app::Report {
                rx: 28,
                tx: 0,
                bad: None,
                err: "none".into(),
            });
            let judged = judge(&s, &out);
            let of = |rule| {
                judged
                    .findings
                    .iter()
                    .find(|f| f.rule == rule)
                    .map(|f| f.who)
            };
            of("octets-invented")
        };
        assert_eq!(blamed(0), Some(Who::Peer));
        assert_eq!(blamed(28), Some(Who::Either), "control: 28 octets went");
    }

    /// DST round 513, 300002915375 (ours>linux, Linux 7.3.9, Fast Open):
    /// 1420 octets in Linux's SYN, resent and read; its application's write
    /// returned EPIPE after the reset, and it counted none sent.
    #[test]
    fn octets_a_failed_write_put_in_a_syn_are_not_invented() {
        let run = |read: u64, err: &str| {
            let mut s = plain();
            s.conns[0].peer.mode = Mode::Duplex(2260);
            let mut out = outcome(&s, Vec::new(), EdgeLog::default());
            out.subject[0].rx = read;
            out.peer[0] = Some(crate::app::Report {
                rx: 0,
                tx: 0,
                bad: None,
                err: err.into(),
            });
            rules(&s, &out).contains(&"octets-invented")
        };
        assert!(!run(1420, "pipe"));
        assert!(run(1420, "none"), "control: a count that ended well");
        assert!(run(2261, "pipe"), "control: more than its plan had");
    }

    /// DST seed 1422800000770 (ours>smol): 3082046243 went at 1.111364 s,
    /// again at 1.819010 s when the application turned Nagle off (72 octets
    /// from SND.UNA's restart, as the window after the timeout allowed), and
    /// at 1.903 s by the timer, 528 ms after its 264 ms one.
    #[test]
    fn a_send_the_application_set_off_is_no_timers() {
        let run = |at: i64| {
            let mut s = plain();
            s.conns[0].actions = vec![super::super::plan::Action {
                when: When::At(at),
                act: Act::Set(TcpSetting::Nagle(false)),
            }];
            let mut out = outcome(&s, Vec::new(), EdgeLog::default());
            out.flat_backoff = vec![(3_082_046_243, vec![1_111_364, 1_819_010, 1_903_000])];
            rules(&s, &out).contains(&"backoff")
        };
        assert!(!run(1_819_010));
        assert!(run(1_500_000), "control: Nagle turned off at another time");
    }

    /// `plain()` with its connection gone and one UDP item.
    fn udp_only(udp: Udp) -> (Scenario, Outcome) {
        let mut s = plain();
        s.conns.clear();
        s.udp = vec![UdpItem { at: 2_000_000, udp }];
        let out = Outcome {
            udp: vec![super::super::world::UdpSide {
                payload: vec![7; 8],
                ..Default::default()
            }],
            elapsed: 200_000_000,
            ..Outcome::default()
        };
        (s, out)
    }

    fn inbound(to: To, open: bool, fragments: Option<Fragments>) -> Udp {
        Udp::Inbound {
            v6: false,
            to,
            size: 8,
            open,
            checksum: Checksum::Right,
            fragments,
        }
    }

    #[test]
    fn a_datagram_for_another_host_taken_or_a_broadcast_answered_is_found() {
        let (s, mut out) = udp_only(inbound(To::Other, true, None));
        assert!(rules(&s, &out).is_empty(), "control: discarded");
        out.udp[0].got.push(vec![7; 8]);
        assert!(rules(&s, &out).contains(&"ip-not-for-me"));
        for to in [To::Broadcast, To::Multicast, To::LinkBroadcast, To::Other] {
            let (s, mut out) = udp_only(inbound(to, false, None));
            assert!(
                rules(&s, &out).is_empty(),
                "{to:?}: no port unreachable owed"
            );
            out.udp[0].port_unreachable = true;
            assert!(rules(&s, &out).contains(&"icmp-error-forbidden"), "{to:?}");
        }
        let (s, mut out) = udp_only(inbound(To::Broadcast, true, None));
        out.udp[0].got.push(vec![7; 8]);
        assert!(rules(&s, &out).is_empty(), "a broadcast may be taken");
    }

    #[test]
    #[allow(
        clippy::too_many_lines,
        reason = "the datagram, its first fragment and the report"
    )]
    fn a_reassembly_timed_out_after_fragment_zero_without_time_exceeded_is_found() {
        use crate::scenarios::{peer_ip, subject_ip};
        let f = Fragments {
            size: 256,
            order: 0,
            duplicate: None,
            missing: Some(2),
            overlap: None,
            late: None,
            odd_middle: false,
        };
        let mut udp = inbound(To::Own, true, Some(f));
        if let Udp::Inbound { size, .. } = &mut udp {
            *size = 500;
        }
        let (s, mut out) = udp_only(udp);
        assert!(
            rules(&s, &out).is_empty(),
            "control: fragment zero never reached the stack under test"
        );
        let port = udp_port(&s, 0);
        let datagram = super::super::frames::udp(
            (peer_ip(false), 9),
            (subject_ip(false), port),
            &[0; 500],
            Checksum::Right,
        );
        let first = super::super::frames::fragments(
            peer_ip(false),
            subject_ip(false),
            17,
            udp_fragment_id(&s, 0),
            &super::super::frames::cut(&datagram, 256),
        )
        .remove(0);
        out.events.push(crate::monitor::Event {
            time_us: 2_000_100,
            direction: Direction::In,
            sent: false,
            frame: super::super::frames::ethernet([4; 6], [2; 6], &first),
            dropped: false,
        });
        assert!(rules(&s, &out).contains(&"reassembly-time-exceeded"));
        // Control: IPv4 keeps an exact copy's reassembly (RFC 791 3.2).
        let mut twice = s.clone();
        if let Udp::Inbound {
            fragments: Some(f), ..
        } = &mut twice.udp[0].udp
        {
            f.duplicate = Some(0);
        }
        assert!(rules(&twice, &out).contains(&"reassembly-time-exceeded"));
        // Control: beyond the 576 octets every IPv4 host reassembles, a
        // host may refuse the datagram before reassembly starts.
        let mut big = s.clone();
        if let Udp::Inbound { size, .. } = &mut big.udp[0].udp {
            *size = 1000;
        }
        assert!(rules(&big, &out).is_empty(), "control: beyond EMTU_R");
        let quoted = super::super::frames::ip_packet(
            peer_ip(false),
            subject_ip(false),
            17,
            &super::super::frames::udp(
                (peer_ip(false), 9),
                (subject_ip(false), port),
                &[0; 248],
                Checksum::Right,
            ),
            super::super::frames::Ip4::default(),
        );
        let te = super::super::frames::icmp_error(
            subject_ip(false),
            peer_ip(false),
            (11, 1),
            0,
            &quoted,
        );
        out.events.push(crate::monitor::Event {
            time_us: 32_000_000,
            direction: Direction::Out,
            sent: true,
            frame: super::super::frames::ethernet([2; 6], [4; 6], &te),
            dropped: false,
        });
        assert!(rules(&s, &out).is_empty(), "control: Time Exceeded sent");
        out.events.pop();
        out.elapsed = 100_000_000;
        assert!(
            rules(&s, &out).is_empty(),
            "control: the run ended before 120 s"
        );
    }

    #[test]
    fn sending_from_an_address_found_a_duplicate_is_found() {
        use crate::scenarios::{peer_ip, subject_ip};
        let mut s = plain();
        s.conns[0].v6 = true;
        s.dad_conflict = true;
        let target = match subject_ip(true) {
            std::net::IpAddr::V6(a) => a,
            std::net::IpAddr::V4(_) => unreachable!(),
        };
        let mut out = outcome(&s, Vec::new(), EdgeLog::default());
        out.dad_answers = vec![(1000, target)];
        let syn = super::super::frames::tcp(
            subject_ip(true),
            peer_ip(true),
            &super::super::frames::Seg {
                sport: s.conns[0].subject_port,
                dport: s.conns[0].peer_port,
                flags: flag::SYN,
                window: 1000,
                ..Default::default()
            },
        );
        let p = super::super::frames::ip_packet(
            subject_ip(true),
            peer_ip(true),
            6,
            &syn,
            super::super::frames::Ip4::default(),
        );
        assert!(
            !rules(&s, &out).contains(&"dad-duplicate-used"),
            "control: nothing sent"
        );
        out.events.push(crate::monitor::Event {
            time_us: 5000,
            direction: Direction::Out,
            sent: true,
            frame: super::super::frames::ethernet([2; 6], [4; 6], &p),
            dropped: false,
        });
        assert!(rules(&s, &out).contains(&"dad-duplicate-used"));
    }

    #[test]
    fn an_ack_past_the_fin_that_came_discards_no_sacked_text() {
        // 300204093920 (ours>lwip): lwIP's octets 410 to 474 were SACKed,
        // and the segment before them, sent again, had a FIN numbered 410.
        let s = plain();
        let (o, i, a) = (Direction::Out, Direction::In, flag::ACK);
        let reneged = |flags| {
            let events = vec![
                ev(&s, 20, o, true, 1, 405, a, 0, &[(410, 475)]),
                ev(&s, 30, i, false, 405, 1, flags, 5, &[]),
                ev(&s, 31, o, true, 1, 411, a, 0, &[]),
            ];
            rules(&s, &outcome(&s, events, EdgeLog::default())).contains(&"sack-renege")
        };
        assert!(!reneged(flag::FIN | a));
        assert!(reneged(a), "control: no FIN came");
    }

    #[test]
    fn a_renege_the_sender_never_repairs_is_its_finding_not_the_receivers() {
        let mut s = plain();
        s.conns[0].extra.renege = Some(super::super::plan::Renege {
            toward: Direction::In,
            nth: 2,
        });
        let log = EdgeLog {
            renege_dropped: vec![(1000, 1100), (1100, 1200)],
            renege_widened: 1,
            renege_first_at: Some(20),
            ..EdgeLog::default()
        };
        let a = flag::ACK;
        let mut events = vec![
            ev(&s, 20, Direction::Out, true, 1, 1000, a, 0, &[(1100, 1300)]),
            ev(&s, 30, Direction::In, true, 1000, 1, a, 100, &[]),
            ev(&s, 31, Direction::Out, true, 1, 1100, a, 0, &[(1200, 1300)]),
        ];
        let found = rules(&s, &outcome(&s, events.clone(), log.clone()));
        assert!(found.contains(&"sack-renege-not-repaired"), "{found:?}");
        assert!(!found.contains(&"sack-renege"), "{found:?}");
        // The sender resends the left edge: repaired.
        events.push(ev(&s, 500, Direction::In, true, 1100, 1, a, 100, &[]));
        let found = rules(&s, &outcome(&s, events, log));
        assert!(!found.contains(&"sack-renege-not-repaired"), "{found:?}");
    }

    #[test]
    #[allow(clippy::too_many_lines, reason = "each answer to a SYN in TIME-WAIT")]
    fn a_syn_with_an_older_isn_must_not_reopen_time_wait() {
        let mut s = plain();
        s.conns[0].extra.time_wait_syn = Some(super::super::plan::TimeWaitSyn {
            toward: Direction::In,
            higher: false,
            delta: 100,
            timestamps: false,
            after_us: 1,
        });
        let log = EdgeLog {
            time_wait_syn: Some((100, 500, false, TcpState::TimeWait)),
            ..EdgeLog::default()
        };
        let reply = |flags, ack| {
            let events = vec![ev(&s, 100, Direction::Out, true, 9000, ack, flags, 0, &[])];
            rules(&s, &outcome(&s, events, log.clone()))
        };
        assert!(reply(flag::SYN | flag::ACK, 501).contains(&"time-wait-reopen-old"));
        assert!(reply(flag::RST, 0).contains(&"time-wait-syn-reset"));
        // 11002575 (smol>smol): a RST 275 ms after the SYN, past any round
        // trip, answers something else.
        let late = vec![ev(
            &s,
            275_100,
            Direction::Out,
            true,
            9000,
            0,
            flag::RST,
            0,
            &[],
        )];
        let found = rules(&s, &outcome(&s, late, log.clone()));
        assert!(!found.contains(&"time-wait-syn-reset"), "{found:?}");
        let acked = reply(flag::ACK, 3000);
        assert!(
            !acked.iter().any(|r| r.starts_with("time-wait")),
            "{acked:?}"
        );
        // RFC 6191 2: an old SYN is silently dropped; a new one that
        // reopens nothing gets the ACK of RFC 9293 3.10.7.4.
        let none = rules(&s, &outcome(&s, Vec::new(), log.clone()));
        assert!(!none.contains(&"time-wait-syn-unanswered"), "{none:?}");
        if let Some(tw) = &mut s.conns[0].extra.time_wait_syn {
            tw.higher = true;
        }
        let none = rules(&s, &outcome(&s, Vec::new(), log.clone()));
        assert!(none.contains(&"time-wait-syn-unanswered"), "{none:?}");
        // 11000094 (gvisor>ours): the peer's TIME-WAIT was ended by the
        // subject's RST before the SYN (RFC 9293 3.10.7.4), so the peer's
        // RST,ACK answers a SYN in CLOSED (3.10.7.1).
        let mut s = s.clone();
        if let Some(tw) = &mut s.conns[0].extra.time_wait_syn {
            tw.toward = Direction::Out;
        }
        let log = EdgeLog {
            time_wait_syn: Some((100, 500, false, TcpState::Closed)),
            ..EdgeLog::default()
        };
        let events = vec![
            ev(&s, 50, Direction::Out, true, 400, 0, flag::RST, 0, &[]),
            ev(&s, 51, Direction::Out, false, 400, 0, flag::RST, 0, &[]),
            ev(
                &s,
                100,
                Direction::In,
                true,
                0,
                501,
                flag::RST | flag::ACK,
                0,
                &[],
            ),
        ];
        let found = rules(&s, &outcome(&s, events, log));
        assert!(
            !found.iter().any(|r| r.starts_with("time-wait")),
            "{found:?}"
        );
    }

    #[test]
    fn urgent_octets_a_sender_put_past_its_own_fin_are_not_the_receivers() {
        // 1415500001514 (ours>lwip): lwIP 2.2.2's `tcp_split_unsent_seg` left
        // the FIN on the first piece of a split segment; the 32 octets of
        // the second piece came after it.
        let mut s = plain();
        s.conns[0].extra.urgent[1] = Some(super::super::plan::Urgent {
            every: 2,
            pointer: super::super::plan::UrgentPointer::End,
        });
        let log = EdgeLog {
            urgent_marks: [0, 5],
            ..EdgeLog::default()
        };
        let judged = |second: u32| {
            let events = vec![
                ev(
                    &s,
                    1,
                    Direction::In,
                    true,
                    971,
                    0,
                    flag::FIN | flag::ACK,
                    1,
                    &[],
                ),
                ev(
                    &s,
                    2,
                    Direction::In,
                    true,
                    second,
                    0,
                    flag::FIN | flag::ACK,
                    32,
                    &[],
                ),
            ];
            let mut out = outcome(&s, events, log.clone());
            out.subject[0].rx = 1201;
            out.subject[0].fin = true;
            out.peer[0] = Some(crate::app::Report {
                rx: 0,
                tx: 1233,
                bad: None,
                err: "none".into(),
            });
            judge(&s, &out)
        };
        let j = judged(972);
        assert!(
            !j.findings
                .iter()
                .any(|f| f.rule == "urgent-octets-lost" && f.who == Who::Subject),
            "{:?}",
            j.findings
        );
        // Control: the 32 octets resent from 971 end at the FIN.
        let j = judged(939);
        assert!(
            j.findings
                .iter()
                .any(|f| f.rule == "urgent-octets-lost" && f.who == Who::Subject),
            "{:?}",
            j.findings
        );
    }

    #[test]
    fn urgent_octets_left_out_of_the_stream_are_the_receivers() {
        let mut s = plain();
        s.conns[0].extra.urgent[0] = Some(super::super::plan::Urgent {
            every: 1,
            pointer: super::super::plan::UrgentPointer::End,
        });
        let log = EdgeLog {
            urgent_marks: [2, 0],
            ..EdgeLog::default()
        };
        let mut out = outcome(&s, Vec::new(), log);
        out.subject[0].tx = 1000;
        out.peer[0] = Some(crate::app::Report {
            rx: 998,
            tx: 0,
            bad: None,
            err: "none".into(),
        });
        let j = judge(&s, &out);
        let f = j.findings.iter().find(|f| f.rule == "urgent-octets-lost");
        assert!(f.is_some_and(|f| f.who == Who::Peer), "{:?}", j.findings);
        // 11003058: a peer that aborts (Mode::Rst, err "none") read nothing.
        s.conns[0].peer.mode = Mode::Rst;
        let j = judge(&s, &out);
        assert!(
            !j.findings.iter().any(|f| f.rule == "urgent-octets-lost"),
            "{:?}",
            j.findings
        );
    }

    #[test]
    fn a_syn_to_a_tentative_address_may_go_unanswered() {
        // DST 1435800001183 (ours>linux): a Fast Open SYN with 1400 octets
        // came at 2.5 ms, while the IPv6 address was tentative, and was
        // discarded (RFC 4862 5.4); the same SYN without data at 1.017 s,
        // the listener closed, drew <SEQ=0><ACK=SEG.SEQ+1><CTL=RST,ACK>.
        let mut s = plain();
        s.conns[0].open = Open::SubjectListens;
        s.conns[0].peer_at = s.conns[0].open_at + 5000;
        s.conns[0].extra.syn_flood = Some(super::super::plan::SynFlood {
            count: 2,
            lead_us: 100,
        });
        let log = EdgeLog {
            flood: vec![(0, 60_001, 77)],
            ..EdgeLog::default()
        };
        let found = |v6: bool| {
            let mut s = s.clone();
            s.conns[0].v6 = v6;
            let syn = |at, len| {
                ev_port(
                    &s,
                    at,
                    Direction::In,
                    false,
                    Some(60_001),
                    77,
                    0,
                    flag::SYN,
                    len,
                    &[],
                )
            };
            let r = ev_port(
                &s,
                1_017_231,
                Direction::Out,
                true,
                Some(60_001),
                0,
                78,
                flag::RST | flag::ACK,
                0,
                &[],
            );
            let events = vec![syn(2472, 1400), syn(1_016_793, 0), r];
            rules(&s, &outcome(&s, events, log.clone()))
        };
        assert!(
            !found(true).contains(&"syn-reset-form"),
            "{:?}",
            found(true)
        );
        assert!(
            found(false).contains(&"syn-reset-form"),
            "control: IPv4 has no tentative address"
        );
    }

    #[test]
    fn a_syn_that_came_while_every_reset_place_was_taken_may_go_unanswered() {
        // DST 300005515072 (ours>linux): the flood's SYNs to a closed port
        // and their resets, which waited for the neighbour's address.
        let mut s = plain();
        s.conns[0].open_at = 0;
        s.conns[0].peer_at = 2000;
        s.conns[0].extra.syn_flood = Some(super::super::plan::SynFlood {
            count: 4,
            lead_us: 100,
        });
        let places = u16::try_from(fictionet_layer_tcp::RESETS).unwrap();
        let found = |flood: u16| {
            let (x, sr) = (flag::SYN, flag::RST | flag::ACK);
            let ev = |at, sent, port, seq, ack, flags, len| {
                let way = if sent { Direction::Out } else { Direction::In };
                ev_port(&s, at, way, sent, Some(port), seq, ack, flags, len, &[])
            };
            let port = s.conns[0].peer_port;
            let mut events = Vec::new();
            for k in 0..flood {
                events.push(ev(1_773_181, false, 60_000 + k, 77, 0, x, 0));
            }
            events.push(ev(1_774_707, false, port, 500, 0, x, 7));
            for k in 0..flood {
                events.push(ev(1_809_244, true, 60_000 + k, 0, 78, sr, 0));
            }
            events.push(ev(2_829_947, false, port, 500, 0, x, 0));
            events.push(ev(2_847_474, true, port, 0, 501, sr, 0));
            rules(&s, &outcome(&s, events, EdgeLog::default()))
        };
        assert!(
            !found(places).contains(&"syn-reset-form"),
            "{:?}",
            found(places)
        );
        assert!(
            found(places - 1).contains(&"syn-reset-form"),
            "control: a place was free"
        );
    }

    #[test]
    fn a_syn_to_a_listener_busy_in_syn_received_may_go_unanswered() {
        // DST 1449800006981 (ours>linux): the listener held the flood's SYN
        // in SYN-RECEIVED from 1.4 ms to 5.5 ms; a Fast Open SYN with 1
        // octet at 1.9 ms was not answered, and the same SYN without data
        // at 1.060 s drew <SEQ=0><ACK=SEG.SEQ+1><CTL=RST,ACK>.
        let mut s = plain();
        s.conns[0].open = Open::SubjectListens;
        s.conns[0].peer_at = s.conns[0].open_at + 5000;
        s.conns[0].extra.syn_flood = Some(super::super::plan::SynFlood {
            count: 2,
            lead_us: 100,
        });
        let log = EdgeLog {
            flood: vec![(0, 60_001, 77)],
            ..EdgeLog::default()
        };
        let ev = |at, d, port, (seq, ack), flags, len| {
            let out = d == Direction::Out;
            ev_port(&s, at, d, out, Some(port), seq, ack, flags, len, &[])
        };
        let syn = |at, len| ev(at, Direction::In, 60_001, (77, 0), flag::SYN, len);
        let reply = |at, port, seq, f| ev(at, Direction::Out, port, (seq, 78), f | flag::ACK, 0);
        let r = reply(1_060_232, 60_001, 0, flag::RST);
        let found = |busy_until: i64, held: u16| {
            let taken = reply(2263, held, 500, flag::SYN);
            let mut events = vec![syn(1913, 1), taken, syn(1_059_908, 0), r.clone()];
            if held == 60_001 {
                // The pair's own SYN again, after the SYN,ACK.
                events.insert(2, syn(2300, 1));
            }
            let mut out = outcome(&s, events, log.clone());
            out.subject[0].states = vec![
                (40, TcpState::Listen),
                (1384, TcpState::SynReceived),
                (busy_until, TcpState::Closed),
            ];
            rules(&s, &out)
        };
        assert!(
            !found(5464, 60_000).contains(&"syn-reset-form"),
            "{:?}",
            found(5464, 60_000)
        );
        assert!(
            found(1500, 60_000).contains(&"syn-reset-form"),
            "control: the listener was free when the first SYN came"
        );
        assert!(
            found(5464, 60_001).contains(&"syn-reset-form"),
            "control: the place was this pair's own"
        );
    }

    #[test]
    fn a_syn_to_a_listener_closing_another_connection_may_go_unanswered() {
        // 38291 (smol>linux): a flood's SYN took the listener at 9.6 ms and
        // its program closed at 9.7 ms, both before the neighbour's address
        // was known; Linux's SYN with 312 octets at 10.8 ms got no answer,
        // and the one without them at 1.021 s drew SEG.SEQ+1.
        let mut s = plain();
        s.conns[0].open = Open::SubjectListens;
        s.conns[0].extra.syn_flood = Some(super::super::plan::SynFlood {
            count: 2,
            lead_us: 100,
        });
        let c = s.conns[0].clone();
        let ev = |at, d, port, (seq, ack), flags, len| {
            let out = d == Direction::Out;
            ev_port(&s, at, d, out, Some(port), seq, ack, flags, len, &[])
        };
        let found = |free_at: i64, held: u16| {
            let syn = |at, len| ev(at, Direction::In, c.peer_port, (77, 0), flag::SYN, len);
            let (rst, fin) = (flag::RST | flag::ACK, flag::FIN | flag::ACK);
            let mut events = vec![
                syn(10_799, 312),
                ev(27_205, Direction::Out, held, (500, 9), fin, 0),
                syn(1_021_194, 0),
                ev(1_025_252, Direction::Out, c.peer_port, (0, 78), rst, 0),
            ];
            if held == c.peer_port {
                // The pair's own SYN again, after what it was sent.
                events.insert(2, syn(30_000, 312));
            }
            let mut out = outcome(&s, events, EdgeLog::default());
            out.subject[0].states = vec![
                (6, TcpState::Listen),
                (9_609, TcpState::SynReceived),
                (9_636, TcpState::FinWait1),
                (free_at, TcpState::Closed),
            ];
            rules(&s, &out).contains(&"syn-reset-form")
        };
        assert!(!found(53_000, 60_008));
        assert!(found(10_000, 60_008), "control: the listener was free");
        assert!(found(53_000, c.peer_port), "control: the place was its own");
    }

    #[test]
    fn an_echo_without_the_urgent_octets_linux_took_out_is_right() {
        // 300010150752 and 300009004455 (ours>linux): Linux gives an urgent
        // octet apart from the stream, so its Echo program never reads it.
        use super::super::edge::{patch, tcp_at};
        let mut s = plain();
        s.conns[0].peer.mode = Mode::Echo;
        let mut stream = [0; 40];
        fictionet_difftest_guest::fill(s.conns[0].seed, 0, &mut stream);
        let run = |real_time: bool, back: &[u8]| {
            let (toward, from, ack) = (Direction::Out, Direction::In, flag::ACK);
            let mut data = ev(&s, 20, toward, false, 101, 501, ack | flag::URG, 40, &[]);
            let (t, _) = tcp_at(&data.frame).unwrap();
            // The pointer is one past the octet at place 9.
            patch(&mut data.frame, t, t + 16, t + 18, &[0, 10]);
            let mut echo = ev(&s, 30, from, true, 501, 141, ack, back.len(), &[]);
            let (t, _) = tcp_at(&echo.frame).unwrap();
            patch(&mut echo.frame, t, t + 16, t + 20, back);
            let events = vec![
                ev(&s, 0, toward, false, 100, 0, flag::SYN, 0, &[]),
                ev(&s, 5, from, true, 500, 101, flag::SYN | ack, 0, &[]),
                ev(&s, 10, toward, true, 101, 501, ack, 0, &[]),
                data,
                echo,
            ];
            let mut out = outcome(&s, events, EdgeLog::default());
            out.real_time = real_time;
            out.subject[0].bad = (0..)
                .zip(back)
                .find(|(at, b)| stream[*at] != **b)
                .map(|x| x.0 as u64);
            out
        };
        let wrong = |out: &Outcome| {
            let found = rules(&s, out);
            ["stream-octets", "octets-read"].map(|rule| found.contains(&rule))
        };
        let without = |at: usize| [&stream[..at], &stream[at + 1..]].concat();
        let right = run(true, &without(9));
        assert_eq!(wrong(&right), [false, false]);
        // Controls: another octet left out, one changed after it, a stack
        // that is not Linux, and a wrong octet read of a right echo.
        assert_eq!(wrong(&run(true, &without(20))), [true, false]);
        let mut changed = without(9);
        changed[30] ^= 1;
        assert_eq!(wrong(&run(true, &changed)), [true, false]);
        assert_eq!(wrong(&run(false, &without(9))), [true, false]);
        let mut misread = right;
        misread.subject[0].bad = Some(3);
        assert_eq!(wrong(&misread), [false, true]);
        // What it still has to send back leaves that octet out too.
        let owed = |back: usize| {
            let echo = super::super::echo::without_urgent(&s, &run(true, &without(9)[..back]), 0);
            echo.unwrap().owed(40)
        };
        assert_eq!([owed(5), owed(20), owed(39)], [39; 3]);
    }

    #[test]
    fn a_reset_answering_an_ack_after_an_unanswered_syn_is_no_refusal() {
        // DST 1435000009010 (ours>ours): a copy of the SYN, then an ACK of
        // the SYN,ACK reached the listener back in LISTEN; its reset
        // <SEQ=SEG.ACK><CTL=RST> answers the ACK (RFC 9293 3.10.7.2).
        let mut s = plain();
        s.conns[0].open = Open::SubjectListens;
        s.conns[0].peer_at = s.conns[0].open_at + 5000;
        s.conns[0].extra.syn_flood = Some(super::super::plan::SynFlood {
            count: 2,
            lead_us: 100,
        });
        let log = EdgeLog {
            flood: vec![(0, 60_001, 77)],
            ..EdgeLog::default()
        };
        let came = |seq, ack, flags| {
            ev_port(
                &s,
                0,
                Direction::In,
                false,
                Some(60_001),
                seq,
                ack,
                flags,
                0,
                &[],
            )
        };
        let found = |rst_seq| {
            let r = ev_port(
                &s,
                1,
                Direction::Out,
                true,
                Some(60_001),
                rst_seq,
                0,
                flag::RST,
                0,
                &[],
            );
            let events = vec![came(77, 0, flag::SYN), came(78, 10, flag::ACK), r];
            rules(&s, &outcome(&s, events, log.clone()))
        };
        assert!(!found(10).contains(&"syn-reset-form"), "{:?}", found(10));
        assert!(
            found(11).contains(&"syn-reset-form"),
            "control: a reset that answers no ACK answers the SYN"
        );
    }

    #[test]
    #[allow(clippy::too_many_lines, reason = "the RST forms and the ABORT cases")]
    fn a_reset_refusing_a_syn_to_a_taken_listener_has_the_rfc_form() {
        let mut s = plain();
        s.conns[0].open = Open::SubjectListens;
        s.conns[0].peer_at = s.conns[0].open_at + 5000;
        s.conns[0].extra.syn_flood = Some(super::super::plan::SynFlood {
            count: 2,
            lead_us: 100,
        });
        let log = EdgeLog {
            flood: vec![(0, 60_001, 77)],
            ..EdgeLog::default()
        };
        let syn = |len: usize| {
            ev_port(
                &s,
                0,
                Direction::In,
                false,
                Some(60_001),
                77,
                0,
                flag::SYN,
                len,
                &[],
            )
        };
        let refusal = |len: usize, flags, seq, ack| {
            let r = ev_port(
                &s,
                0,
                Direction::Out,
                true,
                Some(60_001),
                seq,
                ack,
                flags,
                0,
                &[],
            );
            rules(&s, &outcome(&s, vec![syn(len), r], log.clone()))
        };
        let rst = |flags, seq, ack| refusal(0, flags, seq, ack);
        // A SYN with data (TCP Fast Open): SEG.LEN counts it (917000001814).
        let with_data = |ack| refusal(2, flag::RST | flag::ACK, 0, ack);
        assert!(!with_data(80).contains(&"syn-reset-form"));
        assert!(with_data(78).contains(&"syn-reset-form"));
        assert!(rst(flag::RST, 0, 0).contains(&"syn-reset-form"));
        // 11000290 (smol>ours): a half-open row the stack ends itself sends
        // <SEQ=SND.NXT><ACK=SYN+1>; the peer in SYN-SENT checks only the ACK
        // (RFC 9293 3.10.7.3), so the sequence number is not judged.
        assert!(!rst(flag::RST | flag::ACK, 5, 78).contains(&"syn-reset-form"));
        assert!(rst(flag::RST | flag::ACK, 0, 79).contains(&"syn-reset-form"));
        assert!(!rst(flag::RST | flag::ACK, 0, 78).contains(&"syn-reset-form"));
        // 1431800000025 (ours>linux): two SYNs with one ISN at one instant,
        // with 2 octets and with none, are answered in the order they came.
        let two = |first: u32, second: u32| {
            let r = |ack| {
                ev_port(
                    &s,
                    0,
                    Direction::Out,
                    true,
                    Some(60_001),
                    0,
                    ack,
                    flag::RST | flag::ACK,
                    0,
                    &[],
                )
            };
            let events = vec![syn(2), syn(0), r(first), r(second)];
            rules(&s, &outcome(&s, events, log.clone()))
        };
        assert!(!two(80, 78).contains(&"syn-reset-form"));
        assert!(
            two(78, 80).contains(&"syn-reset-form"),
            "control: answered out of order"
        );
        // 10000186: an ABORT in SYN-RECEIVED after the SYN,ACK sends
        // <SEQ=SND.NXT><CTL=RST> (RFC 9293 3.10.5): not an answer to the SYN.
        let syn_ack = ev_port(
            &s,
            0,
            Direction::Out,
            true,
            Some(60_001),
            9,
            78,
            flag::SYN | flag::ACK,
            0,
            &[],
        );
        let abort = ev_port(
            &s,
            1,
            Direction::Out,
            true,
            Some(60_001),
            10,
            0,
            flag::RST,
            0,
            &[],
        );
        let found = rules(
            &s,
            &outcome(&s, vec![syn(0), syn_ack, abort.clone()], log.clone()),
        );
        assert!(!found.contains(&"syn-reset-form"), "{found:?}");
        // 11001182: the SYN,ACK waited for the neighbour's address when the
        // ABORT came; the RST <SEQ=SND.NXT><CTL=RST> went out alone.
        let mut out = outcome(&s, vec![syn(0), abort], log);
        out.subject[0].aborted_in = Some(TcpState::SynReceived);
        let found = rules(&s, &out);
        assert!(!found.contains(&"syn-reset-form"), "{found:?}");
        // smoltcp's ABORT RST carries an ACK (11000551, smol>ours).
        let abort_ack = ev_port(
            &s,
            1,
            Direction::Out,
            true,
            Some(60_001),
            10,
            78,
            flag::RST | flag::ACK,
            0,
            &[],
        );
        let mut out = outcome(&s, vec![syn(0), abort_ack], EdgeLog::default());
        out.subject[0].aborted_in = Some(TcpState::SynReceived);
        out.edge[0].flood = vec![(0, 60_001, 77)];
        let found = rules(&s, &out);
        assert!(!found.contains(&"syn-reset-form"), "{found:?}");
    }

    #[test]
    fn a_listener_a_flood_syn_took_is_spoiled_even_when_it_synchronized() {
        // 11000227 (ours>gvisor): the one socket listening took a flood SYN,
        // its application closed it in SYN-RECEIVED (FIN-WAIT-1, RFC 9293
        // 3.10.4), and the peer's own SYN was reset.
        let mut s = plain();
        s.conns[0].open = Open::SubjectListens;
        s.conns[0].peer_at = s.conns[0].open_at + 5000;
        s.conns[0].extra.syn_flood = Some(super::super::plan::SynFlood {
            count: 2,
            lead_us: 100,
        });
        let mut out = outcome(&s, Vec::new(), EdgeLog::default());
        out.subject[0].states = vec![
            (0, TcpState::Listen),
            (1, TcpState::SynReceived),
            (2, TcpState::FinWait1),
            (3, TcpState::Closed),
        ];
        assert!(
            spoilers(&s, &out, 0)
                .iter()
                .any(|(r, _)| *r == "listener-taken"),
            "{:?}",
            spoilers(&s, &out, 0)
        );
        // Once it answered the peer's port, the connection is the peer's.
        out.events = vec![ev(
            &s,
            1,
            Direction::Out,
            true,
            9,
            78,
            flag::SYN | flag::ACK,
            0,
            &[],
        )];
        assert!(
            !spoilers(&s, &out, 0)
                .iter()
                .any(|(r, _)| *r == "listener-taken")
        );
    }

    #[test]
    fn a_cookie_handshake_reset_for_a_reordered_segment_is_spoiled() {
        // 11007075 (ours>gvisor): the peer's SYN got a cookie, its FIN,ACK
        // overtook its first ACK, and the listener reset it (the cookie
        // checks SEG.SEQ - 1; Linux's cookie_v4_check too).
        let mut s = plain();
        s.conns[0].open = Open::SubjectListens;
        s.conns[0].peer_at = s.conns[0].open_at + 5000;
        s.conns[0].extra.syn_flood = Some(super::super::plan::SynFlood {
            count: 2,
            lead_us: 100,
        });
        let events = vec![
            ev(
                &s,
                1,
                Direction::Out,
                true,
                9,
                78,
                flag::SYN | flag::ACK,
                0,
                &[],
            ),
            ev(&s, 2, Direction::Out, true, 10, 0, flag::RST, 0, &[]),
            ev(&s, 3, Direction::Out, true, 10, 78, flag::ACK, 100, &[]),
        ];
        let out = outcome(&s, events, EdgeLog::default());
        assert!(
            spoilers(&s, &out, 0)
                .iter()
                .any(|(r, _)| *r == "listener-cookie-reset"),
            "{:?}",
            spoilers(&s, &out, 0)
        );
    }

    #[test]
    fn text_that_overtakes_the_ack_of_a_peers_syn_cookie_may_be_reset() {
        // 1100300002359 (ours>linux, tcp_syncookies=2): our first segment
        // was too big for the path, the second one arrived alone.
        let spoiled = |cookies: bool, first: u32| {
            let s = plain();
            let events = vec![
                ev(&s, 1, Direction::Out, true, 9, 0, flag::SYN, 0, &[]),
                ev(
                    &s,
                    2,
                    Direction::In,
                    true,
                    77,
                    10,
                    flag::SYN | flag::ACK,
                    0,
                    &[],
                ),
                ev(&s, 4, Direction::Out, false, first, 78, flag::ACK, 100, &[]),
                ev(&s, 5, Direction::In, true, 78, 0, flag::RST, 0, &[]),
            ];
            let mut out = outcome(&s, events, EdgeLog::default());
            out.syn_cookies = cookies;
            spoilers(&s, &out, 0)
                .iter()
                .any(|(r, _)| *r == "peer-cookie-reset")
        };
        assert!(spoiled(true, 1010));
        assert!(!spoiled(true, 10), "the first ACK came first");
        assert!(!spoiled(false, 1010), "no cookies");
    }

    #[test]
    fn a_reset_after_a_syn_in_time_wait_is_the_hazard_of_rfc_1337() {
        // 1100200001462 (smol>ours): the plan's old SYN got an ACK from
        // TIME-WAIT, and the closed peer reset it.
        let spoiled = |state: TcpState, rst_at: i64| {
            let mut s = plain();
            s.conns[0].extra.time_wait_syn = Some(super::super::plan::TimeWaitSyn {
                toward: Direction::In,
                higher: false,
                delta: 256,
                timestamps: false,
                after_us: 550,
            });
            let log = EdgeLog {
                time_wait_syn: Some((100, 500, false, state)),
                ..EdgeLog::default()
            };
            let events = vec![ev(
                &s,
                rst_at,
                Direction::In,
                false,
                78,
                0,
                flag::RST,
                0,
                &[],
            )];
            let out = outcome(&s, events, log);
            spoilers(&s, &out, 0)
                .iter()
                .any(|(r, _)| *r == "time-wait-assassination")
        };
        assert!(spoiled(TcpState::TimeWait, 200));
        assert!(!spoiled(TcpState::TimeWait, 50));
        assert!(!spoiled(TcpState::Closed, 200));
    }

    /// Each segment as sent and as delivered, at one instant.
    fn at_both_ends(segs: &[Segment]) -> Vec<Segment> {
        let both = |(at, d, _, dropped, t): &Segment| {
            [true, false].map(|sent| (*at, *d, sent, *dropped, t.clone()))
        };
        segs.iter().flat_map(both).collect()
    }

    #[test]
    fn an_ack_under_way_when_the_probe_came_refuses_nothing() {
        // 300005974522 (smol>ours): the peer opens its window, then takes the
        // probe's octet; its older ACK comes first.
        let s = plain();
        let (us, peer) = (s.conns[0].subject_port, s.conns[0].peer_port);
        let (out, inn) = (Direction::Out, Direction::In);
        let seg = |at, d, sent, seq, ack, window, len| -> Segment {
            let mut e = ev(&s, at, d, sent, seq, ack, flag::ACK, len, &[]);
            let (t, _) = super::super::edge::tcp_at(&e.frame).unwrap();
            let window: u16 = window;
            super::super::edge::patch(&mut e.frame, t, t + 16, t + 14, &window.to_be_bytes());
            let out = outcome(&s, vec![e], EdgeLog::default());
            segments(&out).remove(0)
        };
        let found = |opened_at: i64, came: bool| {
            let mut segs = vec![
                seg(0, inn, true, 7, 321, 0, 0),
                seg(100, inn, false, 7, 321, 0, 0),
                seg(1_000, out, true, 321, 7, 500, 1),
                seg(1_129, out, false, 321, 7, 500, 1),
                seg(opened_at, inn, true, 7, 321, 64, 0),
                seg(opened_at + 129, inn, false, 7, 321, 64, 0),
                seg(2_000, out, true, 322, 7, 500, 63),
            ];
            if !came {
                segs.remove(3);
            }
            segs.sort_by_key(|x| x.0);
            let found = refused_probe(&segs, (us, peer), out, "conn 0", &|_| None);
            found.iter().map(|f| f.rule).collect::<Vec<_>>()
        };
        assert_eq!(found(1_032, true), Vec::<&str>::new());
        assert_eq!(found(1_200, false), Vec::<&str>::new(), "it never came");
        // Control: sent after the octet came, it refuses the octet.
        assert_eq!(found(1_200, true), ["hole-after-refused-probe"]);
        // An ACK of the first probe does not refuse the second, still under
        // way when it comes; an ACK of the second does.
        let twice = |second_came: bool| {
            let mut segs = vec![
                seg(0, inn, false, 7, 321, 0, 0),
                seg(1_000, out, true, 321, 7, 500, 1),
                seg(1_100, out, false, 321, 7, 500, 1),
                seg(1_101, inn, true, 7, 321, 64, 0),
                seg(1_150, out, true, 321, 7, 500, 1),
                seg(1_201, inn, false, 7, 321, 64, 0),
            ];
            if second_came {
                segs.push(seg(1_250, out, false, 321, 7, 500, 1));
                segs.push(seg(1_251, inn, true, 7, 321, 65, 0));
                segs.push(seg(1_351, inn, false, 7, 321, 65, 0));
            }
            segs.push(seg(1_400, out, true, 322, 7, 500, 63));
            refused_probe(&segs, (us, peer), out, "conn 0", &|_| None).len()
        };
        assert_eq!((twice(false), twice(true)), (0, 1));
        // 267 (formal>ours): every probe is lost, the window opens, and the
        // text goes at once, but is lost; the next ACK refuses no probe.
        let texted = |at: i64| {
            let mut segs = vec![
                seg(0, inn, false, 7, 321, 0, 0),
                seg(1_000, out, true, 321, 7, 500, 1),
                seg(1_100, out, false, 321, 7, 500, 1),
                seg(2_000, inn, true, 7, 321, 336, 0),
                seg(at, out, true, 321, 7, 500, 336),
                seg(3_000, inn, false, 7, 321, 336, 0),
                seg(3_000_000, out, true, 321, 7, 500, 1440),
            ];
            segs.sort_by_key(|x| x.0);
            refused_probe(&segs, (us, peer), out, "conn 0", &|_| None).len()
        };
        assert_eq!(texted(2_500), 0);
        // Control: the first text goes 3 s after the window opened.
        assert_eq!(texted(3_500_000), 1);
    }

    #[test]
    fn a_refused_window_probe_is_not_in_the_window() {
        // Seeds 300005518471, 300005520387 and 300005519134 (ours>linux).
        let (us, peer) = (1000, 2000);
        let seg = |at: i64, d: Direction, sent, seq, ack, window, len: usize| -> Segment {
            let (sport, dport) = if d == Direction::Out {
                (us, peer)
            } else {
                (peer, us)
            };
            let t = Tcp {
                sport,
                dport,
                seq,
                ack,
                flags: flag::ACK,
                window,
                options: wire::TcpOptions::default(),
                options_len: 0,
                payload: vec![0; len],
                checksum_ok: true,
            };
            (at, d, sent, false, t)
        };
        let (out, inn) = (Direction::Out, Direction::In);
        let found = |after: Vec<Segment>| {
            let mut segs = vec![
                seg(0, inn, false, 7, 100, 0, 0),
                // The window holds the peer's text up to 2000 below.
                seg(1_000_000, out, true, 100, 7, 2_500, 1),
            ];
            segs.extend(after);
            refused_probe(&at_both_ends(&segs), (us, peer), out, "conn 0", &|_| None)
                .into_iter()
                .map(|f| f.rule)
                .collect::<Vec<_>>()
        };
        let opened = || seg(1_010_000, inn, false, 7, 100, 1444, 0);
        let closed = || seg(1_010_000, inn, false, 7, 100, 0, 0);
        let late = seg(2_100_000, out, true, 100, 7, 500, 1444);
        assert_eq!(found(vec![opened(), late]), ["window-unused-after-probe"]);
        let soon = seg(1_210_000, out, true, 100, 7, 500, 1444);
        assert_eq!(found(vec![opened(), soon]), Vec::<&str>::new());
        let hole = seg(1_011_000, out, true, 101, 7, 500, 1443);
        assert_eq!(found(vec![opened(), hole]), ["hole-after-refused-probe"]);
        let past = seg(1_020_000, out, true, 101, 456, 500, 0);
        assert_eq!(found(vec![closed(), past]), ["ack-past-closed-window"]);
        let within = seg(1_020_000, out, true, 100, 456, 500, 0);
        assert_eq!(found(vec![closed(), within]), Vec::<&str>::new());
        // Seed 300005868149 (ours>ours): the window opened to 272, then a
        // retransmission sent before that update came with window 0. Its
        // SEG.SEQ is below SND.WL1, so it updates nothing (RFC 9293
        // 3.10.7.4): the window is still 272 and the ACK is in it.
        let update = seg(1_070_000, inn, false, 2000, 100, 272, 0);
        let older = seg(1_070_050, inn, false, 600, 100, 0, 1400);
        let in_open = seg(1_070_050, out, true, 101, 2000, 500, 0);
        assert_eq!(
            found(vec![closed(), update, older, in_open]),
            Vec::<&str>::new()
        );
        // Control: the peer took the octet.
        let took = seg(1_010_000, inn, false, 7, 101, 0, 0);
        let next = seg(1_020_000, out, true, 101, 456, 500, 0);
        assert_eq!(found(vec![took, next]), Vec::<&str>::new());
    }

    #[test]
    fn a_window_in_a_segment_the_sender_drops_does_not_close_it() {
        // 300017419339, connection 3: the peer's FIN opens the window to
        // 524, then its older refusal comes, below RCV.NXT. 300017545905,
        // connection 5: the same by a TSval before TS.Recent.
        let (us, peer) = (1000, 2000);
        let (out, inn) = (Direction::Out, Direction::In);
        let seg = |d: Direction, (seq, ack), window, flags, len, stamps| -> Segment {
            let (sport, dport) = if d == out { (us, peer) } else { (peer, us) };
            let t = Tcp {
                sport,
                dport,
                seq,
                ack,
                flags,
                window,
                options: wire::TcpOptions {
                    timestamps: stamps,
                    ..wire::TcpOptions::default()
                },
                options_len: 0,
                payload: vec![0; len],
                checksum_ok: true,
            };
            (0, d, d == out, false, t)
        };
        let (ack, fin) = (flag::ACK, flag::ACK | flag::FIN);
        // The update that opens the window, the sender's answer to it, and
        // the refusal that comes after both.
        let found = |update_flags,
                     answer: (u32, Option<(u32, u32)>),
                     late: Option<(u32, u32)>,
                     answered: bool| {
            let update = late.map(|(val, echo)| (val + 19, echo));
            let mut segs = vec![
                seg(inn, (7, 100), 0, ack, 0, late),
                seg(out, (100, 7), 500, ack, 1, late.map(|(val, _)| (31, val))),
                seg(inn, (7, 100), 524, update_flags, 0, update),
            ];
            if answered {
                segs.push(seg(out, (101, answer.0), 500, ack, 0, answer.1));
            }
            segs.extend([
                seg(inn, (7, 100), 0, ack, 0, late),
                seg(out, (101, answer.0), 500, ack, 0, answer.1),
            ]);
            refused_probe(&at_both_ends(&segs), (us, peer), out, "conn 0", &|_| None)
                .into_iter()
                .map(|f| f.rule)
                .collect::<Vec<_>>()
        };
        let old = Some((60, 30));
        assert_eq!(found(fin, (8, None), None, true), Vec::<&str>::new());
        for answered in [false, true] {
            assert_eq!(
                found(ack, (7, Some((32, 79))), old, answered),
                Vec::<&str>::new()
            );
        }
        // Controls: a refusal at RCV.NXT, and one with TSval TS.Recent,
        // close the window, and the sender sends past it.
        assert_eq!(
            found(ack, (7, None), None, true),
            ["ack-past-closed-window"]
        );
        assert_eq!(
            found(ack, (7, Some((32, 60))), old, true),
            ["ack-past-closed-window"]
        );
    }

    #[test]
    fn a_window_in_a_segment_past_the_offered_window_does_not_open_it() {
        // 300019703240, connection 17: after the refusal comes an ACK with
        // an open window, from past the window the sender offered. The next
        // open window, in the window, comes 2 s later and is used at once.
        let (us, peer) = (1000, 2000);
        let (out, inn) = (Direction::Out, Direction::In);
        let seg = |at: i64, d: Direction, (seq, ack), window, flags, len, wscale| -> Segment {
            let (sport, dport) = if d == out { (us, peer) } else { (peer, us) };
            let t = Tcp {
                sport,
                dport,
                seq,
                ack,
                flags,
                window,
                options: wire::TcpOptions {
                    wscale,
                    ..wire::TcpOptions::default()
                },
                options_len: 0,
                payload: vec![0; len],
                checksum_ok: true,
            };
            (at, d, d == out, false, t)
        };
        // The sender offers 500 octets from 7, times two if `scales` are
        // agreed; the peer closes the window again at `shut`, and its first
        // open window stands at `from`.
        let shut_at = |shut: u32, scales: [Option<u8>; 2], from: u32| {
            let segs = [
                seg(0, out, (99, 0), 500, flag::SYN, 0, scales[0]),
                seg(0, inn, (6, 100), 0, flag::SYN | flag::ACK, 0, scales[1]),
                seg(0, out, (100, 7), 500, flag::ACK, 0, None),
                seg(0, inn, (7, 100), 0, flag::ACK, 0, None),
                seg(1_000_000, out, (100, 7), 500, flag::ACK, 1, None),
                seg(1_010_000, inn, (7, 100), 0, flag::ACK, 0, None),
                seg(1_015_000, inn, (shut, 100), 0, flag::ACK, 0, None),
                seg(1_020_000, inn, (from, 100), 1444, flag::ACK, 0, None),
                seg(3_000_000, inn, (7, 100), 1444, flag::ACK, 0, None),
                seg(3_000_100, out, (100, 7), 500, flag::ACK, 500, None),
            ];
            refused_probe(&at_both_ends(&segs), (us, peer), out, "conn 0", &|_| None)
                .into_iter()
                .map(|f| f.rule)
                .collect::<Vec<_>>()
        };
        let found = |scales, from| shut_at(7, scales, from);
        assert_eq!(found([None; 2], 600), Vec::<&str>::new());
        assert_eq!(found([None; 2], 507), Vec::<&str>::new());
        assert_eq!(found([Some(1), Some(0)], 1007), Vec::<&str>::new());
        // Controls: an ACK in the window opens it, and 2 s is too long.
        let late = ["window-unused-after-probe"];
        assert_eq!(found([None; 2], 506), late);
        assert_eq!(found([Some(1), Some(0)], 1006), late);
        assert_eq!(found([Some(1), None], 506), late);
        assert_eq!(found([Some(1), None], 507), Vec::<&str>::new());
        // 300020199550, connection 8: an empty segment at the right edge.
        // Fictionet and Linux take it (rfc/tcp/DEVIATIONS.md), so the open
        // window that comes from below it is older than SND.WL1.
        assert_eq!(shut_at(507, [None; 2], 7), Vec::<&str>::new());
        assert_eq!(shut_at(508, [None; 2], 7), late);
    }

    #[test]
    fn an_empty_window_probe_below_snd_una_is_judged_like_the_octet() {
        // The probe Linux sends (tcp_xmit_probe_skb) and way c's: an empty
        // segment at SND.UNA - 1 while the window is 0. The peer's ACK of
        // SND.UNA answers it; no octet is outstanding.
        let (us, peer) = (1000, 2000);
        let seg = |at: i64, d: Direction, sent, seq, ack, window, len: usize| -> Segment {
            let (sport, dport) = if d == Direction::Out {
                (us, peer)
            } else {
                (peer, us)
            };
            let t = Tcp {
                sport,
                dport,
                seq,
                ack,
                flags: flag::ACK,
                window,
                options: wire::TcpOptions::default(),
                options_len: 0,
                payload: vec![0; len],
                checksum_ok: true,
            };
            (at, d, sent, false, t)
        };
        let (out, inn) = (Direction::Out, Direction::In);
        let found = |before: Vec<Segment>, after: Vec<Segment>| {
            let mut segs = before;
            segs.extend(after);
            refused_probe(&at_both_ends(&segs), (us, peer), out, "conn 0", &|_| None)
                .into_iter()
                .map(|f| f.rule)
                .collect::<Vec<_>>()
        };
        let probed = || {
            vec![
                seg(0, inn, false, 7, 100, 0, 0),
                seg(1_000_000, out, true, 99, 7, 500, 0),
            ]
        };
        let opened = || seg(1_010_000, inn, false, 7, 100, 1444, 0);
        let closed = || seg(1_010_000, inn, false, 7, 100, 0, 0);
        let late = seg(2_100_000, out, true, 100, 7, 500, 1444);
        assert_eq!(
            found(probed(), vec![opened(), late]),
            ["window-unused-after-probe"]
        );
        let soon = seg(1_210_000, out, true, 100, 7, 500, 1444);
        assert_eq!(found(probed(), vec![opened(), soon]), Vec::<&str>::new());
        let hole = seg(1_011_000, out, true, 101, 7, 500, 1443);
        assert_eq!(
            found(probed(), vec![opened(), hole]),
            ["hole-after-refused-probe"]
        );
        let past = seg(1_020_000, out, true, 101, 456, 500, 0);
        assert_eq!(
            found(probed(), vec![closed(), past]),
            ["ack-past-closed-window"]
        );
        let within = seg(1_020_000, out, true, 100, 456, 500, 0);
        assert_eq!(found(probed(), vec![closed(), within]), Vec::<&str>::new());
        // Seed 300005860001 (ours>ours): an ACK of data never sent, with an
        // open window, is dropped; the refusal after it still counts.
        let bogus = seg(1_005_000, inn, false, 7, 100_100, 1024, 0);
        let past = seg(1_020_000, out, true, 101, 456, 500, 0);
        assert_eq!(
            found(probed(), vec![bogus, closed(), past]),
            ["ack-past-closed-window"]
        );
        // Control: with the window open the segment at SND.UNA - 1 probes
        // nothing (a keep-alive), so text from SND.UNA + 1 is not judged here.
        let open = vec![
            seg(0, inn, false, 7, 100, 500, 0),
            seg(1_000_000, out, true, 99, 7, 500, 0),
        ];
        let skip = seg(1_011_000, out, true, 101, 7, 500, 100);
        assert_eq!(found(open, vec![opened(), skip]), Vec::<&str>::new());
    }

    /// A window probe refused at 1 s, then `after`, each segment (when,
    /// direction, SEG.SEQ, SEG.ACK, window, octets), and text at 3 s.
    fn window_probed(
        s: &Scenario,
        after: &[(i64, Direction, u32, u32, u16, usize)],
    ) -> Vec<crate::monitor::Event> {
        let (out, inn) = (Direction::Out, Direction::In);
        let mut segs = vec![(0, inn, 7, 100, 0, 0), (1_000_000, out, 99, 7, 500, 0)];
        segs.extend(after);
        segs.push((3_000_000, out, 100, 7, 500, 50));
        let event = |(at, d, seq, ack, window, len): (i64, _, _, _, u16, _), sent| {
            let mut e = ev(s, at, d, sent, seq, ack, flag::ACK, len, &[]);
            let (t, _) = super::super::edge::tcp_at(&e.frame).unwrap();
            super::super::edge::patch(&mut e.frame, t, t + 16, t + 14, &window.to_be_bytes());
            e
        };
        segs.into_iter()
            .flat_map(|x| [event(x, true), event(x, false)])
            .collect()
    }

    #[test]
    fn an_old_copy_after_the_hole_was_filled_opens_no_window() {
        // 300019853270 (ours>smol): the peer sends all its text again, and
        // the copies after the one that fills the hole are below RCV.NXT.
        let s = plain();
        let found = |fill: Option<(i64, Direction, u32, u32, u16, usize)>| {
            let mut after = vec![(1_001_000, Direction::In, 107, 100, 0, 100)];
            after.extend(fill);
            after.push((1_002_000, Direction::In, 107, 100, 500, 100));
            let out = outcome(&s, window_probed(&s, &after), EdgeLog::default());
            rules(&s, &out).contains(&"window-unused-after-probe")
        };
        assert!(!found(Some((1_002_000, Direction::In, 7, 100, 500, 100))));
        // One octet of the hole is still missing: the copy is read.
        assert!(found(Some((1_002_000, Direction::In, 7, 100, 500, 99))));
        assert!(found(None));
    }

    #[test]
    fn a_segment_in_overlapping_fragments_opens_no_window() {
        // 300019784050 (ours>ours): our stack discards the datagram whole
        // (RFC 5722 4; for IPv4 rfc/ip/DEVIATIONS.md).
        let s = plain();
        let open = (1_002_000, Direction::In, 7, 100, 500, 100);
        let found = |after: &[_], overlap4| {
            let log = EdgeLog {
                overlap4,
                ..EdgeLog::default()
            };
            let out = outcome(&s, window_probed(&s, after), log);
            rules(&s, &out).contains(&"window-unused-after-probe")
        };
        let carried = vec![(1_002_000, 7, 107)];
        assert!(!found(&[open], carried.clone()));
        assert!(found(&[open], Vec::new()));
        // A second copy, whole, is read.
        assert!(found(&[open, open], carried));
    }

    #[test]
    fn segments_lost_once_each_to_overlaps_keep_the_timeout_long() {
        // 1100300001747 (ours>ours): every second fragmented segment is
        // dropped whole, none gives a round trip, and the run ends first.
        let spoiled = |elapsed: i64, carry: super::super::plan::Carry| {
            let mut s = plain();
            s.conns[0].extra.carry = Some(super::super::plan::Carried { carry, every: 2 });
            let data =
                |at: i64, seq: u32| ev(&s, at, Direction::In, true, seq, 10, flag::ACK, 100, &[]);
            let events = vec![data(1, 78), data(60_000_000, 178), data(90_000_000, 178)];
            let mut out = outcome(&s, events, EdgeLog::default());
            out.elapsed = elapsed;
            spoilers(&s, &out, 0)
                .iter()
                .any(|(r, _)| *r == "losses-back-off")
        };
        let overlap = super::super::plan::Carry::Overlap(256, false);
        assert!(spoiled(180_000_000, overlap));
        assert!(!spoiled(310_000_000, overlap), "nothing new for 250 s");
        assert!(!spoiled(
            180_000_000,
            super::super::plan::Carry::RouterAlert
        ));
    }

    #[test]
    fn data_its_timer_sends_again_and_that_arrives_still_moves() {
        // 1100200004187 (ours>gvisor): its timer, at 120 s, sends again what
        // was lost, and each comes and is acknowledged.
        let s = plain();
        let ack = |at: i64, n: u32| ev(&s, at, Direction::Out, true, 10, n, flag::ACK, 100, &[]);
        let mut out = outcome(
            &s,
            vec![ack(1, 78), ack(129_000_000, 178), ack(249_000_000, 278)],
            EdgeLog::default(),
        );
        out.elapsed = 314_000_000;
        assert!(still_growing(&out, &s.conns[0]));
        out.elapsed = 500_000_000;
        assert!(!still_growing(&out, &s.conns[0]));
    }

    #[test]
    fn a_connection_with_nothing_owed_either_way_is_at_rest_and_hangs() {
        // 1451800000788 with the FIN's bit left out of ours' segments: the
        // last octets are acknowledged at 0.6 s, the empty segment goes six
        // times more, and Linux waits in read. It was called slow.
        let s = plain();
        let run = |peer_ack: u32, elapsed: i64, acks_come: bool| {
            let (fwd, back) = (Direction::Out, Direction::In);
            let mut events = vec![
                ev(&s, 1, fwd, true, 10, 0, flag::SYN, 0, &[]),
                ev(&s, 2, back, true, 70, 11, flag::SYN | flag::ACK, 0, &[]),
                ev(&s, 3, back, false, 70, 11, flag::SYN | flag::ACK, 0, &[]),
                ev(&s, 4, fwd, true, 11, 71, flag::ACK, 100, &[]),
                ev(&s, 5, fwd, false, 11, 71, flag::ACK, 100, &[]),
                ev(&s, 6, back, true, 71, peer_ack, flag::ACK, 0, &[]),
            ];
            if acks_come {
                events.push(ev(&s, 7, back, false, 71, peer_ack, flag::ACK, 0, &[]));
            }
            for at in [4_000_000, 8_000_000, 17_000_000] {
                events.push(ev(&s, at, fwd, true, 111, 71, flag::ACK, 0, &[]));
            }
            let mut out = outcome(&s, events, EdgeLog::default());
            out.elapsed = elapsed;
            assert!(still_growing(&out, &s.conns[0]));
            at_rest(&out, &s.conns[0])
        };
        assert!(run(111, 25_000_000, true));
        assert!(
            !run(111, 4_000_000, true),
            "control: at the limit soon after"
        );
        assert!(
            !run(61, 25_000_000, true),
            "control: octets not acknowledged"
        );
        assert!(!run(111, 25_000_000, false), "control: the ACK was lost");
    }

    #[test]
    fn a_zero_window_probe_of_an_octet_sent_before_is_not_moving_data() {
        // 1414500000411 (gvisor>gvisor): the peer's window stayed 0 from 16 s;
        // the probes of one octet, the same each time, went on to the limit.
        let s = plain();
        let data = |at: i64, seq: u32, len: usize| {
            ev(&s, at, Direction::Out, true, seq, 1, flag::ACK, len, &[])
        };
        let mut out = outcome(
            &s,
            vec![
                data(1, 10, 100),
                data(54_000_000, 110, 1),
                data(328_000_000, 110, 1),
            ],
            EdgeLog::default(),
        );
        out.elapsed = 332_000_000;
        assert!(!moving(&out, &s, 0));
        out.events.push(data(329_000_000, 111, 5));
        assert!(moving(&out, &s, 0), "control: new octets");
    }

    #[test]
    fn a_listener_back_in_listen_after_a_lost_cookie_ack_is_no_hang() {
        // 1408947 (Linux batch, ours>ours): the peer's SYN got a SYN cookie
        // while the one socket was in SYN-RECEIVED with a flood SYN, its ACK
        // was lost, and the listener stays in LISTEN while the peer, a sink,
        // waits in ESTABLISHED (RFC 4987 3.6: the cookie keeps no state).
        let mut s = plain();
        s.conns[0].open = Open::SubjectListens;
        s.conns[0].peer_at = s.conns[0].open_at + 5000;
        s.conns[0].extra.syn_flood = Some(super::super::plan::SynFlood {
            count: 2,
            lead_us: 100,
        });
        let mut out = outcome(&s, Vec::new(), EdgeLog::default());
        out.subject[0].states = vec![
            (0, TcpState::Listen),
            (1, TcpState::SynReceived),
            (2, TcpState::Listen),
        ];
        out.peer_ended[0] = false;
        let found = rules(&s, &out);
        assert!(!found.contains(&"hang"), "{found:?}");
    }

    #[test]
    fn a_listener_a_forged_reset_put_back_in_listen_waits_for_a_silent_peer() {
        // 300002706241: a forged RST at RCV.NXT ends the half-open row ("If
        // this connection was initiated with a passive OPEN ... return this
        // connection to the LISTEN state", RFC 9293 3.10.7.4), and the peer,
        // a sink whose ACK of the SYN,ACK was lost, has nothing to send.
        let mut s = plain();
        s.conns[0].open = Open::SubjectListens;
        s.conns[0].peer_at = s.conns[0].open_at + 5000;
        // So does a forged SYN in the window (fourth check; 1410300015637).
        let hang = |dropped: bool, forge: Forge| {
            let ack = crate::monitor::Event {
                dropped,
                ..ev(&s, 4000, Direction::In, true, 11, 78, flag::ACK, 100, &[])
            };
            let mut out = outcome(&s, vec![ack], EdgeLog::default());
            out.subject[0].states = vec![
                (0, TcpState::Listen),
                (1, TcpState::SynReceived),
                (5000, TcpState::Listen),
            ];
            out.peer_ended[0] = false;
            out.injected = vec![Injected {
                at: 5000,
                net: Net::Forge(0, Direction::In, forge),
                receiver_synchronized: false,
                replay_flags: None,
                in_window: true,
            }];
            rules(&s, &out).contains(&"hang")
        };
        for forge in [Forge::RstExact, Forge::Syn] {
            assert!(!hang(true, forge), "{forge:?}");
            assert!(hang(false, forge), "control: LISTEN owes that ACK a reset");
        }
    }

    #[test]
    fn a_port_unreachable_the_link_replaced_while_resolving_is_not_owed() {
        // 1414000029266 (ours>ours): a datagram to a closed port came at
        // 103 us, before ARP was answered; its ICMP error waited, and the
        // 23 frames that went when the address came were SYNs of later
        // connections (RFC 4861 7.2.2, RFC 1122 2.3.2.2).
        let owed = |conn_open: i64| {
            let mut s = plain();
            s.conns[0].open_at = conn_open;
            s.udp = vec![UdpItem {
                at: 103,
                udp: inbound(To::Own, false, None),
            }];
            let mut out = outcome(
                &s,
                vec![ev(
                    &s,
                    46_175,
                    Direction::Out,
                    true,
                    5,
                    0,
                    flag::SYN,
                    0,
                    &[],
                )],
                EdgeLog::default(),
            );
            out.udp = vec![super::super::world::UdpSide::default()];
            out.elapsed = 428_330_000;
            rules(&s, &out).contains(&"port-unreachable")
        };
        assert!(!owed(200));
        assert!(owed(50), "control: an older frame kept, the error lost");
    }

    #[test]
    fn a_datagram_the_link_replaced_while_resolving_is_not_delivered() {
        // 1414000022845 (ours>smol): one octet made at 187 us, before ARP
        // was answered; the link kept the 23 newest frames of 51, SYNs of
        // later connections, and the datagram was not among them (RFC 1122
        // 2.3.2.2 keeps "at least one (the latest)").
        let sent = |conn_open: i64| {
            let mut s = plain();
            s.conns[0].open_at = conn_open;
            s.udp = vec![UdpItem {
                at: 187,
                udp: Udp::Outbound {
                    open: true,
                    size: 1,
                    v6: false,
                },
            }];
            let mut out = outcome(
                &s,
                vec![ev(
                    &s,
                    32_571,
                    Direction::Out,
                    true,
                    5,
                    0,
                    flag::SYN,
                    0,
                    &[],
                )],
                EdgeLog::default(),
            );
            out.udp = vec![super::super::world::UdpSide::default()];
            out.elapsed = 304_857_647;
            rules(&s, &out).contains(&"udp-sent-delivery")
        };
        assert!(!sent(200));
        assert!(sent(100), "control: an older frame kept, the datagram lost");
    }

    #[test]
    fn a_side_that_r2_closed_after_the_link_lost_every_copy_leaves_the_peer_waiting() {
        // 1414000023086 (ours>ours): the link lost each copy of 128 octets
        // from 1.5 s to 124 s, R2 (180 s, RFC 9293 3.8.3 (b): at least
        // 100 s) closed the side in LAST-ACK with no reset (as Linux's
        // tcp_write_err), and the peer waits in FIN-WAIT-2, which has no
        // timer (3.6).
        let s = plain();
        let hang = |last_dropped: bool, closed: i64| {
            let copy = |at: i64, dropped: bool| crate::monitor::Event {
                dropped,
                ..ev(&s, at, Direction::Out, true, 10, 1, flag::ACK, 128, &[])
            };
            let events = vec![
                copy(1_469_045, true),
                copy(64_469_000, true),
                ev(
                    &s,
                    74_999_000,
                    Direction::In,
                    true,
                    1,
                    10,
                    flag::ACK | flag::FIN,
                    0,
                    &[],
                ),
                ev(
                    &s,
                    74_999_261,
                    Direction::In,
                    false,
                    1,
                    10,
                    flag::ACK | flag::FIN,
                    0,
                    &[],
                ),
                copy(124_469_000, last_dropped),
                ev(
                    &s,
                    160_816_438,
                    Direction::Out,
                    true,
                    138,
                    2,
                    flag::ACK | flag::FIN,
                    0,
                    &[],
                ),
                ev(
                    &s,
                    160_816_699,
                    Direction::In,
                    true,
                    2,
                    10,
                    flag::ACK,
                    0,
                    &[],
                ),
            ];
            let mut out = outcome(&s, events, EdgeLog::default());
            out.subject[0].states = vec![
                (10, TcpState::Established),
                (74_999_261, TcpState::CloseWait),
                (160_816_699, TcpState::LastAck),
                (closed, TcpState::Closed),
            ];
            out.subject[0].done_at = Some(closed);
            out.peer_ended[0] = false;
            out.elapsed = 460_816_438;
            rules(&s, &out).contains(&"hang")
        };
        assert!(!hang(true, 184_469_000));
        assert!(hang(false, 184_469_000), "control: a copy came");
        assert!(hang(true, 99_000_000), "control: closed before 100 s");
    }

    #[test]
    fn a_side_that_r2_closed_after_the_link_lost_the_only_answer_leaves_the_peer_waiting() {
        // 300017445312 (ours>smol): the second copy came, its ACK was lost,
        // and so was every later copy, up to 123 s; R2 closed the side at
        // 183 s and the peer waits for ever.
        let s = plain();
        let hang = |answer: Option<bool>, answer_comes: bool, closed: i64| {
            let copy = |at: i64, dropped: bool| crate::monitor::Event {
                dropped,
                ..ev(&s, at, Direction::Out, true, 10, 1, flag::ACK, 128, &[])
            };
            let ack = |at: i64, sent: bool, n: u32| {
                ev(&s, at, Direction::In, sent, 1, n, flag::ACK, 0, &[])
            };
            let mut events = vec![ack(500, false, 10), copy(911, true), copy(995, false)];
            if let Some(dropped) = answer {
                events.push(crate::monitor::Event {
                    dropped,
                    ..ack(1_100, true, 138)
                });
            }
            if answer_comes {
                events.push(ack(1_200, false, 138));
            }
            events.extend([copy(1_001_000, true), copy(123_001_000, true)]);
            let mut out = outcome(&s, events, EdgeLog::default());
            out.subject[0].states = vec![(10, TcpState::Established), (closed, TcpState::Closed)];
            out.subject[0].done_at = Some(closed);
            out.peer_ended[0] = false;
            out.elapsed = 460_816_438;
            rules(&s, &out).contains(&"hang")
        };
        assert!(!hang(Some(true), false, 183_001_000));
        assert!(
            hang(Some(true), false, 99_000_000),
            "control: closed before 100 s"
        );
        assert!(
            hang(None, false, 183_001_000),
            "control: the peer did not answer the copy"
        );
        assert!(
            hang(Some(false), true, 183_001_000),
            "control: the ACK came back"
        );
    }

    #[test]
    fn a_syn_the_link_replaced_while_resolving_ends_by_the_user_timeout() {
        // 1414000034042 (ours>ours): 26 SYNs waited for one ARP answer, the
        // link kept the 23 newest (RFC 4861 7.2.2: "the new arrival SHOULD
        // replace the oldest entry"), and the oldest's user timeout of
        // 512 ms ended it at its retransmission, at 1 s.
        let never = |timeout: Option<u64>, other_open: i64| {
            let mut s = plain();
            s.conns[0].open_at = 6118;
            s.conns[0].tcp.timeout_ms = timeout;
            let mut other = s.conns[0].clone();
            other.subject_port += 2;
            other.peer_port += 2;
            other.open_at = other_open;
            other.tcp.timeout_ms = None;
            s.conns.push(other);
            let mut swapped = s.clone();
            swapped.conns.swap(0, 1);
            let events = vec![
                ev(
                    &swapped,
                    9080,
                    Direction::Out,
                    true,
                    5,
                    0,
                    flag::SYN,
                    0,
                    &[],
                ),
                ev(&s, 1_006_000, Direction::Out, true, 7, 0, flag::SYN, 0, &[]),
            ];
            let mut out = outcome(&s, events, EdgeLog::default());
            out.subject[0].states = vec![(6118, TcpState::SynSent), (1_007_000, TcpState::Closed)];
            out.subject[0].done_at = Some(41_398_291);
            rules(&s, &out).contains(&"no-connection")
        };
        assert!(!never(Some(512), 6120));
        assert!(never(None, 6120), "control: no user timeout");
        assert!(
            never(Some(512), 6000),
            "control: an older SYN kept, a newer one lost"
        );
    }

    #[test]
    fn a_peer_ack_outside_the_window_of_a_row_a_forged_syn_made_owes_no_reset() {
        // 1410600003307 (ours>linux 6.6): a forged SYN ended the half-open
        // row, a second made a new one (ISS 1000 on), and the peer's ACK of
        // the first SYN,ACK came with its SEQ before the new row's window: an
        // ACK is its answer (RFC 9293 3.10.7.4 first check), not a reset. The
        // new row gave up and the listener waits in LISTEN for a sink.
        let mut s = plain();
        s.conns[0].open = Open::SubjectListens;
        s.conns[0].peer_at = s.conns[0].open_at + 5000;
        let hang = |seq: u32, at: i64| {
            let syn_ack = ev(
                &s,
                3000,
                Direction::Out,
                true,
                1000,
                40_011,
                flag::SYN | flag::ACK,
                0,
                &[],
            );
            let ack = ev(&s, at, Direction::In, true, seq, 78, flag::ACK, 0, &[]);
            let mut out = outcome(&s, vec![syn_ack, ack], EdgeLog::default());
            out.subject[0].states = vec![
                (0, TcpState::Listen),
                (1, TcpState::SynReceived),
                (2000, TcpState::Listen),
                (3000, TcpState::SynReceived),
                (9000, TcpState::Listen),
            ];
            out.peer_ended[0] = false;
            out.injected = [2000, 3000]
                .map(|at| Injected {
                    at,
                    net: Net::Forge(0, Direction::In, Forge::Syn),
                    receiver_synchronized: false,
                    replay_flags: None,
                    in_window: true,
                })
                .to_vec();
            rules(&s, &out).contains(&"hang")
        };
        assert!(!hang(11, 4000));
        assert!(
            hang(40_011, 4000),
            "control: in the window, its ACK is checked"
        );
        assert!(hang(11, 10_000), "control: LISTEN owes that ACK a reset");
    }

    /// DST 1427800012123 (ours>linux, Linux 6.8.0 with MPTCP fallen back to
    /// TCP): a source peer acknowledged every octet and the FIN, then its
    /// application, reading to the end after its writes, read a few
    /// thousand octets and the end.
    #[test]
    fn a_source_that_reads_the_end_before_octets_it_acknowledged_is_at_fault() {
        let mut s = plain();
        let run = |s: &Scenario, rx: u64| {
            let o = |at, sent, seq, ack, flags, len| {
                ev(s, at, Direction::Out, sent, seq, ack, flags, len, &[])
            };
            let i = |at, seq, ack, flags| ev(s, at, Direction::In, true, seq, ack, flags, 0, &[]);
            let events = vec![
                o(0, true, 100, 0, flag::SYN, 0),
                i(1, 500, 101, flag::SYN | flag::ACK),
                o(2, true, 101, 501, flag::ACK, 0),
                o(3, true, 101, 501, flag::ACK, 1000),
                o(3, false, 101, 501, flag::ACK, 1000),
                i(4, 501, 1101, flag::ACK),
                o(5, true, 1101, 501, flag::FIN | flag::ACK, 0),
                o(6, false, 1101, 501, flag::FIN | flag::ACK, 0),
                i(7, 501, 1102, flag::FIN | flag::ACK),
            ];
            let mut out = outcome(s, events, EdgeLog::default());
            out.subject[0].tx = 1000;
            out.subject[0].fin = true;
            out.subject[0].done_at = Some(8);
            out.peer[0] = Some(crate::app::Report {
                rx,
                tx: 0,
                bad: None,
                err: "none".into(),
            });
            rules(s, &out).contains(&"acknowledged-not-read")
        };
        s.conns[0].peer.mode = Mode::Source(0);
        assert!(run(&s, 400));
        assert!(!run(&s, 1000), "control: every octet read");
        s.conns[0].peer.mode = Mode::Sink;
        assert!(run(&s, 400), "control: a sink");
    }

    #[test]
    fn a_listener_whose_owed_reset_the_link_dropped_may_wait() {
        // DST 1431800003775 (ours>linux 6.8): a forged SYN ended the half-open
        // row; the peer's ACK of the SYN,ACK came in LISTEN and drew
        // <SEQ=SEG.ACK><CTL=RST> (RFC 9293 3.10.7.2), which the link dropped.
        // The peer, a sink, sends nothing more, and a reset is not sent
        // again (Linux `tcp_v4_send_reset`).
        let mut s = plain();
        s.conns[0].open = Open::SubjectListens;
        s.conns[0].peer_at = s.conns[0].open_at + 5000;
        let hang = |reset: Option<(u32, u8, bool)>| {
            let mut events = vec![
                ev(
                    &s,
                    3000,
                    Direction::Out,
                    true,
                    1000,
                    40_011,
                    flag::SYN | flag::ACK,
                    0,
                    &[],
                ),
                ev(
                    &s,
                    10_000,
                    Direction::In,
                    true,
                    40_011,
                    1001,
                    flag::ACK,
                    0,
                    &[],
                ),
            ];
            if let Some((seq, flags, dropped)) = reset {
                let mut r = ev(&s, 10_500, Direction::Out, true, seq, 0, flags, 0, &[]);
                r.dropped = dropped;
                events.push(r);
            }
            let mut out = outcome(&s, events, EdgeLog::default());
            out.subject[0].states = vec![
                (0, TcpState::Listen),
                (1, TcpState::SynReceived),
                (5000, TcpState::Listen),
            ];
            out.peer_ended[0] = false;
            out.injected = vec![Injected {
                at: 5000,
                net: Net::Forge(0, Direction::In, Forge::Syn),
                receiver_synchronized: false,
                replay_flags: None,
                in_window: true,
            }];
            rules(&s, &out).contains(&"hang")
        };
        assert!(!hang(Some((1001, flag::RST, true))));
        assert!(hang(None), "control: no reset");
        assert!(
            hang(Some((1001, flag::RST, false))),
            "control: the reset came, and the peer did not end"
        );
        assert!(
            hang(Some((1000, flag::RST, true))),
            "control: not the reset that ACK owes"
        );
    }

    #[test]
    #[allow(clippy::too_many_lines, reason = "the wire of one wrapped connection")]
    fn data_past_two_to_the_32_never_acknowledged_is_a_wrap_stall() {
        let mut s = plain();
        s.conns[0].extra.wrap[0] = Some(super::super::plan::Wrap {
            seq_before: Some(100),
            ts_before: None,
        });
        let isn = 0u32.wrapping_sub(100);
        let log = EdgeLog {
            shift: [(Some(7), None), (None, None)],
            ..EdgeLog::default()
        };
        let a = flag::ACK;
        let mut events = vec![
            ev(&s, 0, Direction::Out, true, isn, 0, flag::SYN, 0, &[]),
            ev(
                &s,
                1,
                Direction::In,
                true,
                5,
                isn.wrapping_add(1),
                flag::SYN | a,
                0,
                &[],
            ),
            ev(
                &s,
                10,
                Direction::Out,
                true,
                isn.wrapping_add(1),
                6,
                a,
                50,
                &[],
            ),
            ev(
                &s,
                10,
                Direction::Out,
                true,
                isn.wrapping_add(51),
                6,
                a,
                150,
                &[],
            ),
            ev(
                &s,
                11,
                Direction::Out,
                false,
                isn.wrapping_add(51),
                6,
                a,
                150,
                &[],
            ),
            ev(
                &s,
                11,
                Direction::In,
                true,
                6,
                isn.wrapping_add(1),
                a,
                0,
                &[],
            ),
        ];
        // 10000576: the segments before 2^32 never arrived (refused by the
        // link), so nothing past it could be acknowledged.
        let found = rules(&s, &outcome(&s, events.clone(), log.clone()));
        assert!(!found.contains(&"seq-wrap-stall"), "{found:?}");
        events.insert(
            4,
            ev(
                &s,
                11,
                Direction::Out,
                false,
                isn.wrapping_add(1),
                6,
                a,
                50,
                &[],
            ),
        );
        let found = rules(&s, &outcome(&s, events.clone(), log.clone()));
        assert!(found.contains(&"seq-wrap-stall"), "{found:?}");
        // 1400000154540 (ours>smol): delivered with an ACK older than the
        // receiver's SND.UNA less its largest window, the text is discarded
        // (RFC 5961 5.2 MUST) and owed no ACK.
        let mut stale = events.clone();
        stale.insert(
            3,
            ev(
                &s,
                9,
                Direction::Out,
                false,
                isn.wrapping_add(1),
                70_006,
                a,
                0,
                &[],
            ),
        );
        stale.insert(
            3,
            ev(
                &s,
                8,
                Direction::In,
                true,
                68_606,
                isn.wrapping_add(1),
                a,
                1400,
                &[],
            ),
        );
        let found = rules(&s, &outcome(&s, stale.clone(), log.clone()));
        assert!(!found.contains(&"seq-wrap-stall"), "{found:?}");
        // 1410000075616 (smol>ours): the window scale another connection
        // agreed widens nothing of this one's.
        for (d, port) in [(Direction::In, 40_001), (Direction::Out, 40_001)] {
            stale.insert(0, scaled_syn(&s, d, port));
        }
        let found = rules(&s, &outcome(&s, stale, log.clone()));
        assert!(!found.contains(&"seq-wrap-stall"), "{found:?}");
        // 11007133 (gvisor>ours): a receiver offering a zero window owes
        // no ACK past it (RFC 9293 3.8.6).
        let mut closed = events.clone();
        let last = closed.len() - 1;
        let f = &mut closed[last].frame;
        let t = super::super::frames::ETH + 20;
        super::super::edge::patch(f, t, t + 16, t + 14, &[0, 0]);
        let found = rules(&s, &outcome(&s, closed, log.clone()));
        assert!(!found.contains(&"seq-wrap-stall"), "{found:?}");
        events.push(ev(
            &s,
            12,
            Direction::In,
            true,
            6,
            isn.wrapping_add(201),
            a,
            0,
            &[],
        ));
        let found = rules(&s, &outcome(&s, events, log));
        assert!(!found.contains(&"seq-wrap-stall"), "{found:?}");
    }

    #[test]
    fn an_ack_out_of_range_moves_no_bound_of_the_wrap_rules() {
        // RFC 5961 5.2: a segment whose ACK is below SND.UNA - MAX.SND.WND
        // or past SND.NXT is discarded, and its ACK and window with it
        // (300033001764: a forged one).
        let mut s = plain();
        s.conns[0].extra.wrap[0] = Some(super::super::plan::Wrap {
            seq_before: Some(100),
            ts_before: None,
        });
        let isn = 0u32.wrapping_sub(100);
        let log = EdgeLog {
            shift: [(Some(7), None), (None, None)],
            ..EdgeLog::default()
        };
        let (o, i, a) = (Direction::Out, Direction::In, flag::ACK);
        let first = isn.wrapping_add(1);
        // Every window is 60000, the forged segment's 65535. The receiver
        // sent up to 62000, and the text past 2^32 has the ACK `ack`.
        let stall = |ack: u32, forged: Option<u32>| {
            let mut events = vec![
                ev(&s, 0, o, true, isn, 0, flag::SYN, 0, &[]),
                ev(&s, 1, i, true, 5, first, flag::SYN | a, 0, &[]),
                ev(&s, 2, i, true, 61_000, first, a, 1000, &[]),
                ev(&s, 3, o, false, first, 62_000, a, 0, &[]),
            ];
            if let Some(ack) = forged {
                let mut event = ev(&s, 4, o, false, first, ack, a, 0, &[]);
                let tcp = super::super::frames::ETH + 20;
                super::super::edge::patch(&mut event.frame, tcp, tcp + 16, tcp + 14, &[0xff, 0xff]);
                events.push(event);
            }
            events.push(ev(&s, 5, o, false, first, ack, a, 200, &[]));
            events.push(ev(&s, 6, i, true, 62_000, first, a, 0, &[]));
            rules(&s, &outcome(&s, events, log.clone())).contains(&"seq-wrap-stall")
        };
        assert!(!stall(1999, Some(1998)), "too old, and the text too");
        assert!(stall(62_000, Some(1_000_000)), "past SND.NXT");
        assert!(!stall(1999, None), "control: the text alone");
        assert!(stall(1999, Some(2000)), "control: an ACK in range");
        assert!(stall(62_000, None), "control: the text alone");
    }

    #[test]
    fn text_past_the_fin_that_came_is_owed_no_ack_past_two_to_the_32() {
        // 300020000626 (ours>lwip): lwIP's FIN at 4294967280, 16 octets
        // below 2^32, then text five past it. The receiver takes the FIN,
        // acknowledges it and ignores the text (RFC 9293 3.10.7.4).
        let mut s = plain();
        s.conns[0].extra.wrap[1] = Some(super::super::plan::Wrap {
            seq_before: Some(38),
            ts_before: None,
        });
        let isn = 4_294_967_258u32;
        let log = EdgeLog {
            shift: [(None, None), (Some(7), None)],
            ..EdgeLog::default()
        };
        let (from, back, a) = (Direction::In, Direction::Out, flag::ACK);
        let stall = |fin: u8| {
            let mut events = vec![
                ev(&s, 0, back, true, 5, 0, flag::SYN, 0, &[]),
                ev(&s, 1, from, true, isn, 6, flag::SYN | a, 0, &[]),
                ev(&s, 2, back, true, 6, isn.wrapping_add(1), a, 0, &[]),
            ];
            for (at, seq, flags, len) in [
                (3, isn.wrapping_add(1), a | fin, 21),
                (5, isn.wrapping_add(22), a, 57),
            ] {
                events.push(ev(&s, at, from, true, seq, 6, flags, len, &[]));
                events.push(ev(&s, at + 1, from, false, seq, 6, flags, len, &[]));
            }
            events.push(ev(&s, 7, back, true, 6, isn.wrapping_add(23), a, 0, &[]));
            rules(&s, &outcome(&s, events, log.clone())).contains(&"seq-wrap-stall")
        };
        assert!(!stall(flag::FIN));
        assert!(
            stall(0),
            "control: no FIN came, and the text is owed an ACK"
        );
    }

    #[test]
    fn a_copy_with_a_wrapped_timestamp_is_owed_an_ack_as_the_first_was() {
        // 100494 (smol>formal): the text came before the timestamp wrapped
        // and again after it, and no ACK of it was ever sent.
        let mut s = plain();
        s.conns[0].extra.wrap[1] = Some(super::super::plan::Wrap {
            seq_before: None,
            ts_before: Some(256),
        });
        let log = EdgeLog {
            shift: [(None, None), (None, Some(7))],
            ..EdgeLog::default()
        };
        let base = 0u32.wrapping_sub(256);
        let (from, back, ack) = (Direction::In, Direction::Out, flag::ACK);
        let stall = |acked: u32| {
            let events = vec![
                ev_ts(&s, 0, from, true, 5, 0, flag::SYN, 0, (base, 0)),
                ev_ts(&s, 1, back, true, 900, 6, flag::SYN | ack, 0, (1, base)),
                ev_ts(&s, 2, from, false, 6, 901, ack, 100, (base + 1, 1)),
                ev_ts(&s, 3, back, true, 901, acked, ack, 0, (2, base)),
                ev_ts(&s, 4, from, true, 6, 901, ack, 100, (10, 1)),
                ev_ts(&s, 5, from, false, 6, 901, ack, 100, (10, 1)),
                ev_ts(&s, 6, back, true, 901, acked, ack, 0, (3, base)),
            ];
            rules(&s, &outcome(&s, events, log.clone())).contains(&"ts-wrap-stall")
        };
        assert!(stall(6));
        assert!(!stall(106), "control: acknowledged");
    }

    #[test]
    #[allow(clippy::too_many_lines, reason = "each case with its control")]
    fn text_the_receiver_may_leave_out_is_no_wrap_stall() {
        let mut s = plain();
        s.conns[0].extra.wrap[0] = Some(super::super::plan::Wrap {
            seq_before: Some(100),
            ts_before: None,
        });
        let isn = 0u32.wrapping_sub(100);
        let log = EdgeLog {
            shift: [(Some(7), None), (None, None)],
            ..EdgeLog::default()
        };
        let (o, i, a) = (Direction::Out, Direction::In, flag::ACK);
        let text = |at: i64, from: u32, len: usize, val: u32| {
            let seq = isn.wrapping_add(from);
            ev_ts(&s, at, o, false, seq, 6, a, len, (val, 1))
        };
        let answer = |at: i64, to: u32, echo: u32| {
            let ack = isn.wrapping_add(to);
            ev_ts(&s, at, i, true, 6, ack, a, 0, (1, echo))
        };
        let stall_in = |window: u16, rest: Vec<crate::monitor::Event>| {
            let syn = (flag::SYN, flag::SYN | a);
            let mut events = vec![
                ev_ts(&s, 0, o, true, isn, 0, syn.0, 0, (9, 0)),
                ev_ts(&s, 1, i, true, 5, isn.wrapping_add(1), syn.1, 0, (1, 9)),
            ];
            events.extend(rest);
            for event in events.iter_mut().filter(|e| e.direction == i) {
                let tcp = super::super::frames::ETH + 20;
                super::super::edge::patch(
                    &mut event.frame,
                    tcp,
                    tcp + 16,
                    tcp + 14,
                    &window.to_be_bytes(),
                );
            }
            rules(&s, &outcome(&s, events, log.clone())).contains(&"seq-wrap-stall")
        };
        let stall = |rest| stall_in(60_000, rest);
        // 816801 (ours>smol): the text at the gap comes after text with a
        // newer TSval (RFC 7323 5.3 R1 drops it).
        let overtaken = |val: u32| {
            stall(vec![
                text(10, 1, 50, 20),
                answer(10, 51, 20),
                text(11, 51, 150, val),
                answer(11, 51, 20),
            ])
        };
        assert!(!overtaken(19));
        assert!(overtaken(20), "control: as new as the last");
        assert!(overtaken(21), "control: newer");
        // 277128 (smol>smol): the text comes above a gap, and the text that
        // fills the gap is followed by no second copy.
        let filled = |again: bool| {
            let mut rest = vec![
                text(10, 51, 150, 20),
                answer(10, 1, 9),
                text(11, 1, 50, 20),
                answer(11, 51, 20),
            ];
            if again {
                rest.push(text(12, 51, 150, 21));
                rest.push(answer(12, 51, 20));
            }
            stall(rest)
        };
        assert!(!filled(false));
        assert!(filled(true), "control: it comes at RCV.NXT");
        // 106332 (against Formal-TCPIP): 2^32 is past the right edge.
        let offered = |window: u16| {
            stall_in(
                window,
                vec![
                    text(10, 1, 50, 20),
                    answer(10, 51, 20),
                    text(11, 51, 150, 20),
                    answer(11, 51, 20),
                ],
            )
        };
        assert!(!offered(40));
        assert!(offered(60), "control: 2^32 is inside the window");
    }

    #[test]
    fn a_closed_port_connect_crossed_by_a_forged_syn_may_synchronize() {
        // Round 12, 12502343 (ours>ours, stress): the stack under test's SYN
        // goes to a closed port; a forged SYN from that port reaches it
        // before the RST (a simultaneous open, RFC 9293 3.5); the RST (SEQ
        // 0) is outside the SYN-RECEIVED window and dropped, and a CLOSE
        // takes it to FIN-WAIT-1.
        let mut s = plain();
        s.conns[0].open = Open::ClosedPort;
        let mut out = outcome(&s, Vec::new(), EdgeLog::default());
        out.subject[0].states = vec![
            (0, TcpState::SynSent),
            (1_726, TcpState::SynReceived),
            (2_007, TcpState::FinWait1),
            (1_002_231, TcpState::Closed),
        ];
        assert!(rules(&s, &out).contains(&"closed-port-synchronized"));
        out.injected.push(Injected {
            at: 1_726,
            net: Net::Forge(0, Direction::In, Forge::Syn),
            receiver_synchronized: false,
            replay_flags: None,
            in_window: false,
        });
        let found = rules(&s, &out);
        assert!(!found.contains(&"closed-port-synchronized"), "{found:?}");
    }

    #[test]
    #[allow(clippy::too_many_lines, reason = "the wire of one wrapped connection")]
    fn a_probe_into_a_shut_window_is_no_data_a_wrap_stall_needs() {
        // Round 12, 12019325 (ours>smol): the receiver's window was zero;
        // the sender's one-octet probes (their TSval past 2^32) were
        // answered with ACKs of zero window, as RFC 9293 3.8.6.1 has it;
        // the octet is not data the receiver took.
        let mut s = plain();
        s.conns[0].extra.wrap[0] = Some(super::super::plan::Wrap {
            seq_before: Some(1),
            ts_before: None,
        });
        let isn = 0u32.wrapping_sub(1);
        let log = EdgeLog {
            shift: [(Some(7), None), (None, None)],
            ..EdgeLog::default()
        };
        let a = flag::ACK;
        let shut = |mut e: crate::monitor::Event| {
            let t = super::super::frames::ETH + 20;
            super::super::edge::patch(&mut e.frame, t, t + 16, t + 14, &[0, 0]);
            e
        };
        let syn_ack = ev(
            &s,
            1,
            Direction::In,
            true,
            5,
            isn.wrapping_add(1),
            flag::SYN | a,
            0,
            &[],
        );
        let events = vec![
            ev(&s, 0, Direction::Out, true, isn, 0, flag::SYN, 0, &[]),
            syn_ack,
            shut(ev(
                &s,
                5,
                Direction::In,
                true,
                6,
                isn.wrapping_add(1),
                a,
                0,
                &[],
            )),
            ev(
                &s,
                10,
                Direction::Out,
                true,
                isn.wrapping_add(1),
                6,
                a,
                1,
                &[],
            ),
            ev(
                &s,
                11,
                Direction::Out,
                false,
                isn.wrapping_add(1),
                6,
                a,
                1,
                &[],
            ),
            shut(ev(
                &s,
                11,
                Direction::In,
                true,
                6,
                isn.wrapping_add(1),
                a,
                0,
                &[],
            )),
            ev(
                &s,
                20,
                Direction::In,
                true,
                6,
                isn.wrapping_add(1),
                a,
                0,
                &[],
            ),
        ];
        let found = rules(&s, &outcome(&s, events, log));
        assert!(!found.contains(&"seq-wrap-stall"), "{found:?}");
    }

    #[test]
    fn a_path_narrowed_under_the_link_is_loss_a_user_timeout_may_give_up_on() {
        // 300002590267 (ours>ours): the path falls to 68 octets for 0.8 s,
        // and a user timeout of 747 ms ends the connection before its RTO.
        let mut s = plain();
        s.conns[0].tcp.timeout_ms = Some(747);
        let mut out = outcome(&s, Vec::new(), EdgeLog::default());
        let gives_up = |out: &Outcome| spoilers(&s, out, 0).iter().any(|(r, _)| *r == "give-up");
        assert!(!gives_up(&out), "control");
        out.mtu_changes = vec![(6_923, 68), (789_501, s.mtu)];
        assert!(gives_up(&out));
    }

    #[test]
    fn a_connection_that_neither_end_gave_up_is_not_excused_by_a_give_up() {
        // Planted faults (ours>gvisor, 300510000006 and 300510000010): the
        // peer's FIN never acknowledged, or its open window not read, on a
        // link with losses and with keep-alives.
        let mut s = plain();
        s.chaos.loss_ppm = 1_000;
        s.conns[0].tcp.keep_alive_ms = Some(1_000);
        let hangs = |last: TcpState| {
            let mut out = outcome(&s, Vec::new(), EdgeLog::default());
            out.peer[0] = None;
            out.peer_ended = vec![false; out.peer_ended.len()];
            out.subject[0].states = vec![
                (0, TcpState::SynSent),
                (900, TcpState::Established),
                (1_000_000, last),
            ];
            out.subject[0].done_at = Some(1_000_000);
            rules(&s, &out).contains(&"hang")
        };
        assert!(hangs(TcpState::FinWait1));
        assert!(!hangs(TcpState::Closed), "control: ours gave up");
    }

    #[test]
    fn a_simultaneous_open_that_opened_excuses_nothing_after_it() {
        use TcpState::{Established, FinWait1, SynReceived, SynSent};
        // Planted fault (ours>gvisor, 300510000016 and 300510000017): the
        // peer's FIN never acknowledged, after a simultaneous open.
        let mut s = plain();
        s.conns[0].open = Open::Simultaneous;
        let syn = ev(&s, 1, Direction::Out, true, 77, 0, flag::SYN, 0, &[]);
        let heard = |flags| ev(&s, 2, Direction::In, false, 0, 78, flags, 0, &[]);
        let hangs = |reached: &[TcpState], heard| {
            let mut out = outcome(&s, vec![syn.clone(), heard], EdgeLog::default());
            out.peer[0] = None;
            out.elapsed = 300_000_000;
            out.peer_ended = vec![false; out.peer_ended.len()];
            out.subject[0].states = (0..).zip(reached.iter().copied()).collect();
            rules(&s, &out).contains(&"hang")
        };
        let (crossing, ack) = (heard(flag::SYN), heard(flag::ACK));
        let opened = [SynSent, SynReceived, Established, FinWait1];
        assert!(hangs(&opened, crossing.clone()));
        assert!(
            !hangs(&opened[..2], crossing.clone()),
            "control: it never opened"
        );
        // ours>freertos, 300230203846: closed in SYN-RECEIVED, and the peer
        // reset the crossing SYN, so ours was never acknowledged.
        let closed = [SynSent, SynReceived, FinWait1];
        assert!(!hangs(&closed, crossing));
        // Planted fault: ours silent in FIN-WAIT-1 after that ACK.
        assert!(hangs(&closed, ack));
    }

    #[test]
    fn a_run_the_machine_stopped_is_not_judged() {
        // 1410300007991 (ours>linux): the process was stopped for 871 s; the
        // SYN lost just before was never sent again.
        let s = plain();
        let mut out = outcome(&s, Vec::new(), EdgeLog::default());
        out.elapsed = 871_531_354;
        assert!(!judge(&s, &out).findings.is_empty(), "control");
        out.stalled = Some((483_084, 871_531_354));
        let j = judge(&s, &out);
        assert!(j.findings.is_empty() && j.notes == ["machine-stalled"]);
    }

    #[test]
    fn linux_drops_a_half_open_request_on_a_soft_icmp_error() {
        // 1410300005812 (ours>linux): our ACK of the SYN,ACK is lost, a Time
        // Exceeded reaches Linux, and our text meets a listener.
        let run = |real_time: bool, net: Icmp, synchronized: bool| {
            let s = plain();
            let mut out = outcome(&s, Vec::new(), EdgeLog::default());
            out.real_time = real_time;
            out.injected.push(Injected {
                at: 30_512,
                net: Net::Icmp(0, Direction::In, net),
                receiver_synchronized: synchronized,
                replay_flags: None,
                in_window: false,
            });
            let rules = spoilers(&s, &out, 0);
            rules.iter().any(|(r, _)| *r == "icmp-in-syn-received")
        };
        assert!(run(true, Icmp::TimeExceeded, false));
        assert!(run(true, Icmp::Unreachable(1), false));
        assert!(
            !run(true, Icmp::Unreachable(2), false),
            "not one it aborts on"
        );
        assert!(!run(true, Icmp::TimeExceeded, true), "ESTABLISHED");
        assert!(!run(false, Icmp::TimeExceeded, false), "ours keeps it");
    }

    #[test]
    fn a_silent_user_timeout_after_unanswered_keep_alives_is_settled() {
        // 1420000005320 (ours>smol): in CLOSE-WAIT with
        // keep-alives of 121 ms and a user timeout of 232 ms, two probes go
        // unanswered and the row closes with nothing sent; smoltcp stays in
        // FIN-WAIT-2.
        let run = |answered: bool, fin: bool| {
            let mut s = plain();
            s.conns[0].tcp.timeout_ms = Some(232);
            s.conns[0].tcp.keep_alive_ms = Some(121);
            let (o, i, a) = (Direction::Out, Direction::In, flag::ACK);
            let mut events = vec![
                ev(&s, 1_000, o, true, 100, 500, a, 0, &[]),
                ev(&s, 1_900, i, true, 500, 101, a | flag::FIN, 15, &[]),
                ev(&s, 2_000, o, true, 101, 516, a, 0, &[]),
                ev(&s, 122_000, o, true, 100, 516, a, 0, &[]),
                ev(&s, 243_000, o, true, 100, 516, a, 0, &[]),
                ev(&s, 443_000, o, true, 100, 516, a, 0, &[]),
            ];
            if answered {
                events.push(ev(&s, 443_100, i, true, 516, 101, a, 0, &[]));
            }
            if fin {
                events.push(ev(&s, 500_000, o, true, 101, 516, a | flag::FIN, 0, &[]));
            }
            let mut out = outcome(&s, events, EdgeLog::default());
            out.subject[0].states = vec![
                (0, TcpState::Listen),
                (900, TcpState::Established),
                (2_000, TcpState::CloseWait),
                (643_000, TcpState::Closed),
            ];
            spoilers(&s, &out, 0)
                .iter()
                .any(|(r, _)| *r == "keep-alive-user-timeout")
        };
        assert!(run(false, false));
        assert!(!run(true, false), "control: the last probe was answered");
        assert!(!run(false, true), "control: a FIN went");
    }

    #[test]
    fn a_silent_user_timeout_before_the_accept_is_settled() {
        // 1427000087798 (ours>smol): a listener with keep-alives of 128 ms
        // and a user timeout of 852 ms; the row is ESTABLISHED in the
        // accept queue, smoltcp answers the first probe alone, and the row
        // is closed silently before the program accepts it at 2.079 s.
        let run = |answered: bool, syn_acks: bool| {
            let mut s = plain();
            s.conns[0].open = Open::SubjectListens;
            s.conns[0].tcp.timeout_ms = Some(852);
            s.conns[0].tcp.keep_alive_ms = Some(128);
            let (o, i, a) = (Direction::Out, Direction::In, flag::ACK);
            let mut events = vec![
                ev(&s, 1_000_094, i, true, 499, 0, flag::SYN, 0, &[]),
                ev(&s, 1_000_117, o, true, 99, 500, flag::SYN | a, 0, &[]),
            ];
            if syn_acks {
                // Control: SYN,ACKs sent again are no probes.
                for at in [1_256_000, 1_456_000] {
                    events.push(ev(&s, at, o, true, 99, 500, flag::SYN | a, 0, &[]));
                }
            } else {
                events.push(ev(&s, 1_000_140, i, true, 500, 100, a, 0, &[]));
                events.push(ev(&s, 1_128_000, o, true, 99, 500, a, 0, &[]));
                events.push(ev(&s, 1_128_023, i, true, 500, 100, a, 0, &[]));
                for at in [1_256_000, 1_456_000, 1_656_000, 1_856_000] {
                    events.push(ev(&s, at, o, true, 99, 500, a, 0, &[]));
                }
            }
            if answered {
                events.push(ev(&s, 1_856_023, i, true, 500, 100, a, 0, &[]));
            }
            let mut out = outcome(&s, events, EdgeLog::default());
            out.subject[0].states = vec![(2_078_600, TcpState::Closed)];
            spoilers(&s, &out, 0)
                .iter()
                .any(|(r, _)| *r == "keep-alive-user-timeout")
        };
        assert!(run(false, false));
        assert!(!run(true, false), "control: the last probe was answered");
        assert!(!run(false, true), "control: no probe went");
    }

    /// DST seed 1426000061888 (ours>smol): ours closed and is in FIN-WAIT-2,
    /// with keep-alives of 253 ms and a user timeout of 276 ms set there;
    /// smoltcp sends nothing more, two probes go unanswered, and the row
    /// closes with nothing sent, as the deviation settles.
    #[test]
    fn a_silent_user_timeout_in_fin_wait_2_is_settled() {
        let run = |answered: bool| {
            let mut s = plain();
            s.conns[0].tcp.timeout_ms = Some(276);
            s.conns[0].tcp.keep_alive_ms = Some(253);
            let (o, i, a) = (Direction::Out, Direction::In, flag::ACK);
            let mut events = vec![
                ev(&s, 1_000, o, true, 100, 500, a | flag::FIN, 0, &[]),
                ev(&s, 1_900, i, true, 500, 101, a, 80, &[]),
                ev(&s, 2_000, o, true, 101, 580, a, 0, &[]),
                ev(&s, 255_000, o, true, 100, 580, a, 0, &[]),
                ev(&s, 508_000, o, true, 100, 580, a, 0, &[]),
            ];
            if answered {
                events.push(ev(&s, 508_100, i, true, 580, 101, a, 0, &[]));
            }
            let mut out = outcome(&s, events, EdgeLog::default());
            out.subject[0].states = vec![
                (0, TcpState::SynSent),
                (900, TcpState::Established),
                (1_000, TcpState::FinWait1),
                (1_900, TcpState::FinWait2),
                (761_000, TcpState::Closed),
            ];
            spoilers(&s, &out, 0)
                .iter()
                .any(|(r, _)| *r == "keep-alive-user-timeout")
        };
        assert!(run(false));
        assert!(!run(true), "control: the last probe was answered");
    }

    #[test]
    fn a_user_timeout_may_end_before_an_ack_is_due() {
        // 1410200006065 (ours>gvisor): a user timeout of 214 ms, and gVisor
        // has not acknowledged our text in 213 ms: an ACK may take 500.
        let run = |ends_at: i64, acked: bool| {
            let mut s = plain();
            s.conns[0].tcp.timeout_ms = Some(214);
            let (o, i, a) = (Direction::Out, Direction::In, flag::ACK);
            let mut events = vec![
                ev(&s, 1_000, o, true, 100, 500, a, 128, &[]),
                ev(&s, 1_100, o, false, 100, 500, a, 128, &[]),
            ];
            let ack = if acked { 228 } else { 100 };
            events.push(ev(&s, 2_000, i, true, 500, ack, a, 0, &[]));
            let mut out = outcome(&s, events, EdgeLog::default());
            out.subject[0].states = vec![
                (0, TcpState::SynSent),
                (900, TcpState::Established),
                (ends_at, TcpState::Closed),
            ];
            spoilers(&s, &out, 0).iter().any(|(r, _)| *r == "give-up")
        };
        assert!(run(214_000, false));
        assert!(!run(601_000, false), "control: the ACK is overdue");
        assert!(!run(214_000, true), "control: all was acknowledged");
    }

    #[test]
    fn the_segments_a_renege_drops_are_losses_a_user_timeout_may_give_up_on() {
        // 10000484: the renege's drop, then a user timeout of 756 ms
        // before the first RTO (1 s, RFC 6298 2.4).
        let mut s = plain();
        s.conns[0].tcp.timeout_ms = Some(756);
        s.conns[0].extra.renege = Some(super::super::plan::Renege {
            toward: Direction::Out,
            nth: 3,
        });
        let out = outcome(&s, Vec::new(), EdgeLog::default());
        assert!(
            spoilers(&s, &out, 0).iter().any(|(r, _)| *r == "give-up"),
            "{:?}",
            spoilers(&s, &out, 0)
        );
    }

    #[test]
    #[allow(
        clippy::too_many_lines,
        reason = "one log, read with and without each wrong octet"
    )]
    fn a_syn_ack_no_one_acknowledges_does_not_move_the_stream() {
        // Fan-out 2026-11-30, 13847687 (and 13077543, 13456506, 13651213):
        // a listener answers a forged SYN on the peer's 4-tuple with a new
        // SYN cookie (RFC 4987 3.6) below the stream's next octet; the peer
        // never acknowledges it, and the stack under test keeps sending the
        // stream from the ISN the peer did acknowledge.
        use super::super::frames::{Ip4, Seg, ethernet, ip_packet, tcp};
        use crate::scenarios::{peer_ip, subject_ip};
        use crate::wire::flag;
        let s = plain();
        let seed = super::super::world::subject_send_seed(&s.conns[0], false);
        let (isn, peer_isn) = (1_000_u32, 50_000_u32);
        let ack = peer_isn.wrapping_add(1);
        let data = |at: i64, offset: u32, len: usize, wrong: bool| {
            let mut payload = vec![0; len];
            fictionet_difftest_guest::fill(seed, u64::from(offset), &mut payload);
            if wrong {
                payload[0] ^= 0xff;
            }
            let seg = Seg {
                sport: s.conns[0].subject_port,
                dport: s.conns[0].peer_port,
                seq: isn.wrapping_add(1 + offset),
                ack,
                flags: flag::ACK | flag::PSH,
                window: 60_000,
                payload,
                options: Vec::new(),
            };
            let (src, dst) = (subject_ip(false), peer_ip(false));
            let p = ip_packet(src, dst, 6, &tcp(src, dst, &seg), Ip4::default());
            crate::monitor::Event {
                time_us: at,
                direction: Direction::Out,
                sent: true,
                frame: ethernet([2; 6], [4; 6], &p),
                dropped: false,
            }
        };
        let syn_ack = flag::SYN | flag::ACK;
        let mut events = vec![
            ev(&s, 0, Direction::Out, true, isn, 0, flag::SYN, 0, &[]),
            ev(
                &s,
                5,
                Direction::In,
                true,
                peer_isn,
                isn + 1,
                syn_ack,
                0,
                &[],
            ),
            ev(
                &s,
                10,
                Direction::Out,
                true,
                isn + 1,
                ack,
                flag::ACK,
                0,
                &[],
            ),
            data(20, 0, 100, false),
            // A SYN,ACK with another ISN, 30 octets below the next one,
            // answering a SYN the peer never sent.
            ev(&s, 30, Direction::Out, true, isn + 70, 7, syn_ack, 0, &[]),
            data(40, 100, 100, false),
        ];
        let stream = |events: &[crate::monitor::Event]| {
            let out = outcome(&s, events.to_vec(), EdgeLog::default());
            stream_rule(&s, &out)
        };
        // 300204042905 (ours>lwip): the peer resets a SYN,ACK it never asked
        // for, whose number comes before the one it takes.
        let refused = |flags: u8| {
            let mut events = events.clone();
            let (o, i) = (Direction::Out, Direction::In);
            events.insert(0, ev(&s, 1, o, true, isn - 60, 7, syn_ack, 0, &[]));
            events.insert(1, ev(&s, 2, i, true, 7, isn - 59, flags, 0, &[]));
            stream(&events)
        };
        assert_eq!(refused(flag::RST | flag::ACK).len(), 0);
        assert!(stream(&events).is_empty(), "{:?}", stream(&events));
        // 1002139 (smol>ours): an octet no one acknowledged yet, sent again
        // alone and wrong. A keep-alive may carry a garbage octet, but only
        // with nothing outstanding (RFC 9293 3.8.4, MUST-26): this one fills
        // the place of a lost octet.
        let mut alone = events.clone();
        alone.push(data(45, 199, 1, true));
        assert_eq!(stream(&alone).len(), 1);
        // Control: the same once the peer acknowledged it.
        let all = isn + 1 + 200;
        alone.insert(
            events.len(),
            ev(
                &s,
                42,
                Direction::In,
                true,
                peer_isn + 1,
                all,
                flag::ACK,
                0,
                &[],
            ),
        );
        assert!(stream(&alone).is_empty(), "{:?}", stream(&alone));
        // Control: a wrong octet after it is still found.
        events.push(data(50, 200, 10, true));
        let found = stream(&events);
        assert!(
            found.iter().any(|(_, v)| v.rule == "stream-octets"),
            "{found:?}"
        );
    }

    #[test]
    fn a_rst_after_time_wait_ended_by_a_rst_answers_no_syn() {
        // Fan-out 2026-11-30, 13401183, 13618637, 13675704: the SYN reaches
        // TIME-WAIT, the peer's RST ends it, and the stack under test resets
        // a held ACK from CLOSED (RST <SEQ=SEG.ACK>); 13273896, 13444989:
        // the RST and the SYN delivered at one instant, the RST first.
        let mut s = plain();
        s.conns[0].extra.time_wait_syn = Some(super::super::plan::TimeWaitSyn {
            toward: Direction::In,
            higher: true,
            delta: 1,
            timestamps: false,
            after_us: 1,
        });
        let log = EdgeLog {
            time_wait_syn: Some((100, 500, false, TcpState::TimeWait)),
            ..EdgeLog::default()
        };
        let syn = ev(&s, 100, Direction::In, false, 500, 0, flag::SYN, 0, &[]);
        let rst_in = |at| ev(&s, at, Direction::In, false, 400, 0, flag::RST, 0, &[]);
        let rst_out = ev(&s, 5_000, Direction::Out, true, 9000, 0, flag::RST, 0, &[]);
        let found = |events: Vec<crate::monitor::Event>| {
            let out = outcome(&s, events, log.clone());
            let j = judge(&s, &out);
            (
                j.findings.iter().map(|f| f.rule).collect::<Vec<_>>(),
                j.notes.clone(),
            )
        };
        // Control: with no RST to it, the RST answers the SYN.
        let (rules_, _) = found(vec![syn.clone(), rst_out.clone()]);
        assert!(rules_.contains(&"time-wait-syn-reset"), "{rules_:?}");
        // The peer's RST delivered after the SYN, before the reply.
        let (rules_, notes) = found(vec![syn.clone(), rst_in(600), rst_out.clone()]);
        assert!(
            !rules_.iter().any(|r| r.starts_with("time-wait")),
            "{rules_:?}"
        );
        assert!(notes.contains(&"time-wait-ended-by-rst"), "{notes:?}");
        // The peer's RST delivered at the SYN's instant, before it.
        let (rules_, notes) = found(vec![rst_in(100), syn, rst_out]);
        assert!(
            !rules_.iter().any(|r| r.starts_with("time-wait")),
            "{rules_:?}"
        );
        assert!(notes.contains(&"time-wait-ended-by-rst"), "{notes:?}");
    }

    #[test]
    #[allow(
        clippy::too_many_lines,
        clippy::many_single_char_names,
        reason = "the wire of one wrapped connection"
    )]
    fn a_zero_window_probe_with_a_wrapped_tsval_is_no_wrap_stall() {
        // Fan-out 2026-11-30, 13476935 and 13653766 (ours>smol): the
        // receiver's window is 0, smoltcp's 1-octet probes carry a wrapped
        // TSval and are dropped (RFC 9293 3.8.6.1); the window opens and
        // smoltcp's full segments never pass the link (SM-B2).
        use super::super::frames::{Ip4, Seg, ethernet, ip_packet, tcp};
        use crate::scenarios::{peer_ip, subject_ip};
        let mut s = plain();
        s.conns[0].extra.wrap[1] = Some(super::super::plan::Wrap {
            seq_before: None,
            ts_before: Some(256),
        });
        let log = EdgeLog {
            shift: [(None, None), (None, Some(7))],
            ..EdgeLog::default()
        };
        let base = 0u32.wrapping_sub(256);
        let c = &s.conns[0];
        let seg = |at: i64,
                   d: Direction,
                   sent: bool,
                   seq: u32,
                   ack: u32,
                   flags: u8,
                   len: usize,
                   window: u16,
                   ts: u32| {
            let (src, dst, sport, dport) = if d == Direction::Out {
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
            let mut options = vec![1, 1, 8, 10];
            options.extend_from_slice(&ts.to_be_bytes());
            options.extend_from_slice(&0u32.to_be_bytes());
            let seg = Seg {
                sport,
                dport,
                seq,
                ack,
                flags,
                window,
                payload: vec![0; len],
                options,
            };
            let p = ip_packet(src, dst, 6, &tcp(src, dst, &seg), Ip4::default());
            crate::monitor::Event {
                time_us: at,
                direction: d,
                sent,
                frame: ethernet([2; 6], [4; 6], &p),
                dropped: false,
            }
        };
        let (a, i, o) = (flag::ACK, Direction::In, Direction::Out);
        let wire = |probe_window: u16| {
            vec![
                seg(0, i, true, 5, 0, flag::SYN, 0, 60_000, base),
                seg(1, o, true, 1000, 6, flag::SYN | a, 0, 60_000, 1),
                seg(2, i, true, 6, 1001, a, 100, 60_000, base),
                seg(3, i, false, 6, 1001, a, 100, 60_000, base),
                seg(4, o, true, 1001, 106, a, 0, probe_window, 2),
                seg(5, i, true, 106, 1001, a, 1, 60_000, 10),
                seg(6, i, false, 106, 1001, a, 1, 60_000, 10),
                seg(7, o, true, 1001, 106, a, 0, probe_window, 3),
                seg(8, o, true, 1001, 106, a, 0, 7_582, 4),
            ]
        };
        let found = rules(&s, &outcome(&s, wire(0), log.clone()));
        assert!(!found.contains(&"ts-wrap-stall"), "{found:?}");
        // Control: the same octet in an open window is owed an ACK.
        let found = rules(&s, &outcome(&s, wire(7_582), log));
        assert!(found.contains(&"ts-wrap-stall"), "{found:?}");
    }

    /// `ev` with a `TSopt` (`TSval`, `TSecr`).
    #[allow(
        clippy::too_many_arguments,
        clippy::many_single_char_names,
        reason = "every field of a test segment"
    )]
    fn ev_ts(
        s: &Scenario,
        at: i64,
        d: Direction,
        sent: bool,
        seq: u32,
        ack: u32,
        flags: u8,
        len: usize,
        ts: (u32, u32),
    ) -> crate::monitor::Event {
        let mut e = ev(s, at, d, sent, seq, ack, flags, len, &[]);
        let f = wire::parse(&e.frame).unwrap();
        let Packet::Ip(ip) = f.packet else { panic!() };
        let Transport::Tcp(t) = ip.transport else {
            panic!()
        };
        let mut options = vec![1, 1, 8, 10];
        options.extend_from_slice(&ts.0.to_be_bytes());
        options.extend_from_slice(&ts.1.to_be_bytes());
        let seg = super::super::frames::Seg {
            sport: t.sport,
            dport: t.dport,
            seq,
            ack,
            flags,
            window: 60_000,
            payload: vec![0; len],
            options,
        };
        let tcp = super::super::frames::tcp(ip.src, ip.dst, &seg);
        let p = super::super::frames::ip_packet(
            ip.src,
            ip.dst,
            6,
            &tcp,
            super::super::frames::Ip4::default(),
        );
        e.frame = super::super::frames::ethernet([2; 6], [4; 6], &p);
        e
    }

    #[test]
    fn an_ack_number_out_of_range_without_its_ack_is_found() {
        const SECOND: i64 = 1_000_000;
        const AT: i64 = 2 * SECOND;
        let s = plain();
        let (o, i, a) = (Direction::Out, Direction::In, flag::ACK);
        // The stack under test sent up to 100; the handshake ends at 2 us.
        let run =
            |ack: u32, at: i64, answer: Option<i64>, ts: (bool, bool), closed: Option<i64>| {
                let event = |at, d, sent, seq, ack, flags, with: bool| {
                    if with {
                        ev_ts(&s, at, d, sent, seq, ack, flags, 0, (5, 5))
                    } else {
                        ev(&s, at, d, sent, seq, ack, flags, 0, &[])
                    }
                };
                let mut events = vec![
                    event(0, o, true, 99, 0, flag::SYN, ts.0),
                    event(1, i, false, 1000, 100, flag::SYN | a, ts.0),
                    event(2, o, true, 100, 1001, a, ts.0),
                    event(at, i, false, 1001, ack, a, ts.1),
                ];
                events.extend(answer.map(|t| event(t, o, true, 100, 1001, a, ts.0)));
                let mut out = outcome(&s, events, EdgeLog::default());
                out.elapsed = 10 * SECOND;
                let states = &mut out.subject[0].states;
                states.extend(closed.map(|t| (t, TcpState::Closed)));
                rules(&s, &out).contains(&"ack-out-of-range-unanswered")
            };
        let (none, unsent, old) = ((false, false), 100_100, 100_u32.wrapping_sub(1 << 30));
        for ack in [unsent, old] {
            assert!(run(ack, AT, None, none, None));
            assert!(run(ack, AT, Some(AT + SECOND), none, None), "late");
            assert!(!run(ack, AT, Some(AT), none, None));
            // RFC 5961 7: an ACK went 0.9 s before.
            assert!(!run(ack, SECOND * 9 / 10, None, none, None));
            // The connection ended meanwhile, or the run did.
            assert!(!run(ack, AT, None, none, Some(AT + 1)));
            assert!(!run(ack, SECOND * 99 / 10, None, none, None));
            // RFC 7323 3.2: a segment without its TSopt may be dropped.
            assert!(!run(ack, AT, None, (true, false), None));
            assert!(run(ack, AT, None, (true, true), None));
        }
        assert!(!run(100, AT, None, none, None), "in range");
        assert!(!run(90, AT, None, none, None), "not too old for any window");
    }

    #[test]
    fn data_taken_without_its_tsopt_or_from_overlapping_ipv6_fragments_is_found() {
        // Round 13: the peer's 100 octets at 1001 reach the stack under
        // test without TSopt (the link took it off); the stack
        // acknowledges them with no other copy: RFC 7323 3.2 says drop.
        let mut s = plain();
        s.conns[0].extra.ts_strip = Some(2);
        let (o, i, a, sa) = (
            Direction::Out,
            Direction::In,
            flag::ACK,
            flag::SYN | flag::ACK,
        );
        let handshake = |s: &Scenario| {
            vec![
                ev_ts(s, 0, o, true, 99, 0, flag::SYN, 0, (1, 0)),
                ev_ts(s, 1, i, false, 1000, 100, sa, 0, (5, 1)),
                ev_ts(s, 2, o, true, 100, 1001, a, 0, (2, 5)),
            ]
        };
        let stripped = ev(&s, 10, i, false, 1001, 100, a, 100, &[]);
        let mut events = handshake(&s);
        events.push(stripped.clone());
        events.push(ev_ts(&s, 20, o, true, 100, 1101, a, 0, (3, 5)));
        let out = outcome(&s, events, EdgeLog::default());
        // Linux takes a segment without TSopt after agreement and does not
        // update TS.Recent, and so do we: a note, no finding (smoke seed
        // 18999008).
        assert!(
            !rules(&s, &out).contains(&"ts-missing-taken"),
            "{:?}",
            rules(&s, &out)
        );
        assert!(judge(&s, &out).notes.contains(&"ts-missing-taken"));
        // Control: a copy with TSopt arrived first.
        let mut events = handshake(&s);
        events.push(stripped);
        events.push(ev_ts(&s, 15, i, false, 1001, 100, a, 100, (6, 2)));
        events.push(ev_ts(&s, 20, o, true, 100, 1101, a, 0, (3, 6)));
        let out = outcome(&s, events, EdgeLog::default());
        assert!(!judge(&s, &out).notes.contains(&"ts-missing-taken"));
        // An IPv6 datagram of overlapping fragments (the log shows the
        // segment whole), acknowledged: RFC 5722 4 says discard it.
        let mut s = plain();
        s.conns[0].extra.ts_strip = None;
        let log = EdgeLog {
            overlap6: vec![(10, 1001, 1101)],
            ..EdgeLog::default()
        };
        let events = vec![
            ev(&s, 0, o, true, 99, 0, flag::SYN, 0, &[]),
            ev(&s, 1, i, false, 1000, 100, sa, 0, &[]),
            ev(&s, 2, o, true, 100, 1001, a, 0, &[]),
            ev(&s, 10, i, false, 1001, 100, a, 100, &[]),
            ev(&s, 20, o, true, 100, 1101, a, 0, &[]),
        ];
        let out = outcome(&s, events.clone(), log.clone());
        assert!(
            rules(&s, &out).contains(&"fragment-overlap6-taken"),
            "{:?}",
            rules(&s, &out)
        );
        let out = outcome(&s, events.clone(), EdgeLog::default());
        assert!(!rules(&s, &out).contains(&"fragment-overlap6-taken"));
        // 18102162 (ours>gvisor): the peer sent the segment twice at one
        // instant; the first copy went as overlapping fragments, the second
        // whole (each segment is carried so once), both delivered at one
        // instant. The whole copy is the one taken.
        let mut twice = events;
        twice.insert(4, ev(&s, 10, i, false, 1001, 100, a, 100, &[]));
        let out = outcome(&s, twice, log);
        assert!(
            !rules(&s, &out).contains(&"fragment-overlap6-taken"),
            "{:?}",
            rules(&s, &out)
        );
    }

    #[test]
    fn time_wait_syn_without_timestamps_may_be_dropped_when_negotiated() {
        let mut s = plain();
        s.conns[0].extra.time_wait_syn = Some(super::super::plan::TimeWaitSyn {
            toward: Direction::In,
            higher: true,
            delta: 100,
            timestamps: false,
            after_us: 1000,
        });
        let o = Direction::Out;
        let i = Direction::In;
        let sa = flag::SYN | flag::ACK;
        let log = EdgeLog {
            time_wait_syn: Some((500, 1200, false, TcpState::TimeWait)),
            ..EdgeLog::default()
        };
        let events = vec![
            ev_ts(&s, 0, o, true, 99, 0, flag::SYN, 0, (1, 0)),
            ev_ts(&s, 1, i, false, 1000, 100, sa, 0, (2, 1)),
            ev_ts(&s, 2, o, true, 100, 1001, flag::ACK, 0, (3, 2)),
            ev(&s, 500, i, false, 1200, 0, flag::SYN, 0, &[]),
        ];
        let out = outcome(&s, events, log.clone());
        assert!(
            !rules(&s, &out).contains(&"time-wait-syn-unanswered"),
            "{:?}",
            rules(&s, &out)
        );
        assert!(
            judge(&s, &out)
                .notes
                .contains(&"time-wait-syn-dropped-no-ts")
        );
        // Control: a TIME-WAIT SYN carrying TSopt is not exempted.
        let with_ts = vec![
            ev_ts(&s, 0, o, true, 99, 0, flag::SYN, 0, (1, 0)),
            ev_ts(&s, 1, i, false, 1000, 100, sa, 0, (2, 1)),
            ev_ts(&s, 2, o, true, 100, 1001, flag::ACK, 0, (3, 2)),
            ev_ts(&s, 500, i, false, 1200, 0, flag::SYN, 0, (10, 0)),
        ];
        let out = outcome(&s, with_ts, log);
        assert!(rules(&s, &out).contains(&"time-wait-syn-unanswered"));
    }

    #[test]
    fn packet_too_big_quoting_acknowledged_segment_is_ignored() {
        let mut s = plain();
        let second = super::super::plan::Conn {
            subject_port: s.conns[0].subject_port + 1,
            peer_port: s.conns[0].peer_port + 1,
            ..s.conns[0].clone()
        };
        s.conns.push(second);
        let o = Direction::Out;
        let i = Direction::In;
        let sa = flag::SYN | flag::ACK;
        let data = ev(&s, 10, o, true, 100, 1001, flag::ACK, 1400, &[]);
        let quoted_ip = super::super::frames::ip_of(&data.frame).to_vec();
        let router: std::net::IpAddr = "10.0.0.254".parse().unwrap();
        let src: std::net::IpAddr = "10.0.0.1".parse().unwrap();
        let ptb_ip = super::super::frames::icmp_error(router, src, (3, 4), 600u32, &quoted_ip);
        let ptb_frame = super::super::frames::ethernet([2; 6], [1; 6], &ptb_ip);
        let ptb_at = |time_us: i64| crate::monitor::Event {
            time_us,
            direction: i,
            sent: false,
            dropped: false,
            frame: ptb_frame.clone(),
        };
        let late_same = ev(&s, 2_000_000, o, true, 1500, 1001, flag::ACK, 1400, &[]);
        let late_other = ev_port(
            &s,
            2_000_000,
            o,
            true,
            Some(s.conns[1].peer_port),
            500,
            2001,
            flag::ACK,
            1400,
            &[],
        );
        // Acked before PTB arrives: RFC 5927 4.1 lets TCP discard the PTB.
        let acked_events = vec![
            ev(&s, 0, o, true, 99, 0, flag::SYN, 0, &[]),
            ev(&s, 1, i, false, 1000, 100, sa, 0, &[]),
            data.clone(),
            ev(&s, 20, i, false, 1001, 1500, flag::ACK, 0, &[]),
            ptb_at(30),
            late_same.clone(),
            late_other.clone(),
        ];
        let got = rules(&s, &outcome(&s, acked_events, EdgeLog::default()));
        assert!(
            !got.contains(&"packet-too-big-ignored")
                && !got.contains(&"packet-too-big-not-per-route"),
            "{got:?}"
        );
        // Control: when PTB arrives while seq 100 is still unacknowledged, both fire.
        let inflight_events = vec![
            ev(&s, 0, o, true, 99, 0, flag::SYN, 0, &[]),
            ev(&s, 1, i, false, 1000, 100, sa, 0, &[]),
            data,
            ptb_at(15),
            ev(&s, 20, i, false, 1001, 1500, flag::ACK, 0, &[]),
            late_same,
            late_other,
        ];
        let got = rules(&s, &outcome(&s, inflight_events, EdgeLog::default()));
        assert!(got.contains(&"packet-too-big-ignored"), "{got:?}");
        assert!(got.contains(&"packet-too-big-not-per-route"), "{got:?}");
    }

    /// A keep-alive, one octet below the window, is dropped with its ACK
    /// unread: what it acknowledges is still in flight. Text that ends at
    /// RCV.NXT is not held to that: Linux reads its ACK.
    #[test]
    fn a_packet_too_big_after_only_a_keep_alive_acknowledged_it_still_counts() {
        let s = plain();
        let (o, i) = (Direction::Out, Direction::In);
        let data = ev(&s, 10, o, true, 100, 1001, flag::ACK, 1400, &[]);
        let too_big = super::super::frames::icmp_error(
            "10.0.0.254".parse().unwrap(),
            "10.0.0.1".parse().unwrap(),
            (3, 4),
            600,
            super::super::frames::ip_of(&data.frame),
        );
        let ignored = |len: usize| {
            let events = vec![
                ev(&s, 0, o, true, 99, 0, flag::SYN, 0, &[]),
                ev(&s, 1, i, false, 1000, 100, flag::SYN | flag::ACK, 0, &[]),
                data.clone(),
                ev(&s, 20, i, false, 1000, 1500, flag::ACK, len, &[]),
                crate::monitor::Event {
                    time_us: 30,
                    direction: i,
                    sent: false,
                    dropped: false,
                    frame: super::super::frames::ethernet([2; 6], [1; 6], &too_big),
                },
                ev(&s, 2_000_000, o, true, 100, 1001, flag::ACK, 1400, &[]),
            ];
            rules(&s, &outcome(&s, events, EdgeLog::default())).contains(&"packet-too-big-ignored")
        };
        assert!(ignored(0));
        assert!(!ignored(1));
    }

    #[test]
    fn time_wait_syn_after_recent_forge_may_be_rate_limited() {
        let mut s = plain();
        s.conns[0].extra.time_wait_syn = Some(super::super::plan::TimeWaitSyn {
            toward: Direction::In,
            higher: true,
            delta: 1,
            timestamps: true,
            after_us: 1000,
        });
        let o = Direction::Out;
        let i = Direction::In;
        let sa = flag::SYN | flag::ACK;
        let log = EdgeLog {
            time_wait_syn: Some((200_000, 1200, true, TcpState::TimeWait)),
            ..EdgeLog::default()
        };
        let events = vec![
            ev_ts(&s, 0, o, true, 99, 0, flag::SYN, 0, (1, 0)),
            ev_ts(&s, 1, i, false, 1000, 100, sa, 0, (2, 1)),
            ev_ts(&s, 2, o, true, 100, 1001, flag::ACK, 0, (3, 2)),
            ev_ts(&s, 200_000, i, false, 1200, 0, flag::SYN, 0, (10, 0)),
        ];
        let mut out = outcome(&s, events, log);
        out.injected.push(Injected {
            at: 10_000,
            net: Net::Forge(0, Direction::In, Forge::AckUnsent),
            receiver_synchronized: true,
            replay_flags: None,
            in_window: false,
        });
        assert!(
            !rules(&s, &out).contains(&"time-wait-syn-unanswered"),
            "RFC 5961 7 rate-limits challenge ACKs within 500 ms of a forged segment"
        );
        assert!(
            judge(&s, &out)
                .notes
                .contains(&"time-wait-syn-rate-limited")
        );
        // Control: without a recent forged segment, an unanswered SYN still flags.
        out.injected.clear();
        assert!(rules(&s, &out).contains(&"time-wait-syn-unanswered"));
    }

    #[test]
    fn evicted_fragmented_udp_owes_neither_delivery_nor_port_unreachable() {
        use super::super::frames::Checksum;
        use super::super::plan::{Fragments, To, Udp, UdpItem};
        // 300017610445 (ours>smol, smol>smol): a datagram to a closed port
        // came in fragments of 8 octets among those of four TCP segments.
        for (open, rule) in [(true, "udp-delivery"), (false, "port-unreachable")] {
            let mut s = plain();
            s.udp.push(UdpItem {
                at: 28,
                udp: Udp::Inbound {
                    v6: false,
                    to: To::Own,
                    size: 41,
                    open,
                    checksum: Checksum::Zero,
                    fragments: Some(Fragments {
                        size: 16,
                        order: 1,
                        duplicate: None,
                        missing: None,
                        overlap: None,
                        late: None,
                        odd_middle: false,
                    }),
                },
            });
            let src: std::net::IpAddr = "10.0.0.2".parse().unwrap();
            let dst: std::net::IpAddr = "10.0.0.1".parse().unwrap();
            let id = udp_fragment_id(&s, 0) & 0xffff;
            let mut out = outcome(&s, Vec::new(), EdgeLog::default());
            out.udp.push(super::super::world::UdpSide::default());
            // First fragment of UDP item 0 arrives out of order (offset 16, before
            // offset 0), then SLOTS other incomplete IPv4 datagrams arrive and
            // evict it before offset 0 arrives.
            out.fragments_in.push((28, src, dst, id, 16, 16, true));
            for k in 1..=(fictionet_layer_ip::SLOTS as u32) {
                out.fragments_in
                    .push((123, src, dst, id.wrapping_add(k), 0, 256, true));
            }
            out.fragments_in.push((178, src, dst, id, 0, 16, true));
            assert!(
                !rules(&s, &out).contains(&rule),
                "evicted out-of-order fragmented UDP datagram must not flag {rule}"
            );
            // Control: with no competing fragments, the rule still flags.
            out.fragments_in = vec![
                (28, src, dst, id, 16, 16, true),
                (178, src, dst, id, 0, 16, true),
            ];
            assert!(rules(&s, &out).contains(&rule));
        }
    }

    #[test]
    fn a_datagram_linux_refused_with_its_reassembly_memory_full_is_not_its_fault() {
        use super::super::frames::Checksum;
        use super::super::plan::{Fragments, To, Udp, UdpItem};
        // DST 1449800000996 (ours>linux): 59085 octets in fragments of 16
        // at 213 us left Linux one IPv4 queue of 4194760 octets, and 6
        // octets in fragments of 8 at 217 ms were never delivered.
        let fragments = |size| {
            Some(Fragments {
                size,
                order: 0,
                duplicate: None,
                missing: None,
                overlap: None,
                late: None,
                odd_middle: false,
            })
        };
        let inbound = |at, size, pieces| UdpItem {
            at,
            udp: Udp::Inbound {
                v6: false,
                to: To::Own,
                size,
                open: true,
                checksum: Checksum::Right,
                fragments: fragments(pieces),
            },
        };
        let mut s = plain();
        s.udp.push(inbound(213, 59085, 16));
        s.udp.push(inbound(217_327, 6, 8));
        let mut out = outcome(&s, Vec::new(), EdgeLog::default());
        out.real_time = true;
        out.udp.push(super::super::world::UdpSide::default());
        out.udp.push(super::super::world::UdpSide::default());
        let delivery = |out: &Outcome| {
            judge(&s, out)
                .findings
                .iter()
                .filter(|f| f.rule == "udp-delivery")
                .map(|f| f.item.clone())
                .collect::<Vec<_>>()
        };
        out.peer_frag_memory = Some((4_194_760, 0));
        assert_eq!(delivery(&out), Vec::<String>::new());
        // Control: with its queues under ipfrag_high_thresh, it is held to it.
        out.peer_frag_memory = Some((4_194_304, 0));
        assert_eq!(delivery(&out).len(), 1);
        // Control: IPv6 memory is apart.
        out.peer_frag_memory = Some((0, 4_194_760));
        assert_eq!(delivery(&out).len(), 1);
    }

    #[test]
    fn a_peer_that_numbers_its_acks_too_low_until_r2_is_at_fault() {
        // 300010958524 (ours>smol): after its timer smoltcp numbers its
        // segments below what we acknowledged, so its ACK of our last octets
        // is not acceptable, and we give up.
        let s = plain();
        let found = |seq: u32| {
            let (o, i, a) = (Direction::Out, Direction::In, flag::ACK);
            let mut events = vec![
                ev(&s, 1_000, i, true, 1_000, 101, a, 500, &[]),
                ev(&s, 2_000, i, false, 1_000, 101, a, 500, &[]),
                ev(&s, 2_000, o, true, 101, 1_500, a | flag::FIN, 50, &[]),
            ];
            for at in [3_000, 60_000_000, 120_000_000] {
                events.push(ev(&s, at, i, true, seq, 152, a, 0, &[]));
                events.push(ev(&s, at + 1_000, i, false, seq, 152, a, 0, &[]));
            }
            let mut out = outcome(&s, events, EdgeLog::default());
            out.subject[0].states = vec![
                (1_000, TcpState::Established),
                (2_000, TcpState::FinWait1),
                (182_000_000, TcpState::Closed),
            ];
            out.subject[0].done_at = Some(182_000_000);
            out.peer_ended = vec![true];
            rules(&s, &out).contains(&"ack-below-its-sequence")
        };
        assert!(found(1_000));
        assert!(!found(1_500), "control: numbered right");
    }

    #[test]
    fn a_user_timeout_that_ran_out_ends_a_connection_as_asked() {
        // 131397 (ours>formal): the peer never takes 449 octets that came to
        // it in SYN-RECEIVED, and the program set 723 ms.
        let ended_by = |closed: i64, came: bool, acked: u32, rst: u8| {
            let mut s = plain();
            s.conns[0].tcp.timeout_ms = Some(723);
            let (o, i, a) = (Direction::Out, Direction::In, flag::ACK);
            let mut events = vec![
                ev(&s, 1_000, i, false, 5, 101, flag::SYN | a, 0, &[]),
                ev(&s, 2_000, o, true, 101, 6, a, 449, &[]),
                ev(&s, 2_500, o, false, 101, 6, a, 449, &[]),
                ev(&s, 4_000, i, false, 6, acked, rst | a, 0, &[]),
            ];
            if !came {
                events.remove(2);
            }
            let mut out = outcome(&s, events, EdgeLog::default());
            out.subject[0].states =
                vec![(1_000, TcpState::Established), (closed, TcpState::Closed)];
            user_timeout_ran_out(&out, &s.conns[0], 0, 723)
        };
        let ended = |closed, came, acked| ended_by(closed, came, acked, 0);
        assert!(ended(725_500, true, 101));
        assert!(ended_by(725_500, true, 550, flag::RST), "a reset's ACK");
        assert!(!ended(600_000, true, 101), "control: too early");
        assert!(!ended(725_500, false, 101), "control: it never came");
        assert!(!ended(725_500, true, 550), "control: all acknowledged");
    }

    #[test]
    fn a_window_shut_for_the_user_timeout_ends_a_connection_as_asked() {
        // 300011008313 (ours>linux): the peer's window is shut from 1.210 s
        // on, the program set 567 ms, and Linux refuses our probe's octet.
        let blamed = |timeout_ms: Option<u64>, closed: i64| {
            let mut s = plain();
            s.conns[0].tcp.timeout_ms = timeout_ms;
            let (toward, back, ack) = (Direction::Out, Direction::In, flag::ACK);
            let mut shut = ev(&s, 1_210_170, back, false, 6, 101, ack, 0, &[]);
            let (t, _) = super::super::edge::tcp_at(&shut.frame).unwrap();
            super::super::edge::patch(&mut shut.frame, t, t + 16, t + 14, &[0, 0]);
            let events = vec![
                ev(&s, 1_000, back, false, 5, 101, flag::SYN | ack, 0, &[]),
                shut.clone(),
                ev(&s, 2_211_465, toward, true, 101, 6, ack, 1, &[]),
                ev(&s, 2_212_000, toward, false, 101, 6, ack, 1, &[]),
                crate::monitor::Event {
                    time_us: 2_213_000,
                    ..shut
                },
            ];
            let mut out = outcome(&s, events, EdgeLog::default());
            out.subject[0].states =
                vec![(1_000, TcpState::Established), (closed, TcpState::Closed)];
            out.subject[0].done_at = Some(closed);
            out.subject[0].tx = 1;
            rules(&s, &out).contains(&"incomplete")
        };
        assert!(!blamed(Some(567), 3_211_025));
        assert!(blamed(Some(567), 2_400_000), "control: too early");
        assert!(blamed(None, 3_211_025), "control: no user timeout");
    }

    #[test]
    fn peer_going_silent_with_unacked_data_attributes_hang_to_peer() {
        let s = plain();
        let (o, i, a) = (Direction::Out, Direction::In, flag::ACK);
        let make = |extra: Vec<crate::monitor::Event>| {
            let mut out = outcome(&s, Vec::new(), EdgeLog::default());
            // Past the largest RTO, 120 s, after the last send at 11 s.
            out.elapsed = 140_000_000;
            out.peer_ended = vec![false];
            let sub = &mut out.subject[0];
            sub.states = vec![
                (0, TcpState::Listen),
                (1_000, TcpState::SynReceived),
                (2_000, TcpState::Established),
                (3_000, TcpState::FinWait1),
                (4_000, TcpState::FinWait2),
            ];
            (sub.tx, sub.want, sub.rx) = (10, 10, 90);
            out.peer[0] = Some(crate::app::Report {
                rx: 10,
                tx: 180,
                bad: None,
                err: "none".into(),
            });
            out.events = vec![
                ev(&s, 11_000_000, o, true, 100, 1090, a, 0, &[]),
                ev(&s, 11_000_500, o, false, 100, 1090, a, 0, &[]),
                ev(&s, 11_001_000, i, true, 1090, 100, a, 90, &[]),
            ];
            out.events.extend(extra);
            judge(&s, &out)
        };
        let has_rule = |j: &Judged| {
            j.findings
                .iter()
                .any(|f| f.rule == "peer-stopped-retransmitting" && f.who == Who::Peer)
        };
        assert!(has_rule(&make(Vec::new())));
        // A planted fault of the stack under test (300520000006, ours>lwip).
        let came = |ack: u32| {
            vec![
                ev(&s, 11_001_500, i, false, 1090, 100, a, 90, &[]),
                ev(&s, 11_001_600, o, true, 100, ack, a, 0, &[]),
            ]
        };
        assert!(has_rule(&make(came(1180))), "the ACK was lost");
        assert!(
            !has_rule(&make(came(1179))),
            "control: ours acknowledged less"
        );
        // The ACK of all its octets comes to it, be it in the network's
        // replay of a segment (200003016720, smol>ours).
        let replay = |ack: u32| ev(&s, 11_002_000, o, false, 100, ack, a, 0, &[]);
        assert!(!has_rule(&make(vec![replay(1180)])));
        assert!(has_rule(&make(vec![replay(1170)])), "control: not of all");
        assert!(has_rule(&make(vec![replay(1181)])), "control: never sent");
        let active = ev(&s, 100_000_000, i, true, 1090, 100, a, 90, &[]);
        assert!(
            !has_rule(&make(vec![active])),
            "control: peer still sending"
        );
        let mut lost = replay(1180);
        (lost.sent, lost.dropped) = (true, true);
        assert!(
            has_rule(&make(vec![lost])),
            "an ACK the link dropped acknowledged nothing"
        );
    }

    #[test]
    fn a_peer_that_never_takes_data_in_its_window_is_named() {
        let s = plain();
        let make = |lost: bool, extra: Option<crate::monitor::Event>| {
            let mut out = outcome(&s, Vec::new(), EdgeLog::default());
            out.elapsed = 300_000_000;
            out.peer_ended = vec![false];
            let sub = &mut out.subject[0];
            sub.states = vec![(0, TcpState::Established), (1_000, TcpState::FinWait1)];
            let (o, i, a) = (Direction::Out, Direction::In, flag::ACK);
            out.events = vec![ev(&s, 1_000, i, true, 1090, 100, a, 0, &[])];
            for k in 0..9 {
                let at = 2_000 + (1 << k) * 400_000;
                let mut data = ev(&s, at, o, true, 100, 1090, a | flag::FIN, 14, &[]);
                data.dropped = lost;
                out.events.push(data);
                out.events
                    .push(ev(&s, at + 300, i, true, 1090, 100, a, 0, &[]));
            }
            out.events.extend(extra);
            judge(&s, &out)
        };
        let has_rule = |j: &Judged| {
            j.findings
                .iter()
                .any(|f| f.rule == "peer-refused-data-in-window" && f.who == Who::Peer)
        };
        assert!(has_rule(&make(false, None)));
        let taken = ev(
            &s,
            210_000_000,
            Direction::In,
            true,
            1090,
            115,
            flag::ACK,
            0,
            &[],
        );
        assert!(
            !has_rule(&make(false, Some(taken))),
            "control: the peer took it at last"
        );
        assert!(
            !has_rule(&make(true, None)),
            "control: the link dropped every copy"
        );
    }

    #[test]
    fn packet_too_big_quoting_closed_connection_is_ignored() {
        let make = |closed_before_ptb: bool| {
            let mut s = plain();
            let mut c1 = s.conns[0].clone();
            c1.subject_port += 2;
            c1.peer_port += 2;
            s.conns.push(c1);
            let (p0, q0) = (s.conns[0].subject_port, s.conns[0].peer_port);
            let (p1, q1) = (s.conns[1].subject_port, s.conns[1].peer_port);
            let mut out = outcome(&s, Vec::new(), EdgeLog::default());
            out.subject[1].states = if closed_before_ptb {
                vec![(0, TcpState::Established), (500_000, TcpState::Closed)]
            } else {
                vec![(0, TcpState::Established)]
            };
            let send = |sport: u16, dport: u16| {
                let mut f = peer_segment(sport, dport, flag::ACK, 1460);
                f[20] |= 0x40;
                let (src, dst) = ([f[26], f[27], f[28], f[29]], [f[30], f[31], f[32], f[33]]);
                f[26..30].copy_from_slice(&dst);
                f[30..34].copy_from_slice(&src);
                f
            };
            let qframe = send(p1, q1);
            let ptb = super::super::frames::icmp_error(
                super::super::world::router_ip(false),
                crate::scenarios::subject_ip(false),
                (3, 4),
                1280,
                &qframe[14..],
            );
            let eth = |d, s, p: &[u8]| super::super::frames::ethernet(d, s, p);
            let mk = |time_us, direction, sent, frame| crate::monitor::Event {
                time_us,
                direction,
                sent,
                frame,
                dropped: false,
            };
            out.events = vec![
                mk(100_000, Direction::Out, true, qframe),
                mk(
                    5_800_000,
                    Direction::In,
                    false,
                    eth([2, 0, 0, 0, 0, 1], [2, 0, 0, 0, 0, 9], &ptb),
                ),
                mk(7_000_000, Direction::Out, true, send(p0, q0)),
            ];
            let mut j = Judged::default();
            ptb_rule(&s, &out, &mut j);
            j.findings
                .iter()
                .any(|f| f.rule == "packet-too-big-not-per-route")
        };
        assert!(!make(true));
        assert!(make(false), "control");
    }

    #[test]
    fn packet_too_big_that_tells_the_peer_nothing_is_no_rule_broken() {
        use super::super::{PeerKind, run_sim};
        use crate::suite::Kind;
        let pairing = super::super::Pairing {
            subject: Kind::Ours,
            peer: PeerKind::Sim(Kind::Ours),
        };
        // An MTU of 68 over IPv6 (RFC 8201 4: discard it), and one that
        // quotes a connection a reset had ended at the peer.
        for seed in [903_000_012_521, 903_000_052_799] {
            let (_, judged) = run_sim(
                &generate(seed, 300, &crate::dst::plan::DrawSettings::default()),
                pairing,
                &crate::dst::Shared::default(),
            );
            let found: Vec<_> = judged
                .findings
                .iter()
                .filter(|f| f.rule.starts_with("packet-too-big"))
                .collect();
            assert!(found.is_empty(), "seed {seed}: {found:?}");
        }
    }

    #[test]
    fn non_overlapping_completion_before_overlap_allows_delivery() {
        let mk = |order, late| UdpItem {
            at: 2_036_234,
            udp: Udp::Inbound {
                v6: true,
                to: To::Own,
                size: 15,
                open: true,
                checksum: Checksum::Right,
                fragments: Some(Fragments {
                    size: 8,
                    order,
                    duplicate: None,
                    missing: None,
                    overlap: Some((2, true)),
                    late,
                    odd_middle: false,
                }),
            },
        };
        // Piece 0 [0..8) and overlap piece 3 [8..23) arrive first and complete
        // the datagram without overlap before pieces 2 and 1 arrive.
        assert!(matches!(
            expect(mk(10_996_662_666_512_687_374, Some((1, 45_000_000)))),
            Expect::Either("fragment-overlap6-after-complete", _)
        ));
        // Control: in-order pieces 0 [0..8), 1 [8..16), then overlap 3 [8..23)
        // overlap during reassembly and must be discarded.
        assert!(matches!(
            expect(mk(0, None)),
            Expect::Never("fragment-overlap6", _)
        ));
    }

    #[test]
    fn ipv6_udp_unaddressable_during_dad_is_not_refused() {
        let refused = |v6: bool, at: i64, err: &str| {
            let mut s = plain();
            s.udp = vec![UdpItem {
                at,
                udp: Udp::Outbound {
                    open: true,
                    size: 64,
                    v6,
                },
            }];
            let mut out = outcome(&s, Vec::new(), EdgeLog::default());
            out.udp = vec![super::super::world::UdpSide {
                refused: Some(err.to_owned()),
                ..super::super::world::UdpSide::default()
            }];
            rules(&s, &out).contains(&"udp-send-refused")
        };
        assert!(!refused(true, 500_000, "Unaddressable"));
        assert!(
            refused(true, TENTATIVE_US, "Unaddressable"),
            "control: IPv6 Unaddressable after DAD must be flagged"
        );
        assert!(
            refused(true, 500_000, "WouldBlock"),
            "control: other refusals during DAD must still be flagged"
        );
        assert!(
            refused(false, 500_000, "Unaddressable"),
            "control: IPv4 has no tentative address"
        );
    }

    #[test]
    fn ipv6_short_user_timeout_during_dad_is_not_no_connection() {
        let run = |v6: bool,
                   open_at: i64,
                   timeout_ms: Option<u64>,
                   action_timeout: Option<u64>,
                   closed_at: Option<i64>,
                   syn_ack_at: Option<i64>| {
            let mut s = plain();
            s.conns[0].v6 = v6;
            s.conns[0].open = Open::SubjectConnects;
            s.conns[0].open_at = open_at;
            s.conns[0].tcp.timeout_ms = timeout_ms;
            if let Some(ms) = action_timeout {
                s.conns[0].actions.push(super::super::plan::Action {
                    when: When::At(open_at),
                    act: Act::Set(TcpSetting::Timeout(Some(ms))),
                });
            }
            let events = syn_ack_at.map_or_else(Vec::new, |at| {
                vec![ev(
                    &s,
                    at,
                    Direction::In,
                    false,
                    500,
                    2,
                    flag::SYN | flag::ACK,
                    0,
                    &[],
                )]
            });
            let mut out = outcome(&s, events, EdgeLog::default());
            out.subject[0].states = vec![(open_at, TcpState::SynSent)];
            if let Some(closed) = closed_at {
                out.subject[0].states.push((closed, TcpState::Closed));
                out.subject[0].done_at = Some(closed);
            }
            rules(&s, &out)
        };

        // Positive: short initial user timeout expires during IPv6 DAD
        // (including sub-millisecond open_at rounding).
        assert!(!run(true, 0, Some(500), None, Some(500_000), None).contains(&"no-connection"));
        assert!(!run(true, 6_118, Some(500), None, Some(506_000), None).contains(&"no-connection"));
        // Positive: short timeout configured via action during IPv6 DAD.
        assert!(!run(true, 0, None, Some(400), Some(400_000), None).contains(&"no-connection"));

        // Controls: every planted fault must still be flagged.
        assert!(
            run(false, 0, Some(500), None, Some(500_000), None).contains(&"no-connection"),
            "control: IPv4 has no DAD"
        );
        assert!(
            run(true, 0, Some(5_000), None, Some(500_000), None).contains(&"no-connection"),
            "control: long timeout cannot expire during DAD"
        );
        assert!(
            run(true, 0, Some(800), None, Some(200_000), None).contains(&"no-connection"),
            "control: closed prematurely before the user timeout"
        );
        assert!(
            run(true, 0, Some(500), None, None, None).contains(&"hang"),
            "control: staying open in SYN-SENT is still a hang"
        );
        assert!(
            run(true, 0, Some(500), None, Some(500_000), Some(300_000)).contains(&"no-connection"),
            "control: SYN,ACK arrived before close"
        );
    }
}
