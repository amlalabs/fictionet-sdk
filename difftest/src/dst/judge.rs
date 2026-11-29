//! The oracles on every run.
//!
//! The outcome (every octet once and in order, the right ends, no hang, no
//! busy poll), every wire rule of [`crate::monitor`] and the stream and PMTU
//! rules here, and what UDP must and must not deliver. What the scenario
//! lets end otherwise (an abort, a
//! forged RST, a hard ICMP error, a closed port, crossing SYNs) is a
//! spoiler, each named with the RFC text that allows it.

use super::frames::Checksum;
use super::plan::{Act, Forge, Icmp, Net, Open, Scenario, Udp, UdpItem};
use super::world::{Outcome, SubjectSide, stream_rule};
use crate::app::Mode;
use crate::link::Direction;
use crate::stack::{AckDelay, TcpSetting, TcpState};
use crate::wire::{self, Packet, Transport};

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
    /// Notes (wire rules that are not requirements), by rule.
    pub notes: Vec<&'static str>,
}

const fn finding(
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
    }
}

const fn hard_icmp(icmp: Icmp, v6: bool) -> bool {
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
    if side.closing_before_fin {
        v.push((
            "unread-at-closing",
            "RFC 9293 3.10.3 (RECEIVE in LAST-ACK, CLOSING, TIME-WAIT: \"connection closing\")",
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
    if c.open == Open::Simultaneous {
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
        || c.actions.iter().any(|a| matches!(a.act, Act::PauseRead(_)));
    let delayed_ack_outlasts_timeout = side.synchronized()
        && side.state() == Some(TcpState::Closed)
        && matches!((user_timeout, c.peer.tcp.ack_delay),
            (Some(timeout), AckDelay::Ms(delay)) if timeout < delay);
    if ((user_timeout.is_some() || keep_alive) && lossy) || delayed_ack_outlasts_timeout {
        v.push((
            "give-up",
            "RFC 9293 3.8.3 (user timeout), RFC 1122 4.2.3.6 (keep-alive)",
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
                        .is_some_and(|f| f & (wire::flag::SYN | wire::flag::RST) != 0)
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
            _ => {}
        }
    }
    v.sort_unstable();
    v.dedup();
    v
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
    let sender_wrong = |d: Direction| stream.iter().any(|v| v.sender == d);
    for v in &stream {
        j.findings.push(finding(
            v.rule,
            "RFC 9293 3.4",
            Level::Must,
            if v.sender == Direction::Out {
                Who::Subject
            } else {
                Who::Peer
            },
            "wire".into(),
            v.detail.clone(),
        ));
    }
    for i in 0..s.conns.len() {
        let side = &out.subject[i];
        let item = format!("conn {i}");
        let spoil = spoilers(s, out, i);
        let class = classify(s, out, i);
        let peer = out.peer[i].as_ref();
        // Every octet read is the stream's, in order, once.
        if let Some(bad) = side.bad
            && !sender_wrong(Direction::In)
        {
            j.findings.push(finding(
                "octets-read",
                "RFC 9293 3.10.7.4 seventh step (text in order, once)",
                Level::Must,
                Who::Subject,
                item.clone(),
                format!("octet {bad} read was not the peer's"),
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
                    Who::Either,
                    item.clone(),
                    format!("the peer read {} octets of {} sent", p.rx, side.tx),
                ));
            }
            if side.rx > p.tx && !matches!(s.conns[i].peer.mode, Mode::Echo) {
                j.findings.push(finding(
                    "octets-invented",
                    "RFC 9293 3.4",
                    Level::Must,
                    Who::Either,
                    item.clone(),
                    format!("read {} octets of the {} the peer sent", side.rx, p.tx),
                ));
            }
        }
        // Linux's application that never reported says nothing about the
        // octets: only the stack under test's side is judged then.
        let unreported = out.real_time && peer.is_none() && side.synchronized();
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
                let slow = class == Class::Stuck && moving(out, s, i);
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
        } else if class == Class::Stuck && !stuck_allowed(side, out.peer_ended[i]) {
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
        }
        if s.conns[i].open == Open::ClosedPort && side.synchronized() {
            j.findings.push(finding(
                "closed-port-synchronized",
                "RFC 9293 3.10.7.1",
                Level::Must,
                Who::Either,
                item.clone(),
                "synchronized with a port nobody listens on".into(),
            ));
        }
        if let Some(e) = &side.open_error {
            j.findings.push(finding(
                "open-error",
                "RFC 9293 3.10.1",
                Level::Should,
                Who::Subject,
                item.clone(),
                format!("OPEN refused: {e}"),
            ));
        }
        j.classes.push((class, spoil));
    }
}

/// Whether connection `i` carried data in the last 5 s of the run.
fn moving(out: &Outcome, s: &Scenario, i: usize) -> bool {
    let c = &s.conns[i];
    out.events
        .iter()
        .rev()
        .take_while(|e| e.time_us > out.elapsed - 5_000_000)
        .any(|e| {
            e.sent
                && wire::parse(&e.frame).is_some_and(|f| match f.packet {
                    Packet::Ip(ip) => match ip.transport {
                        Transport::Tcp(t) => {
                            !t.payload.is_empty()
                                && (t.sport == c.subject_port || t.dport == c.subject_port)
                        }
                        _ => false,
                    },
                    _ => false,
                })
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
            return Expect::Never(
                "fragment-overlap6",
                "RFC 5722 4 / RFC 8200 4.5 (overlapping fragments: discard the whole datagram)",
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

#[allow(
    clippy::too_many_lines,
    reason = "the checks of each UDP item, in order"
)]
fn udp_checks(s: &Scenario, out: &Outcome, j: &mut Judged) {
    let after_mtu = |at: i64| {
        out.mtu_changes
            .iter()
            .any(|(t, m)| *t <= at + 1_000_000 && *m < s.mtu)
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
        match item.udp {
            Udp::Inbound {
                open,
                checksum,
                fragments,
                v6,
                size,
            } => {
                let who = if out.real_time {
                    Who::Peer
                } else {
                    Who::Subject
                };
                match expect(*item) {
                    Expect::Once if delivered != 1 => j.findings.push(finding(
                        "udp-delivery",
                        "RFC 768, RFC 791 3.2, RFC 8200 4.5",
                        Level::Must,
                        who,
                        name.clone(),
                        format!(
                            "delivered {delivered} times, once expected ({:?})",
                            item.udp
                        ),
                    )),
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
                    Expect::Either(..) if delivered > 1 => j.findings.push(finding(
                        "udp-delivered-twice",
                        "RFC 768",
                        Level::Must,
                        who,
                        name.clone(),
                        format!("delivered {delivered} times ({:?})", item.udp),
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
                if !out.real_time && !open && !tentative {
                    if valid && complete && !limited && !u.port_unreachable && size + 48 <= 1500 {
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
                            name.clone(),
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
                if refused && fits {
                    j.findings.push(finding(
                        "udp-send-refused",
                        "RFC 768",
                        Level::Must,
                        Who::Subject,
                        name.clone(),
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
fn ptb_rule(out: &Outcome, j: &mut Judged) {
    let mut told: Vec<Told> = Vec::new();
    let mut flagged = [false; 2];
    for e in &out.events {
        let Some(f) = wire::parse(&e.frame) else {
            continue;
        };
        let Packet::Ip(ip) = &f.packet else { continue };
        if !e.sent {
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
                    let Some(p) = quoted.get(v.header..v.header + 4) else {
                        continue;
                    };
                    if quoted_len <= mtu || v.protocol != 6 {
                        continue;
                    }
                    let ports = (
                        u16::from_be_bytes([p[0], p[1]]),
                        u16::from_be_bytes([p[2], p[3]]),
                    );
                    // The receiver of the delivered frame: `In` reaches the
                    // stack under test, which sends `Out`.
                    let who = if e.direction == Direction::In {
                        Direction::Out
                    } else {
                        Direction::In
                    };
                    let floor = if v6 { 1280 } else { 576 };
                    told.push(Told {
                        who,
                        at: e.time_us,
                        mtu: mtu.max(floor),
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
        let df = ip.src.is_ipv6() || ip.dont_fragment;
        let side = usize::from(e.direction == Direction::In);
        if !df || flagged[side] {
            continue;
        }
        let sender = e.direction;
        let late = |k: &&Told| e.time_us > k.at + 1_000_000 && ip.total_len > k.mtu;
        if let Some(&Told { at, mtu, ports, .. }) = told
            .iter()
            .find(|k| k.who == sender && k.dst == ip.dst && late(k))
        {
            let same = ports == (t.sport, t.dport);
            flagged[side] = true;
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
                "wire".into(),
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
fn renege_rule(out: &Outcome, j: &mut Judged) -> Vec<Direction> {
    let mut blocks: std::collections::HashMap<(u16, u16), Vec<(u32, u32)>> =
        std::collections::HashMap::new();
    let mut found = Vec::new();
    for e in out.events.iter().filter(|e| e.sent) {
        let Some(f) = wire::parse(&e.frame) else {
            continue;
        };
        let Packet::Ip(ip) = f.packet else { continue };
        let Transport::Tcp(t) = ip.transport else {
            continue;
        };
        if !t.has(wire::flag::ACK) || t.has(wire::flag::RST) || found.contains(&e.direction) {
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
                "wire".into(),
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

/// A connection that reached the frame cap. The run stopped there, so it is
/// the run's only finding: the other rules would judge a cut run.
fn flood_rule(out: &Outcome) -> Option<Finding> {
    let f = out.flood?;
    Some(finding(
        "frame-flood",
        "the harness's rule: a connection sending past world::FRAME_CAP frames is in a loop",
        Level::Must,
        Who::Either,
        format!("conn {}", f.conn),
        format!(
            "at {} us: {} frames on this connection ({} from the stack under test, {} from the peer); the run stopped",
            f.at,
            f.subject + f.peer,
            f.subject,
            f.peer
        ),
    ))
}

/// Judges one run.
#[must_use]
#[allow(clippy::too_many_lines, reason = "every rule of a run, in order")]
pub fn judge(s: &Scenario, out: &Outcome) -> Judged {
    let mut j = Judged::default();
    if out.subject.is_empty() && !s.conns.is_empty() {
        j.findings.push(finding(
            "peer-start",
            "",
            Level::Must,
            Who::Peer,
            "run".into(),
            format!("{:?}", out.peer_error.first()),
        ));
        return j;
    }
    if let Some(f) = flood_rule(out) {
        j.findings.push(f);
        return j;
    }
    tcp_checks(s, out, &mut j);
    udp_checks(s, out, &mut j);
    ptb_rule(out, &mut j);
    let reneged = renege_rule(out, &mut j);
    for v in &out.violations {
        // A receiver that dropped SACKed data owes no ACK for it.
        if v.rule == "ack-delay" && reneged.contains(&v.sender) {
            continue;
        }
        if v.must() {
            j.findings.push(finding(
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
                "wire".into(),
                format!("at {} us: {}", v.time_us, v.detail),
            ));
        } else {
            j.notes.push(v.rule);
        }
    }
    if out.busy_poll {
        j.findings.push(finding(
            "busy-poll",
            "the harness's rule: poll_at asks for the same moment again with nothing to do",
            Level::Must,
            Who::Subject,
            "run".into(),
            format!(
                "from {:?} us, poll_at asked to run again at once over 2000 times with nothing sent",
                out.busy_poll_at
            ),
        ));
    }
    if !out.real_time {
        for (seq, times) in &out.flat_backoff {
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
    use super::super::plan::generate;
    use super::super::world::Injected;
    use super::*;

    /// A default-profile scenario whose first connection is a passive open
    /// with no spoiler of its own, and an outcome where the stack under
    /// test stays in LISTEN and the peer's connect is over.
    fn listener_left_listening() -> (Scenario, Outcome) {
        for seed in 8_000_001..8_010_000 {
            let s = generate(seed, 300);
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
                peer_ended: vec![true; n],
                ..Outcome::default()
            };
            if spoilers(&s, &out, 0).is_empty() {
                return (s, out);
            }
        }
        unreachable!("no passive open without spoilers")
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
}
