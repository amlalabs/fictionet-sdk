//! The oracles on every run.
//!
//! The outcome (every octet once and in order, the right ends, no hang, no
//! busy poll), every wire rule of [`crate::monitor`] and the stream and PMTU
//! rules here, and what UDP must and must not deliver. What the scenario
//! lets end otherwise (an abort, a
//! forged RST, a hard ICMP error, a closed port, crossing SYNs) is a
//! spoiler, each named with the RFC text that allows it.

use super::frames::Checksum;
use super::plan::{Act, Forge, Icmp, Net, Open, Scenario, To, Udp, UdpItem};
use super::world::{Outcome, SubjectSide, stream_rule, udp_fragment_id, udp_port};
use crate::app::Mode;
use crate::link::Direction;
use crate::monitor::FirstWindow;
use crate::stack::{AckDelay, TcpSetting, TcpState};
use crate::wire::{self, Packet, Tcp, Transport, flag};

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
        first_window: None,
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
    if c.extra.syn_flood.is_some() && reset_peer(out, c) {
        v.push((
            "listener-cookie-reset",
            "RFC 4987 3.6 (a SYN cookie names the peer's ISN, so an ACK that overtakes the first is not one); Linux cookie_v4_check checks SEG.SEQ - 1 the same way",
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
        // Round 11: a renege drops two segments.
        || c.extra.renege.is_some()
        // Round 13: the connection's own losses, and a peer's RSTs lost.
        || c.extra.lose.is_some()
        || c.extra.rst_hold_us.is_some()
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

/// The octets of the peer's data the stack under test acknowledged on `c`:
/// how far its ACKs reached past the first one of the connection, less the
/// peer's FIN.
fn acknowledged(out: &Outcome, c: &super::plan::Conn) -> u64 {
    let mut first = None;
    let mut reached = 0;
    let mut fins = Vec::new();
    let own = segments_of(out, |f| !super::world::of_other_ports(f, c));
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
            if class == Class::Stuck
                && let Some(f) =
                    syn_never_sent(s, out, i).or_else(|| peer_stopped_retransmitting(s, out, i))
            {
                j.findings.push(f);
            }
        } else if class == Class::Stuck
            && !(spoil.iter().any(|(r, _)| *r == "dad-duplicate")
                || stuck_allowed(side, out.peer_ended[i]))
            // A listener a flood took may be back in LISTEN while the peer
            // waits on a SYN cookie whose ACK was lost (RFC 4987 3.6).
            && !(side.state() == Some(TcpState::Listen)
                && spoil.iter().any(|(r, _)| *r == "listener-taken"))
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
/// stack under test's address a duplicate: "the address ... MUST NOT be
/// assigned to the interface" (`Host.OwnOnlyAssigned`), so nothing is sent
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
const REASSEMBLY_US: i64 = 60_000_000;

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

/// Whether the reassembly of UDP item `i` may have been given up before its
/// timeout to make room: while it was unfinished, a fragment of another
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
fn may_be_evicted(s: &Scenario, out: &Outcome, i: usize, v6: bool) -> bool {
    let id = udp_fragment_id(s, i);
    let id = if v6 { id } else { id & 0xffff };
    let data_max = fictionet_layer_ip::data_in(
        fictionet_stack::reassembly_arena(9000),
        fictionet_layer_ip::SLOTS,
    );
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
                    name.clone(),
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
                        && !may_be_evicted(s, out, i, v6)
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
                    && !out.real_time
                    && fragments.is_some()
                    && may_be_evicted(s, out, i, v6);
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
    if c.open != Open::SubjectListens
        || !side.entered(TcpState::Listen)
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
/// RFC 6298 60 s maximum RTO without retransmitting, probing or aborting.
fn peer_stopped_retransmitting(s: &Scenario, out: &Outcome, i: usize) -> Option<Finding> {
    const SILENCE_US: i64 = 65_000_000;
    let c = &s.conns[i];
    let side = &out.subject[i];
    if !side.synchronized() || side.aborted_in.is_some() || out.peer_ended[i] {
        return None;
    }
    let seq_lt = |a: u32, b: u32| (b.wrapping_sub(a) as i32) > 0;
    let mut peer_last_tx: Option<i64> = None;
    let mut peer_max_end: Option<u32> = None;
    let mut subject_max_ack: Option<u32> = None;
    for e in out.events.iter().filter(|e| e.sent) {
        let Some(Packet::Ip(ip)) = wire::parse(&e.frame).map(|f| f.packet) else {
            continue;
        };
        let Transport::Tcp(t) = ip.transport else {
            continue;
        };
        if e.direction == Direction::In && t.sport == c.peer_port && t.dport == c.subject_port {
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
            if t.has(flag::RST) {
                return None;
            }
            if t.has(flag::ACK)
                && !t.has(flag::SYN)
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
    if !seq_lt(ack, max_end) || out.elapsed - last_tx <= SILENCE_US {
        return None;
    }
    Some(finding(
        "peer-stopped-retransmitting",
        "RFC 9293 3.8.1 (retransmission), 3.8.6.1 (zero-window probing), RFC 6298 2.5 (RTO at most 60 s)",
        Level::Must,
        Who::Peer,
        format!("conn {i}"),
        format!(
            "the peer left octets up to {max_end} unacknowledged past {ack} and sent nothing after {last_tx} us (silent for {} ms)",
            (out.elapsed - last_tx) / 1000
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
    // Per side: [the quoted connection's MUST, another connection's SHOULD].
    let mut flagged = [[false; 2]; 2];
    // Per (sender_is_in, sport, dport): (SND.UNA, SND.NXT) as seen by that
    // sender, used for the RFC 5927 4.1 in-window sequence check on quoted ICMP errors.
    let mut flight: std::collections::BTreeMap<(bool, u16, u16), FlightWindow> =
        std::collections::BTreeMap::new();
    for e in &out.events {
        let Some(f) = wire::parse(&e.frame) else {
            continue;
        };
        let Packet::Ip(ip) = &f.packet else { continue };
        if !e.sent {
            if let Transport::Tcp(t) = &ip.transport {
                if t.has(flag::ACK) {
                    let receiver = super::world::other(e.direction);
                    let key = (receiver == Direction::In, t.dport, t.sport);
                    let entry = flight.entry(key).or_insert((None, None));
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
                    let closed = who == Direction::Out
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
        let key = (e.direction == Direction::In, t.sport, t.dport);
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
        if !df || flagged[side] == [true, true] {
            continue;
        }
        let sender = e.direction;
        let late = |k: &&Told| e.time_us > k.at + 1_000_000 && ip.total_len > k.mtu;
        let own = (t.sport, t.dport);
        // A Packet Too Big that quoted this connection comes first: ignoring
        // it breaks the MUST, whatever one quoting another connection says,
        // and a SHOULD flagged first must not hide it (300001417433).
        let quoted = told
            .iter()
            .filter(|k| k.who == sender && k.dst == ip.dst && late(k))
            .min_by_key(|k| k.ports != own);
        if let Some(&Told { at, mtu, ports, .. }) = quoted
            && !flagged[side][usize::from(ports != own)]
        {
            let same = ports == own;
            flagged[side][usize::from(!same)] = true;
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
fn renege_rule(s: &Scenario, out: &Outcome, j: &mut Judged) -> Vec<Direction> {
    let mut blocks: std::collections::BTreeMap<(u16, u16), Vec<(u32, u32)>> =
        std::collections::BTreeMap::new();
    let mut found = Vec::new();
    for e in out.events.iter().filter(|e| e.sent) {
        let Some(f) = wire::parse(&e.frame) else {
            continue;
        };
        let Packet::Ip(ip) = f.packet else { continue };
        let Transport::Tcp(t) = ip.transport else {
            continue;
        };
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

/// A TCP segment of a run: (time, direction, sent, dropped, segment).
type Segment = (i64, Direction, bool, bool, Tcp);

/// The TCP segments of a run.
fn segments(out: &Outcome) -> Vec<Segment> {
    segments_of(out, |_| true)
}

/// Those of the frames `keep` takes.
fn segments_of(out: &Outcome, keep: impl Fn(&[u8]) -> bool) -> Vec<Segment> {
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
const fn ports(c: &super::plan::Conn, d: Direction) -> (u16, u16) {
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
                if fin && rx < tx && !spoiled {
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
                // The last frame on the 4-tuple before the RST: a SYN
                // delivered to the stack under test, with nothing sent since.
                let last = segs[..n].iter().rev().find(|(_, d2, sent2, _, u)| {
                    ((!*sent2 && *d2 == Direction::In) || (*sent2 && *d2 == Direction::Out))
                        && ((u.sport, u.dport) == (t.dport, t.sport)
                            || (u.sport, u.dport) == (t.sport, t.dport))
                });
                let Some((_, Direction::In, false, _, u)) = last else {
                    continue;
                };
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
                if !t.has(flag::ACK) || t.ack != u.seq.wrapping_add(1) {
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
            // The data delivered to the receiver while its last ACK offered
            // an open window, and how far past the ISN it reaches with no
            // hole. A zero-window probe the receiver drops is no data it
            // owes an ACK for (RFC 9293 3.8.6.1; fan-out 2026-11-30,
            // 13476935, 13653766).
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
            let shift = match (syn_of(sender), syn_of(super::world::other(sender))) {
                (Some(w), Some(_)) => u32::from(w.min(14)),
                _ => 0,
            };
            // One pass, each segment judged by those before it: the window
            // of the receiver's last ACK, and the sender's SND.UNA and
            // MAX.SND.WND as the ACKs it was delivered set them (the scans
            // of every earlier segment made a seed of 9830495 take hours).
            let mut data: Vec<&Tcp> = Vec::new();
            let (mut window_open, mut una, mut max_wnd) = (true, None::<u32>, 0u32);
            for (_, d, sent, _, t) in &segs {
                let delivered = !*sent && *d == sender && mine(t);
                if delivered && !t.payload.is_empty() && window_open {
                    let stale = una.is_some_and(|una| {
                        (una.wrapping_sub(max_wnd).wrapping_sub(t.ack) as i32) > 0
                    });
                    if !stale {
                        data.push(t);
                    }
                }
                if *sent && *d != sender && (t.dport, t.sport) == sp && t.has(flag::ACK) {
                    window_open = t.window > 0;
                }
                if delivered && t.has(flag::ACK) && !t.has(flag::RST) {
                    una = Some(una.map_or(t.ack, |x| {
                        if (t.ack.wrapping_sub(x) as i32) > 0 {
                            t.ack
                        } else {
                            x
                        }
                    }));
                    // A SYN's window is never scaled (RFC 7323 2.2).
                    let wnd = u32::from(t.window) << if t.has(flag::SYN) { 0 } else { shift };
                    max_wnd = max_wnd.max(wnd);
                }
            }
            let mut ranges: Vec<(u32, u32)> = data
                .iter()
                .filter_map(|t| {
                    let a = rel(t.seq, isn)?;
                    Some((a, a.saturating_add(t.payload.len() as u32)))
                })
                .collect();
            ranges.sort_unstable();
            let mut cover = 1u32;
            for (a, b) in ranges {
                if a <= cover {
                    cover = cover.max(b);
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
                            && rel(t.seq, isn).is_some_and(|q| q < cover)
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
/// the owner chose Linux's way and takes it), or an IPv6 datagram of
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
                // The owner's choice, as Linux: take it, and leave
                // TS.Recent alone (deferred-work 2026-11-29).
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
    if let Some(f) = stopped(out) {
        j.findings.push(f);
        return j;
    }
    tcp_checks(s, out, &mut j);
    udp_checks(s, out, &mut j);
    ptb_rule(s, out, &mut j);
    let mut reneged = renege_rule(s, out, &mut j);
    reneged.extend(round11_rules(s, out, &mut j));
    round13_rules(s, out, &mut j);
    j.findings.extend(super::gaps::round14_rules(s, out));
    dad_rules(s, out, &mut j);
    for v in &out.violations {
        // A receiver that dropped SACKed data owes no ACK for it.
        if v.rule == "ack-delay" && reneged.contains(&v.sender) {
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
                    "wire".into(),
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
            "the no-hangs clause (base/core/verification/LayerNoHangs.lean, NoHangs)",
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
    fn a_packet_too_big_ignored_on_its_own_connection_is_flagged_after_another_one() {
        // 300001417433 (ours>smol): smoltcp keeps sending 1500-octet
        // packets after a Packet Too Big of 1400 quoting its connection A.
        // Its first late packet is on connection B (the estimate SHOULD be
        // the route's); the later ones on A break the MUST and must be
        // flagged too, or the hang they cause goes to the stack under test.
        let quoted = peer_segment(40001, 30001, flag::ACK, 1460)[14..].to_vec();
        let ptb = super::super::frames::icmp_error(
            super::super::world::router_ip(false),
            crate::scenarios::peer_ip(false),
            (3, 4),
            1400,
            &quoted,
        );
        let out = Outcome {
            events: vec![
                crate::monitor::Event {
                    time_us: 100,
                    direction: Direction::Out,
                    sent: false,
                    frame: super::super::frames::ethernet(
                        [2, 0, 0, 0, 0, 9],
                        [2, 0, 0, 0, 0, 2],
                        &ptb,
                    ),
                    dropped: false,
                },
                peer_sent(1_200_000, peer_segment(40003, 30003, flag::ACK, 1460)),
                peer_sent(2_000_000, peer_segment(40001, 30001, flag::ACK, 1460)),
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
            peer_ended: vec![true; s.conns.len()],
            events,
            edge: vec![log],
            ..Outcome::default()
        }
    }

    fn rules(s: &Scenario, out: &Outcome) -> Vec<&'static str> {
        judge(s, out).findings.iter().map(|f| f.rule).collect()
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
        let syn = ev_port(
            &s,
            0,
            Direction::In,
            false,
            Some(60_001),
            77,
            0,
            flag::SYN,
            0,
            &[],
        );
        let rst = |flags, seq, ack| {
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
            rules(&s, &outcome(&s, vec![syn.clone(), r], log.clone()))
        };
        assert!(rst(flag::RST, 0, 0).contains(&"syn-reset-form"));
        // 11000290 (smol>ours): a half-open row the stack ends itself sends
        // <SEQ=SND.NXT><ACK=SYN+1>; the peer in SYN-SENT checks only the ACK
        // (RFC 9293 3.10.7.3), so the sequence number is not judged.
        assert!(!rst(flag::RST | flag::ACK, 5, 78).contains(&"syn-reset-form"));
        assert!(rst(flag::RST | flag::ACK, 0, 79).contains(&"syn-reset-form"));
        assert!(!rst(flag::RST | flag::ACK, 0, 78).contains(&"syn-reset-form"));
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
            &outcome(&s, vec![syn.clone(), syn_ack, abort.clone()], log.clone()),
        );
        assert!(!found.contains(&"syn-reset-form"), "{found:?}");
        // 11001182: the SYN,ACK waited for the neighbour's address when the
        // ABORT came; the RST <SEQ=SND.NXT><CTL=RST> went out alone.
        let mut out = outcome(&s, vec![syn.clone(), abort], log);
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
        let mut out = outcome(&s, vec![syn.clone(), abort_ack], EdgeLog::default());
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
        assert!(stream(&events).is_empty(), "{:?}", stream(&events));
        // Control: a wrong octet after it is still found.
        events.push(data(50, 200, 10, true));
        let found = stream(&events);
        assert!(found.iter().any(|v| v.rule == "stream-octets"), "{found:?}");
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
        // Taking it is the owner's choice (Linux's; deferred-work
        // 2026-11-29: "missing TSopt after agreement: accept, don't update
        // TS.Recent"): a note, no finding (smoke seed 18999008).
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
    fn evicted_fragmented_udp_is_not_udp_delivery_failure() {
        use super::super::frames::Checksum;
        use super::super::plan::{Fragments, To, Udp, UdpItem};
        let mut s = plain();
        s.udp.push(UdpItem {
            at: 28,
            udp: Udp::Inbound {
                v6: false,
                to: To::Own,
                size: 41,
                open: true,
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
            !rules(&s, &out).contains(&"udp-delivery"),
            "evicted out-of-order fragmented UDP datagram must not flag udp-delivery"
        );
        // Control: with no competing fragments, a missing UDP delivery still flags.
        out.fragments_in = vec![
            (28, src, dst, id, 16, 16, true),
            (178, src, dst, id, 0, 16, true),
        ];
        assert!(rules(&s, &out).contains(&"udp-delivery"));
    }

    #[test]
    fn peer_going_silent_with_unacked_data_attributes_hang_to_peer() {
        let s = plain();
        let make = |extra: Option<crate::monitor::Event>| {
            let mut out = outcome(&s, Vec::new(), EdgeLog::default());
            out.elapsed = 120_000_000;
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
            let (o, i, a) = (Direction::Out, Direction::In, flag::ACK);
            out.events = vec![
                ev(&s, 11_000_000, o, true, 100, 1090, a, 0, &[]),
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
        assert!(has_rule(&make(None)));
        let active = ev(
            &s,
            100_000_000,
            Direction::In,
            true,
            1090,
            100,
            flag::ACK,
            90,
            &[],
        );
        assert!(
            !has_rule(&make(Some(active))),
            "control: peer still sending"
        );
        let acked = ev(
            &s,
            11_002_000,
            Direction::Out,
            true,
            100,
            1180,
            flag::ACK,
            0,
            &[],
        );
        assert!(
            !has_rule(&make(Some(acked))),
            "control: all peer data ACKed"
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
}
