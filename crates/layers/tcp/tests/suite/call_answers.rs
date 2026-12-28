//! What a call of the application is answered: each error only for its
//! cause, and a RECEIVE exactly the octets ready, up to the count asked for.
//!
//! What a connection is and how it ended is followed here from the calls,
//! the segments and STATUS. The octets ready and queued are checked against
//! the acknowledgment numbers on the wire.

use crate::common::two_hosts::{BYTES, Did, PLACES, Seen, World};
use crate::common::{F_ACK, F_RST, flags_of};
use fictionet_core::Address;
use fictionet_interface_streams::tcp::{
    TcpError, TcpHostAnswer, TcpHostCall, TcpName, TcpState, TcpStatus,
};
use fictionet_layer_tcp::RESETS;
use std::collections::BTreeMap;

/// The last connection of a place.
#[derive(Clone, Default)]
pub(super) struct Place {
    pub(super) name: Option<TcpName>,
    /// The application holds the name: not released, aborted or settled.
    pub(super) held: bool,
    /// CLOSE was taken.
    pub(super) shut: bool,
    /// The peer acknowledged this end's SYN. A CLOSE in SYN-RECEIVED enters
    /// FIN-WAIT-1 before that.
    pub(super) met: bool,
    /// What a RECEIVE is told once the connection ended and all was read.
    pub(super) end: Vec<TcpError>,
    /// What it was told.
    pub(super) told: Option<TcpError>,
    pub(super) ends: Option<(Address, u16, Address, u16)>,
    /// An ACK number sent, less the octets received by then.
    pub(super) received_base: Option<u32>,
    /// Octets SEND took on this connection.
    pub(super) written: u32,
    /// An ACK number that arrived, less the octets it left acknowledged.
    pub(super) acked_base: Option<u32>,
    /// Octets RECEIVE gave.
    pub(super) given: u32,
}

pub(super) type Tally = BTreeMap<String, u64>;

pub(super) fn word(s: &[u8], at: usize) -> u32 {
    u32::from_be_bytes([s[at], s[at + 1], s[at + 2], s[at + 3]])
}

pub(super) fn ports(s: &[u8]) -> (u16, u16) {
    (
        u16::from_be_bytes([s[0], s[1]]),
        u16::from_be_bytes([s[2], s[3]]),
    )
}

const fn ends_of(s: &TcpStatus) -> (Address, u16, Address, u16) {
    (
        s.local_address,
        s.local_port,
        s.remote_address,
        s.remote_port,
    )
}

pub(super) const fn opening(s: Option<TcpState>) -> bool {
    matches!(
        s,
        None | Some(TcpState::Listen | TcpState::SynSent | TcpState::SynReceived)
    )
}

/// The answer to a call on a name, with what the host held before it.
fn check_named(p: &Place, b: &Seen, call: TcpHostCall, name: TcpName, answer: TcpHostAnswer) {
    use TcpHostAnswer::{Received, Refused, Status, Taken};
    let gone = Refused(TcpError::ConnectionDoesNotExist);
    if name.row >= PLACES || !p.held || p.name != Some(name) {
        assert_eq!(
            answer, gone,
            "{call:?}: a name the application does not hold"
        );
        return;
    }
    let state = b.states[name.row];
    let status = b.status[name.row];
    let ready = b.unread[name.row];
    match call {
        TcpHostCall::SendWritten { count, .. } => {
            let right = match (state, status) {
                (None, _) => gone,
                (Some(TcpState::Listen), _) => Refused(TcpError::RemoteSocketUnspecified),
                _ if p.shut => Refused(TcpError::ConnectionClosing),
                (_, Some(s)) if s.queued + count > BYTES => {
                    Refused(TcpError::InsufficientResources)
                }
                _ => Taken,
            };
            assert_eq!(answer, right, "{call:?} in {state:?}");
        }
        TcpHostCall::ReceiveRead { count, .. } => {
            if ready > 0 {
                assert_eq!(answer, Received(count.min(ready)));
            } else if status.is_some_and(|s| s.closed_there) {
                assert_eq!(answer, Refused(TcpError::ConnectionClosing));
            } else if state.is_some() {
                assert_eq!(answer, Received(0));
            } else {
                let Refused(e) = answer else {
                    panic!("{call:?} on an ended connection: {answer:?}")
                };
                assert!(p.end.contains(&e), "{e:?}, not one of {:?}", p.end);
                assert!(p.told.is_none_or(|t| t == e), "two ends were told");
            }
        }
        TcpHostCall::Close { .. } => {
            let right = match state {
                None => gone,
                _ if p.shut => Refused(TcpError::ConnectionClosing),
                _ => Taken,
            };
            assert_eq!(answer, right, "{call:?} in {state:?}");
        }
        TcpHostCall::Release { .. } | TcpHostCall::Set { .. } => {
            assert_eq!(answer, if state.is_none() { gone } else { Taken });
        }
        TcpHostCall::Abort { .. } => {
            // A TIME-WAIT whose time is over may end at the call.
            let over = state.is_none() || (state == Some(TcpState::TimeWait) && answer == gone);
            assert_eq!(answer, if over { gone } else { Taken });
        }
        TcpHostCall::Status { .. } => match state {
            None => assert_eq!(answer, gone),
            Some(_) => assert_eq!(Some(answer), status.map(Status)),
        },
        _ => unreachable!("an OPEN has no name"),
    }
}

/// What an OPEN asked for, and the causes to refuse it that the host shows.
struct Open {
    row: usize,
    /// The local and the remote port, of an active OPEN.
    pair: Option<(u16, u16)>,
    causes: Vec<TcpError>,
}

fn open_of(places: &[Place], b: &Seen, call: TcpHostCall) -> Open {
    let mut causes = Vec::new();
    let (row, pair) = match call {
        TcpHostCall::OpenActive {
            row,
            local_address,
            local_port,
            remote_address,
            remote_port,
        } => {
            let Address::V4(r) = remote_address else {
                unreachable!("the driver opens IPv4")
            };
            let r = u32::from_be_bytes(r);
            if local_port == 0 {
                causes.push(TcpError::ConnectionIllegal);
            }
            if r == 0 || remote_port == 0 {
                causes.push(TcpError::RemoteSocketUnspecified);
            }
            if (0xe000_0000..0xf000_0000).contains(&r) || r == u32::MAX {
                causes.push(TcpError::InvalidRemote);
            }
            let pair = (local_address, local_port, remote_address, remote_port);
            let same = |at: usize| {
                !matches!(b.states[at], None | Some(TcpState::Listen))
                    && places[at].ends == Some(pair)
            };
            if (0..PLACES).any(same) {
                causes.push(TcpError::ConnectionAlreadyExists);
            }
            (row, Some((local_port, remote_port)))
        }
        TcpHostCall::OpenPassive { row, .. } => (row, None),
        _ => unreachable!("not an OPEN"),
    };
    match b.states.get(row) {
        None => causes.push(TcpError::InsufficientResources),
        Some(None) => {}
        Some(Some(TcpState::Listen)) => causes.push(if pair.is_some() {
            TcpError::InsufficientResources
        } else {
            TcpError::RemoteSocketUnspecified
        }),
        Some(Some(_)) => causes.push(TcpError::ConnectionAlreadyExists),
    }
    Open { row, pair, causes }
}

/// The cause of an "insufficient resources" that shows only in what the host
/// still owes: the reports and the segments it gives next.
fn owed_cause(w: &mut World, h: usize, open: &Open) -> &'static str {
    let mut report = false;
    while let Some(r) = w.pull_report(h) {
        report |= r.name.row == open.row;
    }
    let mut resets = 0;
    let mut reply = false;
    while let Some(s) = w.send_one(h) {
        if flags_of(&s) & F_RST == 0 {
            w.wire[1 - h].push_back(s);
        } else {
            resets += 1;
            reply |= Some(ports(&s)) == open.pair;
        }
    }
    if report {
        "a report waits"
    } else if reply {
        "a reply for the pair waits"
    } else {
        assert!(resets > RESETS, "an OPEN refused without a cause");
        "a reset has no room"
    }
}

/// The answer to an OPEN.
fn check_open(
    w: &mut World,
    h: usize,
    open: &Open,
    call: TcpHostCall,
    answer: TcpHostAnswer,
    tally: &mut Tally,
) {
    let causes = &open.causes;
    match answer {
        TcpHostAnswer::Named(n) => {
            assert!(causes.is_empty(), "{call:?} opened in spite of {causes:?}");
            assert_eq!(n.row, open.row);
            while let Some(r) = w.pull_report(h) {
                assert_ne!(r.name.row, open.row, "a report was lost: {r:?}");
            }
        }
        TcpHostAnswer::Refused(e) if causes.contains(&e) => {}
        TcpHostAnswer::Refused(TcpError::InsufficientResources) => {
            let cause = owed_cause(w, h, open);
            *tally.entry(format!("open: {cause}")).or_default() += 1;
        }
        _ => panic!("{call:?}: {answer:?}, causes {causes:?}"),
    }
}

/// What a RECEIVE is told of the connection that ended in this step.
fn end_of(met: bool, finished: bool, did: &Did) -> Vec<TcpError> {
    if finished {
        return vec![TcpError::ConnectionClosing];
    }
    match did {
        Did::Called(..) => vec![TcpError::ConnectionDoesNotExist],
        Did::Took(_) if !met => {
            vec![TcpError::ConnectionRefused, TcpError::ConnectionReset]
        }
        Did::Took(_) => vec![TcpError::ConnectionReset],
        Did::Icmp => vec![TcpError::ConnectionRefused],
        _ => vec![TcpError::ConnectionTimedOut],
    }
}

/// The octets ready and queued agree with the acknowledgments on the wire.
fn check_wire(p: &mut Place, b: &Seen, at: usize, after: &Seen, did: &Did) {
    let (Some(now), Some(old)) = (after.status[at], b.status[at]) else {
        return;
    };
    let fin = |s: &TcpStatus| u32::from(s.closed_there);
    if opening(b.states[at]) {
        p.received_base = None;
        p.acked_base = None;
    }
    match did {
        Did::Sent(s)
            if ports(s) == (now.local_port, now.remote_port)
                && flags_of(s) & (F_ACK | F_RST) == F_ACK
                && !opening(b.states[at]) =>
        {
            let base = word(s, 8).wrapping_sub(p.given + now.ready as u32 + fin(&now));
            assert_eq!(
                *p.received_base.get_or_insert(base),
                base,
                "the octets ready are not those acknowledged"
            );
        }
        Did::Took(s) if now.queued < old.queued && !opening(b.states[at]) => {
            let left = p.written - now.queued as u32;
            // An ACK of this end's FIN is one past the last octet.
            let ack = word(s, 8).wrapping_sub(left);
            let base = *p.acked_base.get_or_insert(ack);
            assert!(
                ack == base || (p.shut && now.queued == 0 && ack == base.wrapping_add(1)),
                "the octets queued are not those without an acknowledgment"
            );
        }
        _ => {}
    }
}

fn name_of(call: TcpHostCall) -> Option<TcpName> {
    match call {
        TcpHostCall::OpenActive { .. } | TcpHostCall::OpenPassive { .. } => None,
        TcpHostCall::SendWritten { name, .. }
        | TcpHostCall::ReceiveRead { name, .. }
        | TcpHostCall::Close { name }
        | TcpHostCall::Release { name }
        | TcpHostCall::Abort { name }
        | TcpHostCall::Status { name }
        | TcpHostCall::Set { name, .. } => Some(name),
    }
}

/// What the step did to the place `at`.
pub(super) fn follow(p: &mut Place, at: usize, b: &Seen, after: &Seen, did: &Did) {
    if let Did::Called(call, answer) = did {
        if let TcpHostAnswer::Named(n) = answer
            && n.row == at
        {
            *p = Place {
                name: Some(*n),
                held: true,
                ..Place::default()
            };
        }
        if p.held && name_of(*call).is_some() && name_of(*call) == p.name {
            match (call, answer) {
                (TcpHostCall::SendWritten { count, .. }, TcpHostAnswer::Taken) => {
                    p.written += *count as u32;
                }
                (TcpHostCall::ReceiveRead { .. }, TcpHostAnswer::Received(n)) => {
                    p.given += *n as u32;
                }
                (TcpHostCall::ReceiveRead { .. }, TcpHostAnswer::Refused(e)) => p.told = Some(*e),
                (TcpHostCall::Close { .. }, TcpHostAnswer::Taken) => p.shut = true,
                (TcpHostCall::Release { .. } | TcpHostCall::Abort { .. }, TcpHostAnswer::Taken) => {
                    p.held = false;
                }
                _ => {}
            }
        }
    }
    if matches!(did, Did::Settled(place, true) if *place == at) {
        p.held = false;
    }
    let (was, is) = (b.states[at], after.states[at]);
    if was.is_some() && is.is_none() {
        let finished = b.status[at].is_some_and(|s| s.closed_there);
        p.end = end_of(p.met, finished, did);
    }
    let anew = matches!(is, Some(TcpState::Listen)) && was != is
        || was == Some(TcpState::TimeWait) && is == Some(TcpState::SynReceived);
    if matches!(
        is,
        Some(
            TcpState::Established
                | TcpState::CloseWait
                | TcpState::FinWait2
                | TcpState::Closing
                | TcpState::TimeWait
        )
    ) {
        p.met = true;
    }
    if anew {
        p.met = false;
        p.shut = false;
        p.written = 0;
        p.given = 0;
    }
    if let Some(s) = after.status[at] {
        p.ends = Some(ends_of(&s));
    }
    check_wire(p, b, at, after, did);
}

/// The kind of a call and of its answer.
fn kind_of(call: TcpHostCall, answer: TcpHostAnswer) -> String {
    let word = |s: String| {
        s.split(['(', ' ', '{'])
            .next()
            .unwrap_or_default()
            .to_owned()
    };
    let said = match answer {
        TcpHostAnswer::Refused(e) => word(format!("{e:?}")),
        TcpHostAnswer::Received(0) => "nothing yet".to_owned(),
        other => word(format!("{other:?}")),
    };
    format!("{}: {said}", word(format!("{call:?}")))
}

/// The hosts hear nothing more of each other. Every connection with octets
/// to send ends by its timeout, and a RECEIVE says so, each time.
pub(super) fn fall_silent(w: &mut World, h: usize, places: &mut [Place], tally: &mut Tally) {
    let names: Vec<TcpName> = places
        .iter()
        .filter(|p| p.held)
        .filter_map(|p| p.name)
        .collect();
    for name in &names {
        let _ = w.send(h, *name, &[1; 10], false);
    }
    for _ in 0..60 {
        w.now += 30_000;
        let b = w.seen(h);
        while w.send_one(h).is_some() {}
        let after = w.seen(h);
        for (at, p) in places.iter_mut().enumerate() {
            follow(p, at, &b, &after, &Did::Later);
        }
    }
    for name in names.iter().flat_map(|n| [*n; 3]) {
        let b = w.seen(h);
        let count = 1000;
        let (_, answer) = w.receive(h, name, count);
        let call = TcpHostCall::ReceiveRead { name, count };
        check_named(&places[name.row], &b, call, name, answer);
        *tally.entry(kind_of(call, answer)).or_default() += 1;
        let after = w.seen(h);
        let did = Did::Called(call, answer);
        follow(&mut places[name.row], name.row, &b, &after, &did);
    }
}

/// Every answer of every call, and the causes only what is owed shows.
const ARMS: [&str; 33] = [
    "SendWritten: Taken",
    "SendWritten: ConnectionDoesNotExist",
    "SendWritten: ConnectionClosing",
    "SendWritten: RemoteSocketUnspecified",
    "SendWritten: InsufficientResources",
    "ReceiveRead: Received",
    "ReceiveRead: nothing yet",
    "ReceiveRead: ConnectionDoesNotExist",
    "ReceiveRead: ConnectionClosing",
    "ReceiveRead: ConnectionReset",
    "ReceiveRead: ConnectionRefused",
    "ReceiveRead: ConnectionTimedOut",
    "Close: Taken",
    "Close: ConnectionDoesNotExist",
    "Close: ConnectionClosing",
    "Release: Taken",
    "Release: ConnectionDoesNotExist",
    "Abort: Taken",
    "Abort: ConnectionDoesNotExist",
    "Status: Status",
    "Status: ConnectionDoesNotExist",
    "Set: Taken",
    "Set: ConnectionDoesNotExist",
    "OpenActive: Named",
    "OpenActive: ConnectionAlreadyExists",
    "OpenActive: RemoteSocketUnspecified",
    "OpenActive: InvalidRemote",
    "OpenPassive: Named",
    "OpenPassive: ConnectionAlreadyExists",
    "OpenPassive: RemoteSocketUnspecified",
    "open: a report waits",
    "open: a reset has no room",
    "open: a reply for the pair waits",
];

#[test]
fn every_call_is_answered_by_its_cause() {
    let mut tally = Tally::new();
    for seed in 1..=1500 {
        let mut w = World::new(seed);
        let mut places = [
            vec![Place::default(); PLACES],
            vec![Place::default(); PLACES],
        ];
        for _ in 0..1500 {
            let (h, b, did) = w.step();
            let after = w.seen(h);
            if let Did::Called(call, answer) = &did {
                *tally.entry(kind_of(*call, *answer)).or_default() += 1;
                if let Some(name) = name_of(*call) {
                    let none = Place::default();
                    let p = places[h].get(name.row).unwrap_or(&none);
                    check_named(p, &b, *call, name, *answer);
                }
            }
            let known = places[h].clone();
            for (at, p) in places[h].iter_mut().enumerate() {
                follow(p, at, &b, &after, &did);
            }
            if let Did::Called(call, answer) = did
                && name_of(call).is_none()
            {
                let open = open_of(&known, &b, call);
                check_open(&mut w, h, &open, call, answer, &mut tally);
                // What was pulled and sent in the check changed the places.
                for (at, p) in places[h].iter_mut().enumerate() {
                    let now = w.seen(h);
                    follow(p, at, &after, &now, &Did::Later);
                }
            }
        }
        for (h, places) in places.iter_mut().enumerate() {
            fall_silent(&mut w, h, places, &mut tally);
        }
    }
    for (what, n) in &tally {
        println!("{n:>8} {what}");
    }
    for arm in ARMS {
        assert!(tally.contains_key(arm), "no run reached {arm:?}");
    }
}
