//! What the stack reads of TCP, and the calls it makes by place.
//!
//! `call_answers` follows each connection from the calls, the segments and
//! STATUS; this run asks the other reads and the calls by place against it.

use super::call_answers::{Place, Tally, fall_silent, follow, ports, word};
use crate::common::two_hosts::{BYTES, Did, PLACES, Seen, World, address};
use crate::common::{F_FIN, Host, flags_of, made_rows};
use fictionet_core::Address;
use fictionet_core::layer::{Layer, Learns};
use fictionet_interface_streams::tcp::{
    TcpBound, TcpError, TcpHostAnswer, TcpHostCall, TcpName, TcpReport, TcpSetting, TcpState,
};
use fictionet_layer_tcp::ephemeral_port;

const GONE: TcpError = TcpError::ConnectionDoesNotExist;

/// What a RECEIVE of one octet is refused with, if it is.
fn refusals(p: &Place, b: &Seen, at: usize) -> Vec<Option<TcpError>> {
    if !p.held {
        return vec![Some(GONE)];
    }
    if b.unread[at] > 0 {
        return vec![None];
    }
    match b.status[at] {
        Some(s) if s.closed_there => vec![Some(TcpError::ConnectionClosing)],
        // Before the connection is open too, a RECEIVE waits (RFC 9293 section
        // 3.10.3).
        Some(_) => vec![None],
        None => p.end.iter().map(|e| Some(*e)).collect(),
    }
}

/// The reads of the place `at`, and of its last name.
fn check_place(host: &mut Host, p: &Place, b: &Seen, at: usize) {
    let state = host.row_state(at);
    let Some(name) = p.name else {
        assert_eq!(state, None, "a place that gave no name is CLOSED");
        assert!(!host.row_may_send(at) & !host.row_may_recv(at) & !host.row_can_send(at));
        assert_eq!(host.row_unread(at), 0);
        return;
    };
    let live = if p.held { b.status[at] } else { None };
    assert_eq!(
        host.status(name),
        live,
        "STATUS of {name:?}, held {}",
        p.held
    );
    assert_eq!(live.is_some(), p.held && state.is_some());
    let (first, second) = host.readable(name);
    let given = first.len() + second.len();
    assert_eq!(given, if p.held { b.unread[at] } else { 0 });
    assert_eq!(host.row_ready(at), host.row_unread(at) > 0);
    let why = host.read_refusal(name);
    assert!(refusals(p, b, at).contains(&why), "{why:?} of {state:?}");
    let room = live.map_or(0, |s| {
        assert_eq!(Some(s.state), state);
        assert_eq!(s.ready, host.row_unread(at));
        assert_eq!(s.room, BYTES - s.queued);
        assert_eq!(s.closed_here, p.shut);
        s.room
    });
    let runs = host.send_room(name).map(|(first, second)| {
        assert!(!first.is_empty(), "the room is in the second run");
        first.len() + second.len()
    });
    assert_eq!(runs, (room > 0).then_some(room), "the send room");
    if p.held {
        let sends = matches!(state, Some(TcpState::Established | TcpState::CloseWait)) && !p.shut;
        assert_eq!(host.row_may_send(at), sends);
        assert_eq!(host.row_can_send(at), sends && room > 0);
        let receives = matches!(
            state,
            Some(TcpState::Established | TcpState::FinWait1 | TcpState::FinWait2)
        );
        assert_eq!(host.row_may_recv(at), receives || b.unread[at] > 0);
    }
}

/// Whether the host has a connection not CLOSED, or one the application
/// holds with octets or an end to tell.
fn holds_something(places: &[Place], b: &Seen) -> bool {
    places.iter().enumerate().any(|(at, p)| {
        b.states[at].is_some() || p.held && (b.unread[at] > 0 || refusals(p, b, at) != [Some(GONE)])
    })
}

/// The state of a place moves as RFC 9293 section 3.3.2 (figure 5) says, for
/// what was done. A connection may end at any step; `call_answers` checks why.
/// `shut`: CLOSE or RELEASE was taken.
fn check_move(was: Option<TcpState>, is: Option<TcpState>, shut: bool, did: &Did) {
    use TcpState::{
        CloseWait, Closing, Established, FinWait1, FinWait2, LastAck, Listen, SynReceived, SynSent,
        TimeWait,
    };
    let (Some(now), true) = (is, was != is) else {
        return;
    };
    let took = matches!(did, Did::Took(_) | Did::Icmp);
    let sent_fin = matches!(did, Did::Sent(s) if flags_of(s) & F_FIN != 0);
    let called = matches!(did, Did::Called(..));
    let right = match (was, now) {
        (None, Listen | SynSent) | (Some(Established), FinWait1) => called,
        (Some(Listen), SynReceived)
        | (Some(SynSent), SynReceived | Established)
        | (Some(SynReceived), Established | CloseWait) => took && !shut,
        (Some(SynReceived), FinWait1) => shut && (sent_fin || took),
        (Some(SynReceived), Closing) => shut && took,
        (Some(SynReceived), Listen)
        | (Some(Established), CloseWait)
        | (Some(FinWait1), FinWait2 | Closing | TimeWait)
        | (Some(FinWait2 | Closing), TimeWait)
        | (Some(TimeWait), SynReceived) => took,
        (Some(CloseWait), LastAck) => shut && sent_fin,
        _ => false,
    };
    assert!(right, "{was:?} to {is:?}, shut {shut}, at {did:?}");
}

/// The reads of the whole host.
fn check_host(w: &mut World, h: usize, places: &[Place]) {
    let b = w.seen(h);
    let host = &mut w.hosts[h];
    for (at, p) in places.iter().enumerate() {
        check_place(host, p, &b, at);
    }
    if holds_something(places, &b) {
        assert!(host.in_use(), "a host with a connection is not in use");
    }
}

/// `Tcp::idle_wake` names the time that `Layer::wake` names, or none: whether
/// it names one.
fn check_idle_wake(host: &Host) -> bool {
    let idle = host.idle_wake();
    if idle != 0 {
        assert_eq!(idle, Layer::wake(host), "the idle wake is not the wake");
    }
    idle != 0
}

/// OPEN at a place of the whole table: most often LISTEN.
fn open_anywhere(w: &mut World, places: usize) {
    let h = w.below(2) as usize;
    let row = w.below(places as u64) as usize;
    let call = if w.below(3) == 0 {
        TcpHostCall::OpenActive {
            row,
            local_address: Address::v4(address(h)),
            local_port: 2000 + row as u16,
            remote_address: Address::v4(address(1 - h)),
            remote_port: 80,
        }
    } else {
        TcpHostCall::OpenPassive {
            row,
            local_port: 80,
            bound: TcpBound::Any,
        }
    };
    let _ = w.call(h, call);
}

/// A table that owes nothing more and puts nothing off names the time itself.
#[test]
fn the_idle_wake_of_a_table_of_any_size_is_its_wake() {
    for (places, runs) in [(1, 200), (2, 200), (16, 60), (256, 12)] {
        let (mut listening, mut waiting) = (0, 0);
        for seed in 1..=runs {
            let mut w = World::new(seed);
            w.hosts = [seed, seed + 1].map(|key| made_rows(places, BYTES, key));
            for _ in 0..1500 {
                if w.below(6) == 0 {
                    open_anywhere(&mut w, places);
                } else {
                    let _ = w.step();
                }
                let h = w.below(2) as usize;
                check_idle_wake(&w.hosts[h]);
                while let Some(segment) = w.send_one(h) {
                    w.wire[1 - h].push_back(segment);
                }
                let host = &w.hosts[h];
                if host.waits_below() {
                    continue;
                }
                assert!(check_idle_wake(host), "{places} places, seed {seed}");
                let has = |state| (0..places).any(|at| host.row_state(at) == Some(state));
                listening += usize::from(has(TcpState::Listen));
                waiting += usize::from(has(TcpState::TimeWait));
            }
        }
        println!("{places:>4} places: {listening} with LISTEN, {waiting} with TIME-WAIT");
        assert!(listening > 0 && waiting > 0, "{places} places");
    }
}

/// SEND at the place `at`: the call on its name, and the answer.
fn write(w: &mut World, h: usize, p: &Place, at: usize, name: TcpName, b: &Seen) -> Did {
    let state = b.states.get(at).copied().flatten();
    let before = Layer::wake(&w.hosts[h]);
    let most = if w.below(3) == 0 { 700 } else { 60 };
    let data = vec![7; w.below(most) as usize];
    let now = w.now;
    let answer = w.hosts[h].write_send_at(now, at, &data);
    let room = b.status.get(at).copied().flatten().map_or(0, |s| s.room);
    let right = match state {
        _ if !p.held => Err(GONE),
        None => Err(GONE),
        Some(TcpState::Listen) => Err(TcpError::RemoteSocketUnspecified),
        _ if p.shut => Err(TcpError::ConnectionClosing),
        Some(_) => Ok(data.len().min(room)),
    };
    assert_eq!(answer, right, "a write in {state:?}");
    if answer == Ok(0) {
        assert!(before <= Layer::wake(&w.hosts[h]), "work not told");
    }
    let count = answer.unwrap_or(data.len());
    let call = TcpHostCall::SendWritten {
        name,
        count,
        urgent: false,
    };
    let said = answer.map_or_else(TcpHostAnswer::Refused, |_| TcpHostAnswer::Taken);
    Did::Called(call, said)
}

/// RECEIVE at the place `at`.
fn read(w: &mut World, h: usize, p: &Place, at: usize, name: TcpName, b: &Seen) -> Did {
    let before = Layer::wake(&w.hosts[h]);
    let mut out = vec![0; w.below(100) as usize];
    let (first, second) = w.hosts[h].readable(name);
    let ready = [first, second].concat();
    let now = w.now;
    let answer = w.hosts[h].read_recv_at(now, at, &mut out);
    let most = out.len().min(ready.len());
    match answer {
        Ok((count, owes)) => {
            assert_eq!(count, most);
            assert_eq!(out[..most], ready[..most]);
            assert!(out[most..].iter().all(|x| *x == 0));
            assert!(owes || before <= Layer::wake(&w.hosts[h]), "work not told");
            assert!(!ready.is_empty() || refusals(p, b, at).contains(&None));
        }
        Err(why) if !p.held => assert_eq!(why, GONE),
        Err(why) => {
            let right = refusals(p, b, at);
            assert!(ready.is_empty(), "{why:?} with octets ready");
            assert!(
                right.contains(&Some(why)),
                "{why:?}, right {right:?}, {:?}",
                b.states[at]
            );
        }
    }
    let said = match answer {
        Ok((most, _)) => TcpHostAnswer::Received(most),
        Err(why) => TcpHostAnswer::Refused(why),
    };
    let count = out.len();
    Did::Called(TcpHostCall::ReceiveRead { name, count }, said)
}

/// CLOSE at the place `at`.
fn close(w: &mut World, h: usize, p: &Place, at: usize, name: TcpName, b: &Seen) -> Did {
    let answer = w.hosts[h].close_at(w.now, at);
    let state = b.states.get(at).copied().flatten();
    let right = if w.hosts[h].rows.get(at).is_none() {
        None
    } else if state.is_none() || !p.held {
        Some(Err(GONE))
    } else if p.shut {
        Some(Err(TcpError::ConnectionClosing))
    } else {
        Some(Ok(()))
    };
    assert_eq!(answer, right, "a close in {state:?}");
    let said = match answer {
        Some(Ok(())) => TcpHostAnswer::Taken,
        Some(Err(why)) => TcpHostAnswer::Refused(why),
        None => TcpHostAnswer::Refused(GONE),
    };
    Did::Called(TcpHostCall::Close { name }, said)
}

/// ABORT at the place `at`.
fn abort(w: &mut World, h: usize, p: &Place, at: usize, name: TcpName, b: &Seen) -> Did {
    let answer = w.hosts[h].abort_at(w.now, at);
    let state = b.states.get(at).copied().flatten();
    // A TIME-WAIT whose time is over may end at the call.
    let over = state == Some(TcpState::TimeWait) && answer == Some(false);
    let taken = state.is_some() && p.held && !over;
    let right = w.hosts[h].rows.get(at).map(|_| taken);
    assert_eq!(answer, right, "an abort in {state:?}");
    let said = if taken {
        let host = &w.hosts[h];
        assert_eq!(host.row_unread(at), 0, "octets of an aborted connection");
        assert!(!host.row_may_recv(at) & !host.row_may_send(at));
        TcpHostAnswer::Taken
    } else {
        TcpHostAnswer::Refused(GONE)
    };
    Did::Called(TcpHostCall::Abort { name }, said)
}

/// A call by place, as the call on the place's name it must be.
fn by_place(w: &mut World, h: usize, p: &Place, at: usize, tally: &mut Tally) -> Did {
    let b = w.seen(h);
    let name = p.name.unwrap_or(TcpName {
        row: at,
        generation: 0,
    });
    let (what, did) = match w.below(10) {
        0..=4 => ("write", write(w, h, p, at, name, &b)),
        5..=7 => ("read", read(w, h, p, at, name, &b)),
        8 => ("close", close(w, h, p, at, name, &b)),
        _ => ("abort", abort(w, h, p, at, name, &b)),
    };
    let Did::Called(_, said) = &did else {
        unreachable!("a call by place")
    };
    let said = match said {
        TcpHostAnswer::Received(0) => "nothing".to_owned(),
        TcpHostAnswer::Received(_) => "octets".to_owned(),
        said => format!("{said:?}"),
    };
    *tally.entry(format!("{what}: {said}")).or_default() += 1;
    did
}

/// The layer below answers "later" to the next segment, then lets it go.
fn put_off(w: &mut World, h: usize, tally: &mut Tally) -> Did {
    let now = w.now;
    let host = &mut w.hosts[h];
    if Layer::prepare(host, now).is_some() {
        Layer::deferred(host, now);
        assert!(host.waits_below(), "a segment was put off");
        *tally.entry("put off".to_owned()).or_default() += 1;
    }
    let waits = host.waits_below();
    let wake = Layer::wake(host);
    Layer::unblocked(host);
    assert!(waits || wake == Layer::wake(host), "something was put off");
    assert!(!host.waits_below(), "nothing is put off any more");
    Did::Later
}

/// "Fragmentation needed" about the last segment sent: IP learns of it
/// exactly when the segment is in flight on an open connection.
fn too_big(w: &mut World, h: usize, places: &[Place], tally: &mut Tally) -> Did {
    let b = w.seen(h);
    let Some(sent) = w.sent[h].clone() else {
        return Did::Later;
    };
    let did = w.icmp(h, 4, 600);
    let lesson = Learns::learned(&mut w.hosts[h]);
    assert!(Learns::learned(&mut w.hosts[h]).is_none(), "told twice");
    if let Some(t) = lesson {
        assert_eq!((t.mtu, t.quoted), (600, (0, 20)));
    }
    let own = (0..PLACES).find(|at| {
        !matches!(b.states[*at], None | Some(TcpState::Listen))
            && places[*at]
                .ends
                .is_some_and(|(_, l, _, r)| (l, r) == ports(&sent))
    });
    let told = match own {
        None => Some(false),
        Some(at) => match (places[at].acked_base, b.status[at]) {
            // With text it holds a sequence number not acknowledged yet, or
            // all of it was acknowledged.
            (Some(base), Some(s)) if sent.len() > usize::from(sent[12] >> 4) * 4 => {
                let una = base.wrapping_add(places[at].written - s.queued as u32);
                Some(word(&sent, 4).wrapping_sub(una) < 1 << 31)
            }
            _ => None,
        },
    };
    if let Some(told) = told {
        assert_eq!(lesson.is_some(), told, "a lesson about {sent:?}");
        *tally.entry(format!("a lesson: {told}")).or_default() += 1;
    }
    did
}

/// With no reply or reset owed, the host is in use while it has a
/// connection. Without one it is in use only for a place whose connection was
/// released and which did not settle; once every place settled it is not.
fn give_up_all(w: &mut World, h: usize, places: &[Place], tally: &mut Tally) {
    while w.pull_report(h).is_some() || w.send_one(h).is_some() {}
    let b = w.seen(h);
    let holds = holds_something(places, &b);
    let in_use = w.hosts[h].in_use();
    let released = places.iter().any(|p| p.name.is_some() && !p.held);
    assert!(in_use == holds || released, "in use, {:?}", b.states);
    assert!(in_use || !holds, "a connection is lost");
    *tally.entry(format!("in use: {in_use}")).or_default() += 1;
    for at in 0..PLACES {
        let _ = w.hosts[h].abort_at(w.now, at);
    }
    while w.pull_report(h).is_some() || w.send_one(h).is_some() {}
    for at in 0..PLACES {
        let _ = w.hosts[h].settle(at);
    }
    let live = (0..PLACES).any(|at| w.hosts[h].row_state(at).is_some());
    assert_eq!(w.hosts[h].in_use(), live, "all was settled");
    *tally.entry(format!("settled, in use: {live}")).or_default() += 1;
}

/// What the run must have reached.
const ARMS: [&str; 22] = [
    "write: Taken",
    "write: Refused(ConnectionDoesNotExist)",
    "write: Refused(ConnectionClosing)",
    "write: Refused(RemoteSocketUnspecified)",
    "read: octets",
    "read: nothing",
    "read: Refused(ConnectionDoesNotExist)",
    "read: Refused(ConnectionClosing)",
    "read: Refused(ConnectionReset)",
    "read: Refused(ConnectionRefused)",
    "read: Refused(ConnectionTimedOut)",
    "close: Taken",
    "close: Refused(ConnectionDoesNotExist)",
    "close: Refused(ConnectionClosing)",
    "abort: Taken",
    "abort: Refused(ConnectionDoesNotExist)",
    "put off",
    "a lesson: true",
    "a lesson: false",
    "in use: true",
    "in use: false",
    "settled, in use: false",
];

#[test]
fn the_stack_reads_what_the_calls_left() {
    let mut tally = Tally::new();
    for seed in 1..=1500 {
        let mut w = World::new(seed);
        let mut places = [
            vec![Place::default(); PLACES],
            vec![Place::default(); PLACES],
        ];
        for _ in 0..1500 {
            let (h, b, did) = match w.below(8) {
                0 | 1 => {
                    let h = w.below(2) as usize;
                    let at = w.below(PLACES as u64 + 1) as usize;
                    let b = w.seen(h);
                    let none = Place::default();
                    let p = places[h].get(at).unwrap_or(&none).clone();
                    let did = by_place(&mut w, h, &p, at, &mut tally);
                    (h, b, did)
                }
                2 => {
                    let h = w.below(2) as usize;
                    let b = w.seen(h);
                    let did = if w.below(2) == 0 {
                        put_off(&mut w, h, &mut tally)
                    } else {
                        too_big(&mut w, h, &places[h], &mut tally)
                    };
                    (h, b, did)
                }
                _ => w.step(),
            };
            let after = w.seen(h);
            for (at, p) in places[h].iter_mut().enumerate() {
                check_move(b.states[at], after.states[at], p.shut || !p.held, &did);
                follow(p, at, &b, &after, &did);
            }
            check_host(&mut w, h, &places[h]);
        }
        for (h, places) in places.iter_mut().enumerate() {
            fall_silent(&mut w, h, places, &mut Tally::new());
            check_host(&mut w, h, places);
            for (at, p) in places.iter_mut().enumerate() {
                for _ in 0..8 {
                    let b = w.seen(h);
                    let did = by_place(&mut w, h, p, at, &mut tally);
                    let after = w.seen(h);
                    follow(p, at, &b, &after, &did);
                }
            }
            give_up_all(&mut w, h, places, &mut tally);
        }
    }
    for (what, n) in &tally {
        println!("{n:>8} {what}");
    }
    for arm in ARMS {
        assert!(tally.contains_key(arm), "no run reached {arm:?}");
    }
}

/// The user of a connection whose segment waits for the address of its next
/// hop is told when that fails (RFC 1122 section 4.2.4.1, RFC 4861 section
/// 7.2.2), and no other user is.
#[test]
fn a_failed_next_hop_is_told_to_who_waits() {
    let v6 = |last: u8| {
        let mut a = [0; 16];
        a[..2].copy_from_slice(&[0x20, 0x01]);
        a[15] = last;
        Address::V6(a)
    };
    for (failed, reports, told) in [(7, true, true), (8, true, false), (7, false, false)] {
        let mut w = World::new(1);
        let open = TcpHostCall::OpenActive {
            row: 1,
            local_address: v6(1),
            local_port: 1000,
            remote_address: v6(2),
            remote_port: 80,
        };
        let TcpHostAnswer::Named(name) = w.call(0, open) else {
            panic!("the OPEN is taken")
        };
        let setting = TcpSetting::Reports(reports);
        assert_eq!(
            w.call(0, TcpHostCall::Set { name, setting }),
            TcpHostAnswer::Taken
        );
        assert!(Layer::prepare(&mut w.hosts[0], w.now).is_some());
        Layer::waiting_for_v6(&mut w.hosts[0], 7);
        Layer::deferred(&mut w.hosts[0], w.now);
        Layer::failed_v6(&mut w.hosts[0], w.now, failed);
        let report = w.pull_report(0).map(|r| (r.name, r.report));
        let unreachable = TcpReport::Icmp {
            ipv6: true,
            kind: 1,
            code: 3,
        };
        assert_eq!(report, told.then_some((name, unreachable)));
        assert_eq!(w.hosts[0].row_state(1), Some(TcpState::SynSent));
    }
}

/// Everyone who waits for the next hop is told, once, and no one who does not.
#[test]
fn a_failed_next_hop_is_told_to_all_who_wait() {
    let v6 = |last: u8| {
        let mut a = [0; 16];
        a[..2].copy_from_slice(&[0x20, 0x01]);
        a[15] = last;
        Address::V6(a)
    };
    for hops in 0..1u64 << PLACES {
        let mut w = World::new(1);
        let names: Vec<TcpName> = (0..PLACES)
            .map(|row| {
                let open = TcpHostCall::OpenActive {
                    row,
                    local_address: v6(1),
                    local_port: 1000,
                    remote_address: v6(2 + row as u8),
                    remote_port: 80,
                };
                let TcpHostAnswer::Named(name) = w.call(0, open) else {
                    panic!("the OPEN is taken")
                };
                let setting = TcpSetting::Reports(true);
                let set = TcpHostCall::Set { name, setting };
                assert_eq!(w.call(0, set), TcpHostAnswer::Taken);
                assert!(Layer::prepare(&mut w.hosts[0], w.now).is_some());
                // The hop 7 or the hop 8.
                Layer::waiting_for_v6(&mut w.hosts[0], u128::from(7 + (hops >> row & 1)));
                Layer::deferred(&mut w.hosts[0], w.now);
                name
            })
            .collect();
        for hop in [7, 8, 7, 8] {
            Layer::failed_v6(&mut w.hosts[0], w.now, hop);
        }
        let mut told: Vec<TcpName> = Vec::new();
        while let Some(r) = w.pull_report(0) {
            told.push(r.name);
        }
        told.sort_by_key(|n| n.row);
        assert_eq!(told, names, "hops {hops:b}");
        for hop in [7, 8] {
            Layer::failed_v6(&mut w.hosts[0], w.now, hop);
        }
        assert_eq!(w.pull_report(0).map(|r| r.name), None, "told once");
    }
}

/// A lesson the stack did not take stays, over an arrival that is no ICMP
/// error, and is told once.
#[test]
fn a_lesson_not_taken_stays() {
    let mut w = World::new(1);
    let open = TcpHostCall::OpenActive {
        row: 0,
        local_address: Address::v4(address(0)),
        local_port: 1000,
        remote_address: Address::v4(address(1)),
        remote_port: 80,
    };
    assert!(matches!(w.call(0, open), TcpHostAnswer::Named(_)));
    assert!(w.send_one(0).is_some(), "the SYN");
    let _ = w.icmp(0, 4, 600);
    w.arrive_for_nothing(0);
    let lesson = Learns::learned(&mut w.hosts[0]);
    assert_eq!(lesson.map(|t| t.mtu), Some(600));
    assert!(Learns::learned(&mut w.hosts[0]).is_none(), "told twice");
}

/// A reset put off waits, up to the last two milliseconds of the host's clock,
/// which a call at an earlier time does not turn back.
#[test]
fn a_reset_put_off_waits() {
    const LAST: u64 = u64::MAX - 2;
    for owed in [1, LAST - 1, LAST, LAST + 1, LAST + 2] {
        for now in [1, u64::MAX / 2, LAST, LAST + 1, LAST + 2] {
            let mut w = World::new(1);
            w.now = owed;
            w.arrive_for_nothing(0);
            assert!(Layer::prepare(&mut w.hosts[0], now).is_some());
            assert!(!w.hosts[0].prepared_is_row());
            Layer::deferred(&mut w.hosts[0], now);
            let waits = owed.max(now) <= LAST;
            assert_eq!(w.hosts[0].waits_below(), waits, "{owed}, put off at {now}");
            Layer::unblocked(&mut w.hosts[0]);
            assert_eq!(
                Layer::prepare(&mut w.hosts[0], now).is_some(),
                waits,
                "{owed}, put off at {now}"
            );
        }
    }
}

/// A segment of a connection put off waits at any time.
#[test]
fn a_segment_put_off_waits() {
    for opened in [1, u64::MAX - 2, u64::MAX - 1, u64::MAX] {
        for now in [1, u64::MAX - 2, u64::MAX - 1, u64::MAX] {
            let mut w = World::new(1);
            w.now = opened;
            let call = TcpHostCall::OpenActive {
                row: 0,
                local_address: Address::v4(address(0)),
                local_port: 1000,
                remote_address: Address::v4(address(1)),
                remote_port: 80,
            };
            assert!(matches!(w.call(0, call), TcpHostAnswer::Named(_)));
            assert!(Layer::prepare(&mut w.hosts[0], now).is_some());
            assert!(w.hosts[0].prepared_is_row());
            Layer::deferred(&mut w.hosts[0], now);
            assert!(w.hosts[0].waits_below(), "{opened}, put off at {now}");
        }
    }
}

/// A port of the dynamic range for every draw, each as often as any other
/// (RFC 6056 section 3.3.1, RFC 6335 section 6).
#[test]
fn a_drawn_port_is_dynamic() {
    let mut drawn = vec![0u8; 1 << 16];
    for draw in 0..1u32 << 16 {
        drawn[usize::from(ephemeral_port(draw))] += 1;
    }
    assert!(drawn[..49152].iter().all(|n| *n == 0));
    assert!(drawn[49152..].iter().all(|n| *n == 4));
}
