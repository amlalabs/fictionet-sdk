//! A segment with an old timestamp is refused (RFC 7323 section 5.3) on a
//! connection however it was opened: by an active OPEN, by a listener, by two
//! OPENs that crossed, by a SYN in TIME-WAIT, and by a listener whose first SYN
//! was reset. A connection from a SYN cookie has no Timestamps.

use crate::common::two_hosts::{World, address};
use crate::common::{
    A_TO_B, B_TO_A, F_ACK, F_RST, F_SYN, ack_of, fix, flags_of, header_len, seq_of, text_at,
    text_len, with_flags, word,
};
use fictionet_core::{Address, CookieKey};
use fictionet_interface_streams::tcp::{
    TcpBound, TcpHostAnswer, TcpHostCall, TcpName, TcpSetting, TcpState,
};
use fictionet_proto_tcp::segment::Network;

const PORT: u16 = 80;

fn named(w: &mut World, h: usize, call: TcpHostCall) -> TcpName {
    let TcpHostAnswer::Named(name) = w.call(h, call) else {
        panic!("an OPEN")
    };
    let setting = TcpSetting::Timestamps(true);
    assert_eq!(
        w.call(h, TcpHostCall::Set { name, setting }),
        TcpHostAnswer::Taken
    );
    name
}

fn listen(w: &mut World, row: usize) -> TcpName {
    let call = TcpHostCall::OpenPassive {
        row,
        local_port: PORT,
        bound: TcpBound::Any,
    };
    named(w, 1, call)
}

fn open(w: &mut World, h: usize, row: usize, local_port: u16, remote_port: u16) -> TcpName {
    let call = TcpHostCall::OpenActive {
        row,
        local_address: Address::v4(address(h)),
        local_port,
        remote_address: Address::v4(address(1 - h)),
        remote_port,
    };
    named(w, h, call)
}

/// Both hosts send until neither has anything to say.
fn talk(w: &mut World) {
    let mut said = true;
    while said {
        said = false;
        for h in 0..2 {
            while let Some(s) = w.send_one(h) {
                said = true;
                let _ = w.arrive(1 - h, &s);
            }
        }
    }
}

/// Where the value of the Timestamps option is.
fn stamp_at(seg: &[u8]) -> Option<usize> {
    let mut i = 20;
    while i < header_len(seg) {
        match seg[i] {
            0 => return None,
            1 => i += 1,
            8 => return Some(i + 2),
            _ => i += seg[i + 1] as usize,
        }
    }
    None
}

/// `seg` for the host `h` with its `TSval` one older.
fn older(h: usize, seg: &[u8]) -> Vec<u8> {
    let mut s = seg.to_vec();
    let at = stamp_at(&s).expect("a segment with Timestamps");
    let old = word(&s, at).wrapping_sub(1);
    s[at..at + 4].copy_from_slice(&old.to_be_bytes());
    fix(to(h), &mut s);
    s
}

const fn to(h: usize) -> &'static Network {
    if h == 0 { &B_TO_A } else { &A_TO_B }
}

/// The connection `name` of the host `h`, with `peer` at the other end: the
/// next octet with an old timestamp is not kept and is answered by an ACK,
/// and with the timestamp of the octet before it, it is kept.
fn refuses(w: &mut World, h: usize, name: TcpName, peer: TcpName) {
    assert_eq!(w.seen(h).states[name.row], Some(TcpState::Established));
    w.now += 1_000;
    assert_eq!(w.send(1 - h, peer, &[1], false), TcpHostAnswer::Taken);
    let like = w.send_one(1 - h).expect("the octet");
    assert_eq!(text_len(&like), 1);
    let _ = w.arrive(h, &like);
    let _ = w.receive(h, name, 1);
    w.now += 300;
    talk(w);
    let next = seq_of(&like).wrapping_add(1);
    let again = text_at(to(h), &like, next, &[7]);
    let _ = w.arrive(h, &older(h, &again));
    assert_eq!(w.seen(h).unread[name.row], 0, "an old octet is kept");
    let answer = w.send_one(h).expect("the answer");
    assert_eq!((flags_of(&answer), ack_of(&answer)), (F_ACK, next));
    let _ = w.arrive(h, &again);
    assert_eq!(w.seen(h).unread[name.row], 1);
}

#[test]
fn an_active_open_and_a_listener() {
    for h in 0..2 {
        let mut w = World::new(1);
        let names = [open(&mut w, 0, 0, 1000, PORT), listen(&mut w, 0)];
        talk(&mut w);
        refuses(&mut w, h, names[h], names[1 - h]);
    }
}

#[test]
fn two_opens_that_crossed() {
    for h in 0..2 {
        let mut w = World::new(1);
        let names = [
            open(&mut w, 0, 0, 1000, PORT),
            open(&mut w, 1, 0, PORT, 1000),
        ];
        let syns = [w.send_one(0).expect("a SYN"), w.send_one(1).expect("a SYN")];
        let _ = w.arrive(1, &syns[0]);
        let _ = w.arrive(0, &syns[1]);
        assert_eq!(w.seen(0).states[0], Some(TcpState::SynReceived));
        assert_eq!(w.seen(1).states[0], Some(TcpState::SynReceived));
        talk(&mut w);
        // One SYN,ACK goes again before both know that theirs arrived.
        w.now += 1_000;
        talk(&mut w);
        refuses(&mut w, h, names[h], names[1 - h]);
    }
}

#[test]
fn a_listener_in_syn_received() {
    let mut w = World::new(1);
    let there = listen(&mut w, 0);
    let _ = open(&mut w, 0, 0, 1000, PORT);
    let syn = w.send_one(0).expect("the SYN");
    let _ = w.arrive(1, &syn);
    let both = w.send_one(1).expect("the SYN,ACK");
    let _ = w.arrive(0, &both);
    let ack = w.send_one(0).expect("the ACK");
    let _ = w.arrive(1, &older(1, &ack));
    assert_eq!(w.seen(1).states[there.row], Some(TcpState::SynReceived));
    let _ = w.arrive(1, &ack);
    assert_eq!(w.seen(1).states[there.row], Some(TcpState::Established));
}

#[test]
fn a_syn_in_time_wait() {
    let mut w = World::new(1);
    let there = listen(&mut w, 0);
    let here = open(&mut w, 0, 0, 1000, PORT);
    talk(&mut w);
    w.now += 1_000;
    for (h, name) in [(1, there), (0, here)] {
        assert_eq!(w.call(h, TcpHostCall::Close { name }), TcpHostAnswer::Taken);
        talk(&mut w);
    }
    assert_eq!(w.seen(1).states[0], Some(TcpState::TimeWait));
    let there = listen(&mut w, 1);
    w.now += 1_000;
    let here = open(&mut w, 0, 1, 1000, PORT);
    talk(&mut w);
    assert_eq!(w.seen(1).states[0], None, "TIME-WAIT ended with the SYN");
    refuses(&mut w, 1, there, here);
}

#[test]
fn a_listener_whose_first_syn_was_reset() {
    let mut w = World::new(1);
    let there = listen(&mut w, 0);
    let name = open(&mut w, 0, 0, 1000, PORT);
    let syn = w.send_one(0).expect("the SYN");
    assert_eq!(w.call(0, TcpHostCall::Abort { name }), TcpHostAnswer::Taken);
    let _ = w.arrive(1, &syn);
    assert_eq!(w.seen(1).states[0], Some(TcpState::SynReceived));
    let _ = w.send_one(1).expect("the SYN,ACK");
    let after = text_at(&A_TO_B, &syn, seq_of(&syn).wrapping_add(1), &[]);
    let _ = w.arrive(1, &with_flags(&A_TO_B, &after, F_RST, F_SYN));
    assert_eq!(w.seen(1).states[0], Some(TcpState::Listen));
    let here = open(&mut w, 0, 1, 1001, PORT);
    let syn = w.send_one(0).expect("the second SYN");
    let _ = w.arrive(1, &syn);
    talk(&mut w);
    refuses(&mut w, 1, there, here);
}

#[test]
fn a_syn_cookie_agrees_on_no_timestamps() {
    let mut w = World::new(1);
    w.hosts[1].set_cookie_key(CookieKey::new([11; 32]));
    let _ = listen(&mut w, 0);
    let _ = open(&mut w, 0, 0, 1000, PORT);
    talk(&mut w);
    let _ = open(&mut w, 0, 1, 1001, PORT);
    let syn = w.send_one(0).expect("the second SYN");
    assert!(stamp_at(&syn).is_some());
    let _ = w.arrive(1, &syn);
    assert_eq!(w.seen(1).states[1..], [None, None], "no place holds it");
    let both = w.send_one(1).expect("the SYN,ACK with the cookie");
    assert_eq!(flags_of(&both) & (F_SYN | F_ACK), F_SYN | F_ACK);
    assert_eq!(stamp_at(&both), None);
}
