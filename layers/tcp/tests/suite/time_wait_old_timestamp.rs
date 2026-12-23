//! A SYN with an old timestamp for a connection in TIME-WAIT (RFC 6191
//! section 2): with Timestamps on for the new connection it is dropped with
//! no answer; without them its sequence number decides. A segment that is no
//! initial SYN gets the ACK of RFC 7323 section 5.3. Public calls only.

use crate::common::two_hosts::{World, address};
use crate::common::{A_TO_B, F_ACK, F_FIN, F_SYN, ack_of, fix, flags_of, header_len};
use fictionet_core::Address;
use fictionet_interface_streams::tcp::{
    TcpBound, TcpHostAnswer, TcpHostCall, TcpName, TcpSetting, TcpState,
};

const PORT: u16 = 80;

/// Where `TSval` of the segment is.
fn stamp_at(seg: &[u8]) -> usize {
    let mut i = 20;
    while i < header_len(seg) {
        match seg[i] {
            1 => i += 1,
            8 => return i + 2,
            _ => i += seg[i + 1] as usize,
        }
    }
    panic!("a segment without Timestamps")
}

fn stamp(seg: &[u8]) -> u32 {
    let at = stamp_at(seg);
    u32::from_be_bytes([seg[at], seg[at + 1], seg[at + 2], seg[at + 3]])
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

fn named(w: &mut World, h: usize, call: TcpHostCall, stamps: bool) -> TcpName {
    let TcpHostAnswer::Named(name) = w.call(h, call) else {
        panic!("an OPEN")
    };
    let setting = TcpSetting::Timestamps(stamps);
    assert_eq!(
        w.call(h, TcpHostCall::Set { name, setting }),
        TcpHostAnswer::Taken
    );
    name
}

const fn listen(row: usize) -> TcpHostCall {
    TcpHostCall::OpenPassive {
        row,
        local_port: PORT,
        bound: TcpBound::Any,
    }
}

/// The host 1 in TIME-WAIT, on place 0, after a connection with Timestamps;
/// a listener on place 1 offers them, does not, or is not there.
/// With it: the peer's SYN, as it was sent, and RCV.NXT.
fn time_wait(listener: Option<bool>) -> (World, Vec<u8>, u32) {
    let mut w = World::new(1);
    let there = named(&mut w, 1, listen(0), true);
    let open = TcpHostCall::OpenActive {
        row: 0,
        local_address: Address::v4(address(0)),
        local_port: 1000,
        remote_address: Address::v4(address(1)),
        remote_port: PORT,
    };
    let here = named(&mut w, 0, open, true);
    let syn = w.send_one(0).expect("the SYN");
    assert_eq!(flags_of(&syn) & (F_SYN | F_ACK), F_SYN);
    let _ = w.arrive(1, &syn);
    talk(&mut w);
    w.now += 1_000;
    for (h, name) in [(1, there), (0, here)] {
        assert_eq!(w.call(h, TcpHostCall::Close { name }), TcpHostAnswer::Taken);
        talk(&mut w);
    }
    assert_eq!(w.seen(1).states[0], Some(TcpState::TimeWait));
    let last = w.sent[0].clone().expect("the peer's last segment");
    assert!(
        (stamp(&last).wrapping_sub(stamp(&syn)) as i32) > 0,
        "the SYN is older"
    );
    let next = ack_of(&w.sent[1].clone().expect("the ACK of its FIN"));
    if let Some(offers) = listener {
        let _ = named(&mut w, 1, listen(1), offers);
    }
    w.now += 1_000;
    (w, syn, next)
}

/// `syn` at `seq`, with the flags `set` added.
fn at(syn: &[u8], seq: u32, set: u8) -> Vec<u8> {
    let mut s = syn.to_vec();
    s[4..8].copy_from_slice(&seq.to_be_bytes());
    s[13] |= set;
    fix(&A_TO_B, &mut s);
    s
}

/// What the host 1 sends until TIME-WAIT is over, with the time after `from`,
/// and when it was over.
fn until_the_end(w: &mut World) -> (Vec<(u64, Vec<u8>)>, u64) {
    let from = w.now;
    let mut sent = Vec::new();
    loop {
        while let Some(s) = w.send_one(1) {
            sent.push((w.now - from, s));
        }
        if w.seen(1).states[0] != Some(TcpState::TimeWait) {
            return (sent, w.now - from);
        }
        w.now += 100;
    }
}

#[test]
fn an_old_timestamp_on_a_syn_in_time_wait_gets_no_answer() {
    for listener in [None, Some(true)] {
        for past in [false, true] {
            let (mut w, syn, next) = time_wait(listener);
            let seg = if past {
                at(&syn, next.wrapping_add(100_000), 0)
            } else {
                syn
            };
            let _ = w.arrive(1, &seg);
            let (sent, over) = until_the_end(&mut w);
            println!("listener {listener:?}, past the FIN {past}: sent {sent:?}, over {over} ms");
            assert!(sent.is_empty(), "{sent:?}");
            assert!(over >= 60_000, "TIME-WAIT was over after {over} ms");
        }
    }
}

#[test]
fn a_listener_without_timestamps_takes_the_syn_by_its_sequence_number() {
    let (mut w, syn, next) = time_wait(Some(false));
    let _ = w.arrive(1, &syn);
    assert_eq!(w.send_one(1), None, "an old duplicate");
    assert_eq!(w.seen(1).states[0], Some(TcpState::TimeWait));
    let _ = w.arrive(1, &at(&syn, next.wrapping_add(100_000), 0));
    assert_eq!(
        w.seen(1).states[..2],
        [None, Some(TcpState::SynReceived)],
        "the listener takes it, and TIME-WAIT ends with it"
    );
    let answer = w.send_one(1).expect("the SYN,ACK");
    assert_eq!(flags_of(&answer) & (F_SYN | F_ACK), F_SYN | F_ACK);
}

#[test]
fn an_old_timestamp_on_another_segment_in_time_wait_gets_an_ack() {
    for set in [F_ACK, F_FIN] {
        let (mut w, syn, next) = time_wait(None);
        let _ = w.arrive(1, &at(&syn, next, set));
        let answer = w.send_one(1).expect("the ACK");
        assert_eq!((flags_of(&answer), ack_of(&answer)), (F_ACK, next));
        assert_eq!(w.send_one(1), None);
    }
}
