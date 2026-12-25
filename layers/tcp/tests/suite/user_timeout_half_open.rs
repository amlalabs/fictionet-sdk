//! The user timeout of a listener's half-open connection (RFC 9293 3.10.8):
//! once its SYN,ACK was sent again, it ends at the user timeout.

use crate::common::two_hosts::{World, address};
use crate::common::{F_ACK, F_SYN, flags_of, seq_of};
use fictionet_core::Address;
use fictionet_core::layer::Layer;
use fictionet_interface_streams::tcp::{
    TcpBound, TcpHostAnswer, TcpHostCall, TcpName, TcpReport, TcpSetting, TcpState,
};

/// Host 1 listens with a user timeout of `ms`. It answers a SYN of host 0 at
/// the time in `now`, and no ACK comes. Answers the SYN,ACK's sequence number.
fn half_open(ms: u64) -> (World, u32) {
    let (w, seq, _, _) = half_open_with_syn(ms);
    (w, seq)
}

/// [`half_open`], with the SYN and the connection's name too.
fn half_open_with_syn(ms: u64) -> (World, u32, Vec<u8>, TcpName) {
    let mut w = World::new(9);
    let listen = TcpHostCall::OpenPassive {
        row: 0,
        local_port: 80,
        bound: TcpBound::Any,
    };
    let TcpHostAnswer::Named(name) = w.call(1, listen) else {
        panic!("the OPEN is taken")
    };
    let setting = TcpSetting::UserTimeoutMs(ms);
    assert_eq!(
        w.call(1, TcpHostCall::Set { name, setting }),
        TcpHostAnswer::Taken
    );
    let open = TcpHostCall::OpenActive {
        row: 0,
        local_address: Address::v4(address(0)),
        local_port: 1000,
        remote_address: Address::v4(address(1)),
        remote_port: 80,
    };
    let _ = w.call(0, open);
    let syn = w.send_one(0).expect("the SYN");
    let _ = w.arrive(1, &syn);
    let first = w.send_one(1).expect("the SYN,ACK");
    assert_eq!(flags_of(&first), F_SYN | F_ACK);
    assert_eq!(w.send_one(1), None);
    (w, seq_of(&first), syn, name)
}

fn ended(w: &mut World) {
    assert_eq!(w.hosts[1].row_state(0), None);
    let report = w.pull_report(1).expect("the program is told");
    assert_eq!(report.report, TcpReport::UserTimeout);
}

/// The timeout comes after the first resend: it ends the connection then, not
/// at the next expiry of the retransmission timer (at 3000).
#[test]
fn a_half_open_connection_ends_at_its_user_timeout() {
    let (mut w, seq) = half_open(1100);
    let start = w.now;
    w.now = start + 1000;
    assert_eq!(seq_of(&w.send_one(1).expect("the SYN,ACK again")), seq);
    assert_eq!(w.send_one(1), None);
    assert_eq!(Layer::wake(&w.hosts[1]), start + 1100);
    w.now = start + 1099;
    assert_eq!(w.send_one(1), None);
    assert_eq!(w.hosts[1].row_state(0), Some(TcpState::SynReceived));
    w.now = start + 1100;
    assert_eq!(w.send_one(1), None);
    ended(&mut w);
}

/// The timeout comes before the first resend: the SYN,ACK goes again, and then
/// the connection ends at the same time.
#[test]
fn a_half_open_connection_resends_before_it_ends() {
    let (mut w, seq) = half_open(500);
    let start = w.now;
    w.now = start + 999;
    assert_eq!(w.send_one(1), None);
    assert_eq!(w.hosts[1].row_state(0), Some(TcpState::SynReceived));
    w.now = start + 1000;
    assert_eq!(seq_of(&w.send_one(1).expect("the SYN,ACK again")), seq);
    assert_eq!(w.send_one(1), None);
    ended(&mut w);
}

/// As above, with the peer's SYN again just before the resend: the timer has
/// expired when it arrives, and the SYN,ACK still goes before the end.
#[test]
fn a_half_open_connection_resends_after_an_arrival() {
    let (mut w, seq, syn, _) = half_open_with_syn(500);
    w.now += 1000;
    let _ = w.arrive(1, &syn);
    let mut resent = false;
    while let Some(sent) = w.send_one(1) {
        resent |= flags_of(&sent) == F_SYN | F_ACK && seq_of(&sent) == seq;
    }
    assert!(resent, "the SYN,ACK goes again before the end");
    ended(&mut w);
}

/// As above, with nothing asked of the host until the timer expires again: the
/// connection ends then, whether the resend went or not.
#[test]
fn a_half_open_connection_ends_at_the_next_expiry_at_the_latest() {
    let (mut w, _, syn, _) = half_open_with_syn(500);
    let start = w.now;
    w.now = start + 1000;
    let _ = w.arrive(1, &syn);
    w.now = start + 3000;
    while w.send_one(1).is_some() {}
    ended(&mut w);
}

/// As above, with the resend put off by the layer below.
#[test]
fn a_half_open_connection_ends_while_its_resend_waits_below() {
    let (mut w, _) = half_open(500);
    w.now += 1000;
    assert!(Layer::prepare(&mut w.hosts[1], w.now).is_some());
    Layer::deferred(&mut w.hosts[1], w.now);
    assert!(Layer::prepare(&mut w.hosts[1], w.now).is_none());
    ended(&mut w);
}

/// As above, with the user timeout set only after the resend was put off.
#[test]
fn a_user_timeout_set_while_the_resend_waits_below_ends_a_half_open_connection() {
    let (mut w, _, _, name) = half_open_with_syn(9000);
    w.now += 1000;
    assert!(Layer::prepare(&mut w.hosts[1], w.now).is_some());
    Layer::deferred(&mut w.hosts[1], w.now);
    let setting = TcpSetting::UserTimeoutMs(500);
    assert_eq!(
        w.call(1, TcpHostCall::Set { name, setting }),
        TcpHostAnswer::Taken
    );
    assert!(Layer::prepare(&mut w.hosts[1], w.now).is_none());
    ended(&mut w);
}

/// An ACK put off and taken up again after the resend has gone leaves the user
/// timeout where it was.
#[test]
fn an_ack_put_off_does_not_move_the_user_timeout() {
    let (mut w, seq, syn, _) = half_open_with_syn(1100);
    let start = w.now;
    w.now = start + 1000;
    assert_eq!(seq_of(&w.send_one(1).expect("the SYN,ACK again")), seq);
    let _ = w.arrive(1, &syn);
    assert!(Layer::prepare(&mut w.hosts[1], w.now).is_some());
    Layer::deferred(&mut w.hosts[1], w.now);
    Layer::unblocked(&mut w.hosts[1]);
    w.now = start + 1099;
    while w.send_one(1).is_some() {}
    assert_eq!(w.hosts[1].row_state(0), Some(TcpState::SynReceived));
    w.now = start + 1100;
    assert_eq!(w.send_one(1), None);
    ended(&mut w);
}

/// A resend put off again and again: the connection ends at its user timeout,
/// with the resend offered once more at that time.
#[test]
fn a_resend_put_off_twice_ends_at_the_user_timeout() {
    let (mut w, _) = half_open(1500);
    let start = w.now;
    w.now = start + 1000;
    for _ in 0..2 {
        assert!(Layer::prepare(&mut w.hosts[1], w.now).is_some());
        Layer::deferred(&mut w.hosts[1], w.now);
        assert!(Layer::prepare(&mut w.hosts[1], w.now).is_none());
        assert_eq!(w.hosts[1].row_state(0), Some(TcpState::SynReceived));
        Layer::unblocked(&mut w.hosts[1]);
    }
    w.now = start + 1500;
    assert!(Layer::prepare(&mut w.hosts[1], w.now).is_some());
    Layer::deferred(&mut w.hosts[1], w.now);
    assert!(Layer::prepare(&mut w.hosts[1], w.now).is_none());
    ended(&mut w);
}

/// The answer to the peer's second SYN waits below when the timer first
/// expires: that was not the resend, which still goes before the end.
#[test]
fn an_ack_put_off_before_the_expiry_is_not_the_resend() {
    let (mut w, seq, syn, _) = half_open_with_syn(500);
    let start = w.now;
    w.now = start + 10;
    let _ = w.arrive(1, &syn);
    assert!(Layer::prepare(&mut w.hosts[1], w.now).is_some());
    Layer::deferred(&mut w.hosts[1], w.now);
    w.now = start + 1000;
    let _ = w.arrive(1, &syn);
    assert_eq!(w.hosts[1].row_state(0), Some(TcpState::SynReceived));
    let mut resent = false;
    while let Some(sent) = w.send_one(1) {
        resent |= flags_of(&sent) == F_SYN | F_ACK && seq_of(&sent) == seq;
    }
    assert!(resent, "the SYN,ACK goes again before the end");
    ended(&mut w);
}

/// The peer's SYN comes again after the resend has gone, and the host is not
/// asked before the user timeout: the SYN,ACK owed for it goes before the end.
#[test]
fn an_answer_to_a_repeated_syn_goes_before_the_end() {
    let (mut w, seq, syn, _) = half_open_with_syn(1100);
    let start = w.now;
    w.now = start + 1000;
    assert_eq!(seq_of(&w.send_one(1).expect("the SYN,ACK again")), seq);
    w.now = start + 1050;
    let _ = w.arrive(1, &syn);
    w.now = start + 1100;
    let again = w.send_one(1).expect("the answer to the SYN");
    assert_eq!((flags_of(&again), seq_of(&again)), (F_SYN | F_ACK, seq));
    assert_eq!(w.send_one(1), None);
    ended(&mut w);
}

/// Past R2 no SYN,ACK goes again, so the user timeout does not wait for one
/// that the peer's repeated SYN asked for.
#[test]
fn a_resend_past_r2_does_not_hold_the_user_timeout() {
    let (mut w, _, syn, _) = half_open_with_syn(182_000);
    let start = w.now;
    for at in (500..=181_000).step_by(500) {
        w.now = start + at;
        while w.send_one(1).is_some() {}
    }
    let _ = w.arrive(1, &syn);
    assert_eq!(w.send_one(1), None);
    w.now = start + 181_999;
    assert_eq!(w.send_one(1), None);
    assert_eq!(w.hosts[1].row_state(0), Some(TcpState::SynReceived));
    w.now = start + 182_000;
    assert_eq!(w.send_one(1), None);
    ended(&mut w);
}

/// The repeated SYN comes just before R2 and its answer is not asked for until
/// R2 has passed: it can't go any more, and the user timeout does not wait.
#[test]
fn a_resend_that_r2_overtakes_does_not_hold_the_user_timeout() {
    let (mut w, _, syn, _) = half_open_with_syn(182_000);
    let start = w.now;
    for at in (500..=179_500).step_by(500) {
        w.now = start + at;
        while w.send_one(1).is_some() {}
    }
    w.now = start + 180_000;
    let _ = w.arrive(1, &syn);
    w.now = start + 180_001;
    assert_eq!(w.send_one(1), None);
    w.now = start + 181_999;
    assert_eq!(w.send_one(1), None);
    assert_eq!(w.hosts[1].row_state(0), Some(TcpState::SynReceived));
    w.now = start + 182_000;
    assert_eq!(w.send_one(1), None);
    ended(&mut w);
}

/// The SYN,ACK owed again while R2 and the user timeout are due, one before
/// the other or both at once: the wake names the user timeout, never a time
/// that has passed, and the connection ends there.
#[test]
fn the_wake_with_a_resend_owed_past_r2_is_the_user_timeout() {
    for over in [180_001, 180_002, 182_000] {
        let (mut w, _, syn, _) = half_open_with_syn(over);
        let start = w.now;
        for at in (500..=179_500).step_by(500) {
            w.now = start + at;
            while w.send_one(1).is_some() {}
        }
        w.now = start + 180_000;
        let _ = w.arrive(1, &syn);
        assert!(Layer::wake(&w.hosts[1]) <= w.now, "the answer is owed");
        w.now = start + 180_001;
        assert_eq!(w.send_one(1), None);
        if over > 180_001 {
            assert_eq!(w.hosts[1].row_state(0), Some(TcpState::SynReceived));
            assert_eq!(Layer::wake(&w.hosts[1]), start + over);
            w.now = start + over;
            assert_eq!(w.send_one(1), None);
        }
        ended(&mut w);
    }
}
