//! The host asks to be polled no later than the user timeout of a connection
//! (RFC 9293 3.10.8), however the timeout started or started again.

use crate::common::two_hosts::{World, address};
use crate::common::{B_TO_A, F_ACK, F_SYN, bytes_of, seq_of};
use fictionet_core::Address;
use fictionet_core::layer::Layer;
use fictionet_interface_streams::tcp::{
    TcpHostAnswer, TcpHostCall, TcpName, TcpReport, TcpSetting, TcpState,
};
use fictionet_proto_tcp::segment::{Outgoing, Summary};

/// Host 0 opens at 1 ms, the time a host starts at, with a user timeout of
/// `ms`, and its SYN goes.
fn opening(ms: u64) -> (World, TcpName, u32) {
    let mut w = World::new(7);
    let open = TcpHostCall::OpenActive {
        row: 0,
        local_address: Address::v4(address(0)),
        local_port: 1000,
        remote_address: Address::v4(address(1)),
        remote_port: 80,
    };
    let TcpHostAnswer::Named(name) = w.call(0, open) else {
        panic!("the OPEN is taken")
    };
    set(&mut w, name, ms);
    let syn = w.send_one(0).expect("the SYN");
    (w, name, seq_of(&syn))
}

fn set(w: &mut World, name: TcpName, ms: u64) {
    let setting = TcpSetting::UserTimeoutMs(ms);
    assert_eq!(
        w.call(0, TcpHostCall::Set { name, setting }),
        TcpHostAnswer::Taken
    );
}

/// The peer acknowledges up to `acknowledgment` and offers `window`.
fn answer(w: &mut World, flags: u8, sequence: u32, acknowledgment: u32, window: u16) {
    let segment = Outgoing {
        source_port: 80,
        destination_port: 1000,
        sequence,
        acknowledgment,
        flags,
        window,
        urgent: 0,
        options: Summary::absent(),
    };
    let _ = w.arrive(0, &bytes_of(&B_TO_A, &segment, &[]));
}

/// As [`opening`], connected at 1 ms with the peer's window at `window`.
fn connected(ms: u64, window: u16) -> (World, TcpName, u32) {
    let (mut w, name, iss) = opening(ms);
    answer(&mut w, F_SYN | F_ACK, 5000, iss.wrapping_add(1), window);
    while w.send_one(0).is_some() {}
    assert_eq!(w.hosts[0].row_state(0), Some(TcpState::Established));
    (w, name, iss.wrapping_add(1))
}

/// The host asks for a poll no later than `at`, and the connection ends there,
/// not a millisecond before.
fn ends_at(mut w: World, at: u64) {
    let mut polls = 0;
    while w.now < at {
        let wake = Layer::wake(&w.hosts[0]);
        assert!(wake <= at, "polled at {wake}, but it is over at {at}");
        assert!(wake > w.now, "nothing is left at {}", w.now);
        w.now = if wake < at { wake } else { at - 1 };
        while w.send_one(0).is_some() {}
        assert!(w.hosts[0].row_state(0).is_some(), "open at {}", w.now);
        if wake == at {
            w.now = at;
        }
        polls += 1;
        assert!(polls < 100);
    }
    while w.send_one(0).is_some() {}
    assert_eq!(w.hosts[0].row_state(0), None, "over at {at}");
    let report = w.pull_report(0).expect("the program is told");
    assert_eq!(report.report, TcpReport::UserTimeout);
}

#[test]
fn from_the_first_syn() {
    let (w, _, _) = opening(2500);
    ends_at(w, 2501);
}

#[test]
fn from_the_text() {
    let (mut w, name, _) = connected(2500, 4000);
    w.now = 1000;
    assert_eq!(w.send(0, name, &[7; 100], false), TcpHostAnswer::Taken);
    while w.send_one(0).is_some() {}
    ends_at(w, 3500);
}

#[test]
fn again_from_an_ack_of_a_part() {
    let (mut w, name, first) = connected(2500, 4000);
    w.now = 1000;
    assert_eq!(w.send(0, name, &[7; 100], false), TcpHostAnswer::Taken);
    while w.send_one(0).is_some() {}
    w.now = 1200;
    answer(&mut w, F_ACK, 5001, first.wrapping_add(40), 4000);
    while w.send_one(0).is_some() {}
    ends_at(w, 3700);
}

/// Text that waits for a window of zero starts no timeout: the first probe
/// does.
#[test]
fn from_the_first_probe() {
    let (mut w, name, _) = connected(700, 0);
    assert_eq!(w.send(0, name, &[7; 100], false), TcpHostAnswer::Taken);
    assert_eq!(w.send_one(0), None);
    w.now = Layer::wake(&w.hosts[0]);
    let _ = w.send_one(0).expect("the probe");
    assert_eq!(w.send_one(0), None);
    let probed = w.now;
    ends_at(w, probed + 700);
}

/// An answer to the probe stops the timeout, and the next probe starts it
/// anew (RFC 9293 3.8.6.1, MUST-37).
#[test]
fn anew_from_the_probe_after_an_answer() {
    let (mut w, name, first) = connected(9000, 0);
    assert_eq!(w.send(0, name, &[7; 100], false), TcpHostAnswer::Taken);
    assert_eq!(w.send_one(0), None);
    w.now = Layer::wake(&w.hosts[0]);
    let _ = w.send_one(0).expect("the probe");
    w.now += 10;
    answer(&mut w, F_ACK, 5001, first, 0);
    while w.send_one(0).is_none() {
        w.now = Layer::wake(&w.hosts[0]);
    }
    assert_eq!(w.send_one(0), None);
    let probed = w.now;
    ends_at(w, probed + 9000);
}

#[test]
fn from_the_text_with_a_timeout_set_while_it_runs() {
    let (mut w, name, _) = connected(9000, 4000);
    w.now = 1000;
    assert_eq!(w.send(0, name, &[7; 100], false), TcpHostAnswer::Taken);
    while w.send_one(0).is_some() {}
    w.now = 1500;
    while w.send_one(0).is_some() {}
    set(&mut w, name, 800);
    ends_at(w, 1800);
}

/// A timeout already past when it is set is due now, also while the layer
/// below holds the segment back.
#[test]
fn a_timeout_already_past_is_due_now() {
    for below in [false, true] {
        let (mut w, name, _) = connected(9000, 4000);
        w.now = 1000;
        assert_eq!(w.send(0, name, &[7; 100], false), TcpHostAnswer::Taken);
        while w.send_one(0).is_some() {}
        w.now = 2001;
        assert!(Layer::prepare(&mut w.hosts[0], w.now).is_some());
        if below {
            Layer::deferred(&mut w.hosts[0], w.now);
            assert!(Layer::prepare(&mut w.hosts[0], w.now).is_none());
        }
        set(&mut w, name, 100);
        let wake = Layer::wake(&w.hosts[0]);
        assert!(wake <= w.now, "over since 1100, but polled at {wake}");
    }
}

#[test]
fn enabling_user_timeout_preserves_the_next_keep_alive() {
    let (mut w, name, first) = connected(u64::MAX, 4000);
    let setting = TcpSetting::KeepAliveMs(100_000);
    assert_eq!(
        w.call(0, TcpHostCall::Set { name, setting }),
        TcpHostAnswer::Taken
    );
    w.now = Layer::wake(&w.hosts[0]);
    let probe = w.send_one(0).expect("the first keep-alive");
    assert_eq!(seq_of(&probe), first.wrapping_sub(1));

    let next = Layer::wake(&w.hosts[0]);
    w.now += 1;
    assert!(w.now < next);
    set(&mut w, name, 5_000);
    assert_eq!(Layer::wake(&w.hosts[0]), next);

    w.now = next;
    let probe = w.send_one(0).expect("the next keep-alive");
    assert_eq!(seq_of(&probe), first.wrapping_sub(1));
}
