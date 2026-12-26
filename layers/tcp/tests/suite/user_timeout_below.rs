//! The user timeout of a connection whose segment the layer below put off
//! (RFC 9293 3.10.8): it ends the connection all the same, also when the
//! segment never went.

use crate::common::two_hosts::{World, address};
use crate::common::{B_TO_A, F_ACK, F_SYN, bytes_of, flags_of, seq_of};
use fictionet_core::Address;
use fictionet_core::layer::Layer;
use fictionet_interface_streams::tcp::{
    TcpBound, TcpHostAnswer, TcpHostCall, TcpName, TcpReport, TcpSetting, TcpState,
};
use fictionet_proto_tcp::segment::{Outgoing, Summary};

/// Host 0 opens a connection to host 1 at 0 ms, and its SYN waits.
fn dial() -> (World, TcpName) {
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
    (w, name)
}

/// [`dial`], with the connection open and nothing in flight.
fn open() -> (World, TcpName) {
    let (mut w, name) = dial();
    let syn = w.send_one(0).expect("the SYN");
    let answer = Outgoing {
        source_port: 80,
        destination_port: 1000,
        sequence: 5000,
        acknowledgment: seq_of(&syn).wrapping_add(1),
        flags: F_SYN | F_ACK,
        window: 4000,
        urgent: 0,
        options: Summary::absent(),
    };
    let _ = w.arrive(0, &bytes_of(&B_TO_A, &answer, &[]));
    while w.send_one(0).is_some() {}
    assert_eq!(w.hosts[0].row_state(0), Some(TcpState::Established));
    (w, name)
}

/// 100 octets sent at 1000 ms and unanswered. At 2001 the resend is prepared,
/// and the layer below puts it off.
fn resend_put_off() -> (World, TcpName) {
    let (mut w, name) = open();
    w.now = 1000;
    assert_eq!(w.send(0, name, &[7; 100], false), TcpHostAnswer::Taken);
    let _ = w.send_one(0).expect("the text");
    assert_eq!(w.send_one(0), None);
    w.now = 2001;
    assert_eq!(put_off_all(&mut w, 0), 1);
    (w, name)
}

/// Asks for segments and puts each off, until there is none.
fn put_off_all(w: &mut World, host: usize) -> usize {
    let mut count = 0;
    while Layer::prepare(&mut w.hosts[host], w.now).is_some() {
        Layer::deferred(&mut w.hosts[host], w.now);
        count += 1;
        assert!(count < 10, "a segment put off comes back for ever");
    }
    count
}

/// The user timeout is set, to a time already past, while the resend waits.
#[test]
fn a_user_timeout_already_past_ends_a_connection_that_waits_below() {
    let (mut w, name) = resend_put_off();
    let setting = TcpSetting::UserTimeoutMs(100);
    let _ = w.call(0, TcpHostCall::Set { name, setting });
    let _ = put_off_all(&mut w, 0);
    assert_eq!(w.hosts[0].row_state(0), None, "unanswered since 1000");
    let report = w.pull_report(0).expect("the program is told");
    assert_eq!(report.report, TcpReport::UserTimeout);
}

/// A user timeout still to come leaves the connection and its segment.
#[test]
fn a_user_timeout_still_to_come_leaves_a_connection_that_waits_below() {
    let (mut w, name) = resend_put_off();
    let setting = TcpSetting::UserTimeoutMs(1002);
    let _ = w.call(0, TcpHostCall::Set { name, setting });
    let _ = put_off_all(&mut w, 0);
    assert_eq!(w.hosts[0].row_state(0), Some(TcpState::Established));
    w.now = 2002;
    let _ = put_off_all(&mut w, 0);
    assert_eq!(w.hosts[0].row_state(0), None, "1002 ms after 1000");
}

/// The segment that waits below in [`ends_unsent`].
#[derive(Clone, Copy, Debug)]
enum First {
    Syn,
    SynAck,
    Text,
    Fin,
}

/// `first` is put off at each time the host asks for, from the time it is
/// made until it `goes`, if it does, and it is not answered. The connection
/// ends 1500 ms after it was made, whether the user timeout was set before
/// (`early`) or after the segment was put off.
fn ends_unsent(first: First, early: bool, goes: Option<u64>) {
    let (mut w, name) = match first {
        First::Syn | First::SynAck => dial(),
        First::Text | First::Fin => open(),
    };
    let (host, name) = if matches!(first, First::SynAck) {
        let listen = TcpHostCall::OpenPassive {
            row: 0,
            local_port: 80,
            bound: TcpBound::Any,
        };
        let TcpHostAnswer::Named(listener) = w.call(1, listen) else {
            panic!("the OPEN is taken")
        };
        (1, listener)
    } else {
        (0, name)
    };
    let set = TcpHostCall::Set {
        name,
        setting: TcpSetting::UserTimeoutMs(1500),
    };
    if early {
        let _ = w.call(host, set);
    }
    w.now = 1000;
    match first {
        First::Syn => {}
        First::SynAck => {
            let syn = w.send_one(0).expect("the SYN");
            let _ = w.arrive(1, &syn);
        }
        First::Text => assert_eq!(w.send(0, name, &[7; 100], false), TcpHostAnswer::Taken),
        First::Fin => {
            let _ = w.call(0, TcpHostCall::Close { name });
        }
    }
    assert_eq!(put_off_all(&mut w, host), 1, "{first:?}");
    if !early {
        let _ = w.call(host, set);
    }
    if let Some(goes) = goes {
        w.now = goes;
        let _ = w.send_one(host).expect("the segment");
        assert_eq!(w.send_one(host), None);
    }
    while w.hosts[host].row_state(0).is_some() {
        assert!(
            w.now < 2500,
            "{first:?}, set early {early}: open at {}",
            w.now
        );
        w.now = Layer::wake(&w.hosts[host]).max(w.now + 1);
        let _ = put_off_all(&mut w, host);
    }
    assert_eq!(w.now, 2500, "{first:?}, set early {early}");
    let report = w.pull_report(host).expect("the program is told");
    assert_eq!(report.report, TcpReport::UserTimeout);
}

/// "If data is not successfully delivered to the destination within the
/// timeout period, the TCP endpoint will abort the connection" (RFC 9293
/// 3.9.1.1), also when it never went.
#[test]
fn a_user_timeout_ends_a_connection_whose_first_segment_never_went() {
    for first in [First::Syn, First::SynAck, First::Text, First::Fin] {
        for early in [true, false] {
            ends_unsent(first, early, None);
        }
    }
}

/// The same limit holds when the layer below takes the segment 500 ms after
/// it was made: the wait is part of the timeout period.
#[test]
fn a_user_timeout_counts_the_wait_of_a_first_segment_below() {
    for first in [First::Syn, First::SynAck, First::Text, First::Fin] {
        for early in [true, false] {
            ends_unsent(first, early, Some(1500));
        }
    }
}

/// A listener's SYN,ACK put off at 1000 ms, under a user timeout that is over
/// before its first resend at 2000. The connection waits for that resend, also
/// when the peer's SYN comes again just before it.
#[test]
fn a_syn_ack_put_off_is_offered_again_before_the_user_timeout_ends_it() {
    let (mut w, _) = dial();
    let listen = TcpHostCall::OpenPassive {
        row: 0,
        local_port: 80,
        bound: TcpBound::Any,
    };
    let TcpHostAnswer::Named(name) = w.call(1, listen) else {
        panic!("the OPEN is taken")
    };
    let setting = TcpSetting::UserTimeoutMs(500);
    let _ = w.call(1, TcpHostCall::Set { name, setting });
    w.now = 1000;
    let syn = w.send_one(0).expect("the SYN");
    let _ = w.arrive(1, &syn);
    assert_eq!(put_off_all(&mut w, 1), 1);
    w.now = 2000;
    let _ = w.arrive(1, &syn);
    let offered = w.send_one(1).expect("the SYN,ACK is due again");
    assert_eq!(flags_of(&offered), F_SYN | F_ACK);
    assert_eq!(w.hosts[1].row_state(0), Some(TcpState::SynReceived));
}
