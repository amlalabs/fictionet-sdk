//! The user timeout of a connection whose segment the layer below put off
//! (RFC 9293 3.10.8): it ends the connection all the same.

use crate::common::two_hosts::{World, address};
use crate::common::{B_TO_A, F_ACK, F_SYN, bytes_of, seq_of};
use fictionet_core::Address;
use fictionet_core::layer::Layer;
use fictionet_interface_streams::tcp::{
    TcpHostAnswer, TcpHostCall, TcpName, TcpReport, TcpSetting, TcpState,
};
use fictionet_proto_tcp::segment::{Outgoing, Summary};

/// Host 0 connected at 0 ms, 100 octets sent at 1000 and unanswered. At 2001
/// the resend is prepared, and the layer below puts it off.
fn resend_put_off() -> (World, TcpName) {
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
    w.now = 1000;
    assert_eq!(w.send(0, name, &[7; 100], false), TcpHostAnswer::Taken);
    let _ = w.send_one(0).expect("the text");
    assert_eq!(w.send_one(0), None);
    w.now = 2001;
    assert_eq!(put_off_all(&mut w), 1);
    (w, name)
}

/// Asks for segments and puts each off, until there is none.
fn put_off_all(w: &mut World) -> usize {
    let mut count = 0;
    while Layer::prepare(&mut w.hosts[0], w.now).is_some() {
        Layer::deferred(&mut w.hosts[0], w.now);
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
    let _ = put_off_all(&mut w);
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
    let _ = put_off_all(&mut w);
    assert_eq!(w.hosts[0].row_state(0), Some(TcpState::Established));
    w.now = 2002;
    let _ = put_off_all(&mut w);
    assert_eq!(w.hosts[0].row_state(0), None, "1002 ms after 1000");
}
