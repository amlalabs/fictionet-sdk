//! A connection whose segment the link put off waits for the address until a
//! segment of it goes, the lookup fails or the connection ends. A failure
//! after that is not reported.

use crate::common::{F_RST, Host, Opens, flags_of, made, quoted_error};
use fictionet_core::layer::{Layer, Pulled, Takes};
use fictionet_interface_datagrams::{Up, Upward};
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall, TcpName, TcpSetting};
use fictionet_layer_tcp::{Bound, Ends};
use fictionet_proto_tcp::segment::Network;

#[path = "../wire/mod.rs"]
mod wire;

const HOP: u128 = 7;
const ENDS: Ends = Ends {
    network: Network::V6 {
        source: 0x2001_0db8_0000_0000_0000_0000_0000_0001,
        destination: 0x2001_0db8_0000_0000_0000_0000_0000_0002,
    },
    local_port: 10000,
    remote_port: 80,
};

fn call(host: &mut Host, now: u64, call: TcpHostCall) {
    assert_eq!(host.host_call(now, call), TcpHostAnswer::Taken);
}

/// A host with a connection in SYN-SENT whose user asked for reports.
fn opened() -> (Host, TcpName) {
    let mut a = made(4096, 1000);
    let name = a.connect(0, ENDS, 1).expect("OPEN");
    let setting = TcpSetting::Reports(true);
    call(&mut a, 1, TcpHostCall::Set { name, setting });
    (a, name)
}

/// The next segment waits for the address of its next hop, as the stack
/// says it when the link answers `Later`.
fn wait_for_address(host: &mut Host, now: u64) {
    assert!(host.prepare(now).is_some(), "a segment to send");
    host.waiting_for_v6(HOP);
    host.deferred(now);
}

/// A connection in SYN-SENT whose second SYN waits for the address; and the
/// packet of its first SYN.
fn syn_waits() -> (Host, TcpName, Vec<u8>) {
    let (mut a, name) = opened();
    let mut packet = vec![0; 1600];
    let (len, _) = wire::out(&mut a, 1, &mut packet).expect("the SYN");
    packet.truncate(len);
    wait_for_address(&mut a, 5000);
    (a, name, packet)
}

/// The connection `name` ended. Its user reads the reports of that, then the
/// resolution fails: the next OPEN is taken and nothing more is reported.
fn lookup_fails_then_open(mut a: Host, name: TcpName, now: u64) {
    let status = a.host_call(now, TcpHostCall::Status { name });
    assert!(
        matches!(status, TcpHostAnswer::Refused(_)),
        "the connection has ended: {status:?}"
    );
    while !matches!(Takes::pull(&mut a, now), Pulled::Nothing) {}
    a.failed_v6(now, HOP);
    a.connect(0, ENDS, now).expect("the next OPEN of the row");
    assert!(
        matches!(Takes::pull(&mut a, now), Pulled::Nothing),
        "a report for a connection that has ended"
    );
}

#[test]
fn a_failed_lookup_after_a_reset_reports_nothing() {
    let (mut a, name, syn) = syn_waits();
    // A host with no connection there answers the SYN with a reset.
    let mut b = made(4096, 900_000);
    wire::into(&mut b, 5001, &syn, 40);
    assert!(wire::moved(&mut b, &mut a, 5001), "the reset");
    lookup_fails_then_open(a, name, 5001);
}

#[test]
fn a_failed_lookup_after_an_abort_reports_nothing() {
    let (mut a, name, _) = syn_waits();
    call(&mut a, 5001, TcpHostCall::Abort { name });
    lookup_fails_then_open(a, name, 5001);
}

#[test]
fn a_failed_lookup_after_a_hard_icmp_error_reports_nothing() {
    let (mut a, name, syn) = syn_waits();
    // Destination Unreachable, port unreachable, quoting the SYN.
    let mut error = vec![1, 4, 0, 0, 0, 0, 0, 0];
    error.extend_from_slice(&syn);
    let e = quoted_error(&error, 0, 48, error.len() as u32, 6);
    let _ = Takes::arrive(&mut a, 5001, Up::Upward(Upward::Error { protocol: 6, e }));
    lookup_fails_then_open(a, name, 5001);
}

/// An established connection with an octet to send, and its peer.
fn octet_to_send() -> (Host, Host, TcpName) {
    let (mut a, name) = opened();
    let mut b = made(4096, 900_000);
    b.listen(0, 80, Bound::Any).expect("LISTEN");
    while wire::moved(&mut a, &mut b, 1) | wire::moved(&mut b, &mut a, 1) {}
    let (room, _) = a.send_room(name).expect("room to send");
    room[0] = 1;
    let (count, urgent) = (1, false);
    let send = TcpHostCall::SendWritten {
        name,
        count,
        urgent,
    };
    call(&mut a, 2, send);
    (a, b, name)
}

/// The lookup that the octet waited for found the address, and the octet
/// went. The next lookup of that address fails.
#[test]
fn a_later_lookup_that_fails_is_not_reported_once_the_segment_went() {
    let (mut a, _, _) = octet_to_send();
    wait_for_address(&mut a, 2);
    a.unblocked();
    wire::out(&mut a, 3, &mut vec![0; 1600]).expect("the octet");
    a.failed_v6(4, HOP);
    assert!(matches!(Takes::pull(&mut a, 4), Pulled::Nothing));
}

/// The octet goes again and waits for the address; then the first copy is
/// acknowledged, so nothing is left to go. The connection sent nothing since
/// it began to wait, so it is told when the lookup fails.
#[test]
fn a_lookup_that_fails_is_reported_also_once_the_octet_is_acknowledged() {
    let (mut a, mut b, _) = octet_to_send();
    assert!(wire::moved(&mut a, &mut b, 2), "the octet");
    wait_for_address(&mut a, 5000);
    assert!(wire::moved(&mut b, &mut a, 5000), "its acknowledgment");
    a.unblocked();
    assert!(a.prepare(5001).is_none(), "nothing is left to send");
    while !matches!(Takes::pull(&mut a, 5001), Pulled::Nothing) {}
    a.failed_v6(5002, HOP);
    assert!(!matches!(Takes::pull(&mut a, 5002), Pulled::Nothing));
}

/// The reset an ABORT owes waits for the address too. When the resolution
/// fails the user gets no report, and the reset still goes.
#[test]
fn a_failed_lookup_under_an_owed_reset_reports_nothing() {
    let (mut a, _, name) = octet_to_send();
    wait_for_address(&mut a, 2);
    call(&mut a, 2, TcpHostCall::Abort { name });
    wait_for_address(&mut a, 2);
    a.failed_v6(3, HOP);
    assert!(
        matches!(Takes::pull(&mut a, 3), Pulled::Nothing),
        "a report for a connection that has ended"
    );
    a.unblocked();
    let mut packet = vec![0; 1600];
    let (len, start) = wire::out(&mut a, 3, &mut packet).expect("the reset");
    assert_ne!(flags_of(&packet[start..len]) & F_RST, 0);
    a.connect(0, ENDS, 3).expect("the next OPEN of the row");
}
