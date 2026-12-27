//! The reports a user has not read yet (RFC 9293 section 3.9.1.8): what a
//! failed IPv6 address resolution is reported as, and which report a newer
//! one takes the place of.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::{Host, Opens, icmp_error, made, pull, seq_of};
use fictionet_core::layer::{Layer, Pulled, Takes};
use fictionet_interface_datagrams::IcmpMessage;
use fictionet_interface_streams::Notice;
use fictionet_interface_streams::tcp::{TcpName, TcpReport, TcpState};
use fictionet_layer_tcp::Ends;
use fictionet_proto_tcp::segment::Network;

const ENDS: Ends = Ends {
    network: Network::V6 {
        source: 0xfe80 << 112 | 1,
        destination: 0xfe80 << 112 | 2,
    },
    local_port: 10000,
    remote_port: 80,
};

/// The report of an `ICMPv6` Destination Unreachable with `code`.
const fn unreachable(code: u8) -> TcpReport {
    TcpReport::Icmp {
        ipv6: true,
        kind: 1,
        code,
    }
}

/// Every report `a` holds, read at `now`; all are of `name`.
fn read(a: &mut Host, name: TcpName, now: u64) -> Vec<TcpReport> {
    let mut reports = Vec::new();
    while let Pulled::Up(Notice::Report(r)) = Takes::pull(a, now) {
        assert_eq!(r.name, name);
        reports.push(r.report);
    }
    reports
}

/// No ICMPv6 message came: the link gave up on the next hop's address (RFC
/// 4861 section 7.2.2). The connection goes on (RFC 9293 MUST-56).
#[test]
fn failed_ipv6_resolution_is_reported_as_address_unreachable() {
    let mut a = made(4096, 1181);
    let name = a.connect(0, ENDS, 1).unwrap();
    assert!(a.prepare(1).is_some(), "the SYN");
    a.waiting_for_v6(7);
    a.deferred(1);
    assert_eq!(read(&mut a, name, 2), []);
    a.failed_v6(3_001, 7);
    assert_eq!(read(&mut a, name, 3_001), [unreachable(3)]);
    assert_eq!(a.status(name).unwrap().state, TcpState::SynSent);
}

#[test]
fn an_unread_icmp_report_is_replaced_by_the_next_and_by_no_other_kind() {
    let mut a = made(4096, 1181);
    let name = a.connect(0, ENDS, 1).unwrap();
    let mut out = [0; 1600];
    assert!(pull(&mut a, &mut out, 1).is_some(), "the SYN");
    let iss = seq_of(&out);
    let error = |a: &mut Host, code| {
        let message = IcmpMessage {
            kind: 1,
            code,
            rest: [0; 4],
        };
        let _ = icmp_error(a, 0, message, iss);
    };
    error(&mut a, 0);
    error(&mut a, 3);
    assert_eq!(read(&mut a, name, 1), [unreachable(3)]);

    // The SYN goes again after 1, 3 and 7 s: R1.
    error(&mut a, 3);
    for now in [1_001, 3_001, 7_001] {
        assert!(pull(&mut a, &mut out, now).is_some(), "at {now}");
    }
    error(&mut a, 0);
    assert_eq!(
        read(&mut a, name, 7_001),
        [unreachable(0), TcpReport::ExcessiveRetransmission]
    );
}
