//! RFC 6298 scenarios. smoltcp_control::timer_retransmit covers section
//! 2.1's initial RTO with defaults; rtt_estimator covers section 2.2's
//! first sample, granularity, floor and ceiling. smoltcp_send::
//! no_retransmission_before_rto, full_ack_stops_retransmission,
//! partial_ack_restarts_retransmission_timer, retransmit_first_unacknowledged,
//! retransmission_backs_off and established_retransmit_for_dup_ack cover
//! sections 5.1 through 5.6. Only Karn and SYN timeout recovery are added.

mod support;

use fictionet_engine_tcp::{Options, State, UserCall, flags};
use support::*;

/// RFC 6298 section 3: "RTT samples MUST NOT be made using segments
/// that were retransmitted". Section 5: "once a new RTT measurement is
/// obtained ... the computations outlined in Section 2 are performed".
/// Without timestamps, a late ACK keeps backoff until fresh data is sampled.
#[test]
fn karn_keeps_backoff_until_an_unambiguous_sample() {
    let mut c = active(plain(), 1000, 5000, Options::absent());
    assert!(c.host.command(UserCall::Send {
        data: octets(b"lost"),
        urgent: false,
        push: true,
    }));
    let initial = c.host.sent();
    assert!(
        initial
            .iter()
            .any(|p| p.seq == 1001 && !p.payload.is_empty())
    );
    assert!(initial.iter().all(|p| p.options.timestamps.is_none()));
    let before = c.host.tcp.rto();
    c.host.advance(before);
    let out = c.host.sent();
    assert!(out.iter().any(|p| p.seq == 1001 && !p.payload.is_empty()));
    let backed_off = c.host.tcp.rto();
    assert_eq!(backed_off, 2 * before);
    c.host.advance(100);
    assert!(
        c.host
            .arrive(segment(c.peer_next, 1005, flags::ACK, 65535, &[]))
    );
    c.host.sent();
    assert_eq!(c.host.tcp.in_flight(), 0);
    assert_eq!(
        c.host.tcp.rto(),
        backed_off,
        "ambiguous ACK cannot collapse backoff"
    );
    assert!(c.host.command(UserCall::Send {
        data: octets(b"fresh"),
        urgent: false,
        push: true,
    }));
    assert!(
        c.host
            .sent()
            .iter()
            .any(|p| p.seq == 1005 && !p.payload.is_empty())
    );
    assert_eq!(c.host.tcp.rto(), backed_off);
    c.host.advance(100);
    assert!(
        c.host
            .arrive(segment(c.peer_next, 1010, flags::ACK, 65535, &[]))
    );
    assert_eq!(c.host.tcp.in_flight(), 0);
    assert!(
        c.host.tcp.rto() < backed_off,
        "fresh RTT sample can collapse backoff"
    );
    assert_eq!(c.host.tcp.state(), State::Established);
}

/// RFC 6298 section 5.7: "If the timer expires awaiting the ACK of a
/// SYN segment and the TCP implementation is using an RTO less than
/// 3 seconds, the RTO MUST be re-initialized to 3 seconds when data
/// transmission begins".
#[test]
fn syn_timeout_reinitializes_data_rto_to_three_seconds() {
    let mut h = Host::new(plain(), 1000);
    assert!(h.command(h.active_open()));
    h.sent();
    h.advance(h.tcp.rto());
    assert!(h.sent().iter().any(|p| has(p, flags::SYN) && p.seq == 1000));
    assert!(
        h.tcp.rto() < 3000,
        "one timeout from the default initial RTO"
    );
    h.advance(100);
    assert!(h.arrive(segment(5000, 1001, flags::SYN | flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.state(), State::Established);
    h.sent();
    assert!(h.command(UserCall::Send {
        data: octets(b"data"),
        urgent: false,
        push: true,
    }));
    let out = h.sent();
    assert!(out.iter().any(|p| p.seq == 1001 && !p.payload.is_empty()));
    assert!(
        h.tcp.rto() >= 3000,
        "post-SYN-timeout data RTO={}",
        h.tcp.rto()
    );
    h.advance(2999);
    assert!(
        h.sent().iter().all(|p| p.payload.is_empty()),
        "data must not retransmit before three seconds"
    );
}
