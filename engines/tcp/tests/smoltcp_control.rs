//! Scenarios ported from smoltcp 0.14's TCP socket tests
//! (src/socket/tcp.rs): opening, closing, resets, timers, keep-alive and
//! TIME-WAIT. Each test checks only what RFC 9293 (and RFCs 5961, 6298,
//! 7323) require, never exact segment bytes.

mod support;

use fictionet_engine_tcp::{Command, Options, State, flags};
use support::*;

/// smoltcp `test_connect`: an active open sends a SYN, a SYN-ACK of it
/// moves to ESTABLISHED and is acknowledged (RFC 9293 section 3.10.7.3).
#[test]
fn connect() {
    let c = active(plain(), 1000, 5000, Options::absent());
    assert_eq!(c.host.tcp.state(), State::Established);
    assert_eq!(c.host.tcp.in_flight(), 0, "the SYN is acknowledged");
}

/// smoltcp `test_listen_syn` and `test_syn_received_ack`: LISTEN answers a
/// SYN with a SYN-ACK and an ACK of it moves to ESTABLISHED (RFC 9293
/// section 3.10.7.2 and the fifth step of 3.10.7.4).
#[test]
fn listen_syn_then_ack() {
    let c = passive(plain(), 1000, 5000, Options::absent());
    assert_eq!(c.host.tcp.state(), State::Established);
}

/// smoltcp `test_listen_syn_reject_ack`: an ACK in LISTEN draws
/// `<SEQ=SEG.ACK><CTL=RST>` and the connection stays in LISTEN (RFC 9293
/// section 3.10.7.2, second check).
#[test]
fn listen_ack_draws_reset() {
    let mut h = Host::new(plain(), 1000);
    assert!(h.command(Command::PassiveOpen));
    assert!(h.arrive(segment(5000, 4321, flags::ACK, 65535, &[])));
    let out = h.sent();
    assert_eq!(out.len(), 1);
    assert!(has(&out[0], flags::RST));
    assert_eq!(out[0].seq, 4321);
    assert_eq!(h.tcp.state(), State::Listen);
}
