//! Witness for `RowReads.isn_due_passive`: a row whose ISS is still to be
//! chosen (`isn = Due`) has taken no peer SYN. `start_sending` (connect, and
//! the passive open of `accept_syn`) sets `Due`; the arrival of a SYN on a
//! LISTEN row chooses the ISS before it ends (RFC 9293 section 3.10.7.2); a
//! peer SYN that reaches a SYN-SENT row before its SYN left seats the ISS first
//! (lib.rs `seat_syn_iss` before `arrive_syn_sent`), so a crossing row is
//! never `Due`. A SYN,ACK at SND.MAX = ISS is answered with a reset and is
//! not taken, so the row stays SYN-SENT with no peer SYN.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;
use crate::common::Opens;

use common::*;
use fictionet_layer_tcp::{Bound, Ends, Isn, State, Syns};

fn ends() -> Ends {
    Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    }
}

fn back() -> Ends {
    Ends {
        network: B_TO_A,
        local_port: 80,
        remote_port: 10000,
    }
}

/// Connect: SYN-SENT with `isn = Due` and no peer SYN; B's SYN crosses
/// before A's SYN left: the row is SYN-RECEIVED with the ISS seated.
#[test]
fn crossing_syn_seats_before_it_is_taken() {
    for ecn in [false, true] {
        let mut a = made(65536, 3);
        let mut b = made(65536, 4);
        a.connect(0, ends(), 1).unwrap();
        b.connect(0, back(), 1).unwrap();
        a.rows[0].set_ecn(ecn);
        b.rows[0].set_ecn(ecn);
        let r = a.rows[0].incarnation;
        assert_eq!(r.state, State::SynSent);
        assert_eq!(r.isn, Isn::Due, "connect leaves the ISS to be chosen");
        assert_eq!(r.send.max, r.send.iss);
        let from_b = drain(&mut b, 2);
        assert_eq!(from_b.len(), 1);
        let _ = a.take(&B_TO_A, &from_b[0], Syns::Taken, 0, 3, 0);
        let r = a.rows[0].incarnation;
        assert_eq!(
            r.state,
            State::SynReceived,
            "ecn {ecn}: the crossing SYN is taken"
        );
        assert_eq!(r.isn, Isn::Seated, "ecn {ecn}: a crossing row is never Due");
        assert_eq!(
            r.send.max, r.send.iss,
            "ecn {ecn}: nothing of ours sent yet"
        );
    }
}

/// A SYN,ACK reaching a SYN-SENT row at SND.MAX = ISS (no ACK acceptable)
/// is not taken: the row stays SYN-SENT, `Due`, with no peer SYN.
#[test]
fn syn_ack_before_our_syn_is_not_taken() {
    let mut a = made(65536, 5);
    let mut b = made(65536, 6);
    a.connect(0, ends(), 1).unwrap();
    b.connect(0, back(), 1).unwrap();
    let from_b = drain(&mut b, 2);
    assert_eq!(from_b.len(), 1);
    for ack in [0u32, 7, 0x89ab_cdef] {
        let synack = with_ack(&B_TO_A, &with_flags(&B_TO_A, &from_b[0], F_ACK, 0), ack);
        let _ = a.take(&B_TO_A, &synack, Syns::Taken, 0, 3, 0);
        let r = a.rows[0].incarnation;
        assert_eq!(r.state, State::SynSent, "ack {ack}: SYN,ACK not taken");
        assert_eq!(r.isn, Isn::Due, "ack {ack}: ISS still to be chosen");
    }
}

/// The passive open: a LISTEN row takes the SYN (`accept_syn`), and its
/// SYN,ACK has not gone: its ISS is chosen, and the SYN,ACK carries it.
#[test]
fn passive_open_seats_when_the_syn_is_taken() {
    let mut a = made(65536, 8);
    let mut b = made(65536, 9);
    b.listen(0, 80, Bound::Any).unwrap();
    a.connect(0, ends(), 1).unwrap();
    let from_a = drain(&mut a, 2);
    assert_eq!(from_a.len(), 1);
    let _ = b.take(&A_TO_B, &from_a[0], Syns::Taken, 0, 3, 0);
    let r = b.rows[0].incarnation;
    assert_eq!(r.state, State::SynReceived);
    assert_eq!(r.isn, Isn::Seated, "the arrival of the SYN seats the ISS");
    assert_eq!(r.send.max, r.send.iss, "nothing of ours sent yet");
    let chosen = r.send.iss;
    let from_b = drain(&mut b, 4);
    assert!(!from_b.is_empty());
    let r = b.rows[0].incarnation;
    assert_eq!(r.send.iss, chosen, "the SYN,ACK carries the ISS chosen");
    assert!(r.send.iss < r.send.max);
}
