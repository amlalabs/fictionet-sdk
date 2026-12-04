//! Witness for `RowEmitMinimalStep.hsend` (SendOk of the row emit), the
//! owed-reply conjunct of `SendRules`: with `owedReplies = .ack n :: _` the
//! segment sent must satisfy `ReplyOk (.ack n)`, which (as typed at
//! 5fd14321ef) needs SYN clear. In SYN-RECEIVED, once our <SYN,ACK>'s
//! retransmission timer is due, a repeated peer SYN (SEG.SEQ = IRS < RCV.NXT:
//! not acceptable, `.replyAck`, so `.ack RCV.NXT` is owed) is answered by
//! the retransmitted <SYN,ACK> at ISS with ACK = RCV.NXT. Before the timer
//! is due it is answered by a bare ACK at SND.NXT.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;
use crate::common::Opens;

use common::*;
use fictionet_layer_tcp::{Ends, State, Syns};

fn to_syn_received() -> (Host, Vec<u8>, u32, u32) {
    let mut a = made(65536, 31);
    let mut b = made(65536, 32);
    a.connect(
        0,
        Ends {
            network: A_TO_B,
            local_port: 10000,
            remote_port: 20000,
        },
        1,
    )
    .unwrap();
    b.connect(
        0,
        Ends {
            network: B_TO_A,
            local_port: 20000,
            remote_port: 10000,
        },
        1,
    )
    .unwrap();
    let _syn_a = drain(&mut a, 1);
    let syn_b = drain(&mut b, 1);
    assert_eq!(syn_b.len(), 1);
    let _ = a.take(&B_TO_A, &syn_b[0], Syns::Taken, 2);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    let first = drain(&mut a, 2);
    assert_eq!(first.len(), 1);
    assert_eq!(flags_of(&first[0]) & (F_SYN | F_ACK), F_SYN | F_ACK);
    assert!(!a.rows[0].incarnation.ack_owed, "the <SYN,ACK> answered");
    let (iss, rcv_nxt) = (seq_of(&first[0]), ack_of(&first[0]));
    (a, syn_b[0].clone(), iss, rcv_nxt)
}

#[test]
fn syn_received_answers_an_owed_ack_with_a_syn_ack_once_its_timer_is_due() {
    let (mut a, syn_b, iss, rcv_nxt) = to_syn_received();
    // B's SYN again, after A's <SYN,ACK> retransmission timer is due
    // (initial RTO 1 s from the send at 2).
    let r = a.rows[0].incarnation;
    let _ = a.take(&B_TO_A, &syn_b, Syns::Taken, 1002);
    let r2 = a.rows[0].incarnation;
    assert_eq!(r2.state, State::SynReceived);
    assert_eq!(r2.recv.next, r.recv.next, "not acceptable: below RCV.NXT");
    assert!(r2.ack_owed, "answered (.replyAck)");
    let out = drain(&mut a, 1002);
    assert_eq!(out.len(), 1, "one answer");
    assert_eq!(
        flags_of(&out[0]) & (F_SYN | F_ACK | F_RST | F_FIN),
        F_SYN | F_ACK,
        "the answer to the owed .ack is a <SYN,ACK>"
    );
    assert_eq!(seq_of(&out[0]), iss, "SEG.SEQ = ISS");
    assert_eq!(ack_of(&out[0]), rcv_nxt, "SEG.ACK = RCV.NXT");
    assert_eq!(text_len(&out[0]), 0);
}

#[test]
fn syn_received_answers_an_owed_ack_with_a_bare_ack_before_its_timer_is_due() {
    let (mut a, syn_b, iss, rcv_nxt) = to_syn_received();
    let _ = a.take(&B_TO_A, &syn_b, Syns::Taken, 1001);
    assert!(a.rows[0].incarnation.ack_owed);
    let out = drain(&mut a, 1001);
    assert_eq!(out.len(), 1);
    assert_eq!(flags_of(&out[0]) & (F_SYN | F_ACK | F_RST), F_ACK);
    assert_eq!(seq_of(&out[0]), iss.wrapping_add(1), "SND.NXT");
    assert_eq!(ack_of(&out[0]), rcv_nxt);
}
