//! Checks before proving (calls 22 and 24, rulings 2026-12-03) for the owed-replies clause of
//! `SendRules` on the row emit (`TcpLayerTopEmitSendHOwedReply.owed_of_ctx`).
//!
//! * `fin_wait_1_syn_ack_after_text_past_owed_ack`: call 22's trace with peer text taken in
//!   FIN-WAIT-1 between the owed ACK and the SYN,ACK, so RCV.NXT is past the owed `n`. The
//!   SYN,ACK goes at ISS with SND.UNA = ISS, no FIN, no text, and SEG.ACK = RCV.NXT >= n.
//! * `ack_data_owed_then_send` and `ack_data_owed_then_keep_alive_due`: call 24's
//!   `.ackData` arm. While the ACK completing an active open is owed, the row has
//!   SND.NXT = SND.MAX = SND.UNA past ISS and `resend` = No, after a user SEND and after the
//!   keep-alive time passes; the first segment then goes at SND.MAX without SYN.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;
use crate::common::Opens;

use common::*;
use fictionet_layer_tcp::{Bound, Ends, State, Syns};
use fictionet_proto_tcp::segment::{self, Outgoing, Summary};

const A_ENDS: Ends = Ends {
    network: A_TO_B,
    local_port: 10000,
    remote_port: 80,
};

fn dump(tag: &str, out: &[Vec<u8>]) {
    for s in out {
        println!(
            "{tag}: flags={:#04x} seq={} ack={} text={}",
            flags_of(s),
            seq_of(s),
            ack_of(s),
            text_len(s)
        );
    }
}

#[test]
fn fin_wait_1_syn_ack_after_text_past_owed_ack() {
    let mut a = made(65536, 41);
    let mut b = made(65536, 42);
    b.listen(0, 80, Bound::Any).unwrap();
    a.connect(0, A_ENDS, 1).unwrap();
    let syn_a = drain(&mut a, 1);
    assert_eq!(syn_a.len(), 1);
    let _ = b.take(&A_TO_B, &syn_a[0], Syns::Taken, 1);
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    let first = drain(&mut b, 1);
    dump("syn-ack", &first);
    assert_eq!(first.len(), 1);
    let (iss, rcv_nxt) = (seq_of(&first[0]), ack_of(&first[0]));

    b.rows[0].close().unwrap();
    let fin = drain(&mut b, 10);
    dump("fin", &fin);
    assert_eq!(fin.len(), 1);
    let r = b.rows[0].incarnation;
    assert_eq!(r.state, State::FinWait1);
    assert_eq!(r.send.una, r.send.iss);

    // A's SYN again at B's retransmission time: an ACK of RCV.NXT owed.
    let rto_at = b.rows[0].incarnation.timers.retransmit;
    let _ = b.take(&A_TO_B, &syn_a[0], Syns::Taken, rto_at);
    assert!(b.rows[0].incarnation.ack_owed);
    let n = b.rows[0].incarnation.recv.next;

    // Peer text at RCV.NXT, acknowledging nothing new (SEG.ACK = ISS = SND.UNA).
    let text = [7u8; 9];
    let out = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: rcv_nxt,
        acknowledgment: iss,
        flags: F_ACK,
        window: 65535,
        urgent: 0,
        options: Summary::absent(),
    };
    let header = segment::encode(&A_TO_B, &out, &text).expect("fits");
    let mut seg = header.bytes[..header.len as usize].to_vec();
    seg.extend_from_slice(&text);
    let _ = b.take(&A_TO_B, &seg, Syns::Taken, rto_at);
    let r = b.rows[0].incarnation;
    println!(
        "after text: state={:?} next={} max={} una={} iss={} rcv.next={} n={} ack_owed={}",
        r.state, r.send.next, r.send.max, r.send.una, r.send.iss, r.recv.next, n, r.ack_owed
    );
    assert_eq!(r.state, State::FinWait1);
    assert_eq!(r.send.una, r.send.iss, "our SYN is still unacknowledged");
    assert!(r.recv.next > n, "RCV.NXT moved past the owed n");

    let out = drain(&mut b, rto_at);
    dump("answer", &out);
    assert!(!out.is_empty());
    assert_eq!(
        flags_of(&out[0]) & (F_SYN | F_ACK | F_RST | F_FIN),
        F_SYN | F_ACK
    );
    assert_eq!(seq_of(&out[0]), iss, "SEG.SEQ = ISS");
    assert_eq!(text_len(&out[0]), 0, "no text on the SYN,ACK");
    assert_eq!(ack_of(&out[0]), wire_u32(r.recv.next), "SEG.ACK = RCV.NXT");
    assert!(
        ack_of(&out[0]).wrapping_sub(wire_u32(n)) < 1 << 31,
        "SEG.ACK >= n"
    );
}

fn wire_u32(v: u64) -> u32 {
    fictionet_layer_tcp::wire(v)
}

/// A's row with the SYN,ACK taken at `at`: `.ackData` owed, nothing sent since.
fn ack_data_owed(keep_alive: Option<u64>, at: u64) -> (Host, u32) {
    let mut a = made(65536, 45);
    let mut b = made(65536, 46);
    b.listen(0, 80, Bound::Any).unwrap();
    a.connect(0, A_ENDS, 1).unwrap();
    if let Some(ms) = keep_alive {
        a.rows[0].set_keep_alive(ms);
    }
    let syn_a = drain(&mut a, 1);
    let iss = seq_of(&syn_a[0]);
    let _ = b.take(&A_TO_B, &syn_a[0], Syns::Taken, 1);
    let synack = drain(&mut b, 1);
    assert_eq!(synack.len(), 1);
    let _ = a.take(&B_TO_A, &synack[0], Syns::Taken, at);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert!(a.rows[0].incarnation.ack_owed);
    (a, iss)
}

fn check_row(a: &Host, tag: &str) {
    let r = a.rows[0].incarnation;
    println!(
        "{tag}: state={:?} next={} max={} una={} iss={} resend={:?} ack_owed={}",
        r.state, r.send.next, r.send.max, r.send.una, r.send.iss, r.resend, r.ack_owed
    );
    assert_eq!(r.send.next, r.send.max);
    assert_eq!(r.send.una, r.send.max);
    assert!(r.send.iss < r.send.una, "our SYN acknowledged");
    assert_eq!(format!("{:?}", r.resend), "No");
}

#[test]
fn ack_data_owed_then_send() {
    let (mut a, iss) = ack_data_owed(None, 2);
    check_row(&a, "taken");
    a.rows[0].send(&[5u8; 100]).unwrap();
    check_row(&a, "after send");
    let out = drain(&mut a, 2);
    dump("answer", &out);
    assert!(!out.is_empty());
    assert_eq!(flags_of(&out[0]) & (F_SYN | F_ACK | F_RST), F_ACK);
    assert_eq!(seq_of(&out[0]), iss.wrapping_add(1), "SEG.SEQ = SND.MAX");
}

#[test]
fn ack_data_owed_then_keep_alive_due() {
    let (mut a, iss) = ack_data_owed(Some(1), 2);
    check_row(&a, "taken");
    // Well past the keep-alive time, nothing sent yet.
    let later = 100_000;
    let out = drain(&mut a, later);
    dump("answer", &out);
    assert!(!out.is_empty());
    assert_eq!(flags_of(&out[0]) & (F_SYN | F_ACK | F_RST), F_ACK);
    assert_eq!(seq_of(&out[0]), iss.wrapping_add(1), "SEG.SEQ = SND.MAX");
}

#[test]
fn ack_data_owed_at_syn_timeout_then_send() {
    // The SYN,ACK taken as our SYN's retransmission timer is due.
    let mut a = made(65536, 47);
    let mut b = made(65536, 48);
    b.listen(0, 80, Bound::Any).unwrap();
    a.connect(0, A_ENDS, 1).unwrap();
    let syn_a = drain(&mut a, 1);
    let iss = seq_of(&syn_a[0]);
    let _ = b.take(&A_TO_B, &syn_a[0], Syns::Taken, 1);
    let synack = drain(&mut b, 1);
    let rto_at = a.rows[0].incarnation.timers.retransmit;
    let _ = a.take(&B_TO_A, &synack[0], Syns::Taken, rto_at);
    check_row(&a, "taken at rto");
    a.rows[0].send(&[5u8; 10]).unwrap();
    check_row(&a, "after send");
    let out = drain(&mut a, rto_at);
    dump("answer", &out);
    assert_eq!(flags_of(&out[0]) & (F_SYN | F_ACK | F_RST), F_ACK);
    assert_eq!(seq_of(&out[0]), iss.wrapping_add(1));
}
