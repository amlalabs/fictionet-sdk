//! Witnesses for the owed-replies conjunct of `SendRules` on the row emit
//! (`TcpLayerTopEmitSendHOwedReply.owed_of_ctx`): the segment sent with
//! `owedReplies = r :: _` must satisfy `ReplyOk r`.
//!
//! * `fin_wait_1_answers_an_owed_ack_with_a_syn_ack`: a row closed in
//!   SYN-RECEIVED has sent its FIN (FIN-WAIT-1, SND.UNA = ISS; the log's
//!   phase is `.synchronized`, since `ourFinSeq` is set). Its retransmission
//!   timer is due when the peer's old SYN arrives (not acceptable: `.ack
//!   RCV.NXT` owed); the timer pulls SND.NXT back to ISS, so the segment sent
//!   is the <SYN,ACK> at ISS. `ReplyOk (.ack n)` allows SYN only in phase
//!   `.synReceived`.
//! * `crossing_syn_past_r2_is_answered_by_its_syn_ack`: a SYN-SENT row
//!   whose SYN has timed out past R1 takes a crossing SYN once R2 has passed
//!   but before its next timeout (`<SYN,ACK>` owed, SND.NXT = ISS <
//!   SND.MAX). The first SYN,ACK after the crossing SYN is not held back by
//!   R2 (RFC 9293 section 3.10.7.3; Linux `tcp_send_synack`); the R2 close
//!   comes at the next timer expiry.
//! * `syn_ack_at_the_syn_timeout_is_answered_at_snd_max`: the `.ackData`
//!   case, a SYN,ACK taken at the moment our SYN's timer is due.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;
use crate::common::Opens;

use common::*;
use fictionet_layer_tcp::{Bound, Ends, State, Syns};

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
fn fin_wait_1_answers_an_owed_ack_with_a_syn_ack() {
    let mut a = made(65536, 41);
    let mut b = made(65536, 42);
    b.listen(0, 80, Bound::Any).unwrap();
    a.connect(0, A_ENDS, 1).unwrap();
    let syn_a = drain(&mut a, 1);
    assert_eq!(syn_a.len(), 1);
    let _ = b.take(&A_TO_B, &syn_a[0], Syns::Taken, 0, 1, 0);
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    let first = drain(&mut b, 1);
    dump("syn-ack", &first);
    assert_eq!(first.len(), 1);
    assert_eq!(flags_of(&first[0]) & (F_SYN | F_ACK), F_SYN | F_ACK);
    let (iss, rcv_nxt) = (seq_of(&first[0]), ack_of(&first[0]));

    // CLOSE in SYN-RECEIVED: the FIN goes, FIN-WAIT-1 with our SYN unacknowledged.
    b.rows[0].close().unwrap();
    let fin = drain(&mut b, 10);
    dump("fin", &fin);
    assert_eq!(fin.len(), 1);
    assert_eq!(flags_of(&fin[0]) & (F_FIN | F_SYN | F_ACK), F_FIN | F_ACK);
    assert_eq!(seq_of(&fin[0]), iss.wrapping_add(1));
    let r = b.rows[0].incarnation;
    assert_eq!(r.state, State::FinWait1);
    assert_eq!(r.send.una, r.send.iss);
    assert!(!r.ack_owed);

    // A's SYN again, at B's retransmission time: not acceptable, an ACK owed.
    let rto_at = b.rows[0].incarnation.timers.retransmit;
    println!("rto_at={rto_at}");
    let _ = b.take(&A_TO_B, &syn_a[0], Syns::Taken, 0, rto_at, 0);
    let r2 = b.rows[0].incarnation;
    println!(
        "after: state={:?} ack_owed={} next={} max={} iss={}",
        r2.state, r2.ack_owed, r2.send.next, r2.send.max, r2.send.iss
    );
    assert_eq!(r2.state, State::FinWait1);
    assert!(r2.ack_owed, "the old SYN is answered");
    let out = drain(&mut b, rto_at);
    dump("answer", &out);
    assert!(!out.is_empty());
    assert_eq!(
        flags_of(&out[0]) & (F_SYN | F_ACK | F_RST | F_FIN),
        F_SYN | F_ACK,
        "the first segment after the owed .ack is a <SYN,ACK>"
    );
    assert_eq!(seq_of(&out[0]), iss, "SEG.SEQ = ISS");
    assert_eq!(ack_of(&out[0]), rcv_nxt);
}

#[test]
fn crossing_syn_past_r2_is_answered_by_its_syn_ack() {
    let mut a = made(65536, 43);
    let mut b = made(65536, 44);
    a.connect(0, A_ENDS, 1).unwrap();
    b.connect(
        0,
        Ends {
            network: B_TO_A,
            local_port: 80,
            remote_port: 10000,
        },
        1,
    )
    .unwrap();
    let syn_a = drain(&mut a, 1);
    assert_eq!(syn_a.len(), 1);
    let syn_b = drain(&mut b, 1);
    assert_eq!(syn_b.len(), 1);
    let iss = seq_of(&syn_a[0]);
    let since = a.rows[0].incarnation.retrans.retry_since;
    let r2 = a.rows[0].incarnation.retrans.r2_syn_ms;
    println!("since={since} r2={r2}");
    // Our SYN times out until the next timeout would come after R2.
    loop {
        let t = a.rows[0].incarnation.timers.retransmit;
        if t >= since + r2 {
            break;
        }
        let again = drain(&mut a, t);
        dump(&format!("syn@{t}"), &again);
        assert_eq!(a.rows[0].incarnation.state, State::SynSent);
    }
    let at = since + r2;
    let r = a.rows[0].incarnation;
    println!(
        "at={at} next timeout={} retransmissions={}",
        r.timers.retransmit, r.retrans.retransmissions
    );
    assert!(at < r.timers.retransmit);
    assert!(r.retrans.retransmissions > 3);
    // B's SYN crosses: SYN-RECEIVED, <SYN,ACK> owed at ISS.
    let _ = a.take(&B_TO_A, &syn_b[0], Syns::Taken, 0, at, 0);
    let r = a.rows[0].incarnation;
    println!(
        "crossed: state={:?} next={} max={} iss={} ack_owed={} retransmissions={}",
        r.state, r.send.next, r.send.max, r.send.iss, r.ack_owed, r.retrans.retransmissions
    );
    assert_eq!(r.state, State::SynReceived);
    assert_eq!(r.send.next, r.send.iss);
    assert!(r.send.iss < r.send.max);
    let out = drain(&mut a, at);
    dump("answer", &out);
    assert_eq!(out.len(), 1);
    assert_eq!(
        flags_of(&out[0]) & (F_SYN | F_ACK | F_RST | F_FIN),
        F_SYN | F_ACK,
        "the first SYN,ACK after the crossing SYN goes whatever R2 says"
    );
    assert_eq!(seq_of(&out[0]), iss, "SEG.SEQ = ISS");
    // No second SYN,ACK before the timer; the R2 close at the timer. The
    // SYN,ACK at SND.UNA restarted the retransmission timer (`sent`).
    let timeout = a.rows[0].incarnation.timers.retransmit;
    assert!(at < timeout && timeout < u64::MAX);
    let quiet = drain(&mut a, timeout - 1);
    dump("before timer", &quiet);
    assert!(
        quiet.iter().all(|s| flags_of(s) & F_SYN == 0),
        "no second SYN,ACK before the timer"
    );
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    let last = drain(&mut a, timeout);
    dump("timer", &last);
    assert!(
        last.iter().all(|s| flags_of(s) & F_SYN == 0),
        "nothing sent again past R2"
    );
    assert_eq!(
        a.rows[0].incarnation.state,
        State::Closed,
        "R2 closes at the timer"
    );
}

#[test]
fn syn_ack_at_the_syn_timeout_is_answered_at_snd_max() {
    let mut a = made(65536, 45);
    let mut b = made(65536, 46);
    b.listen(0, 80, Bound::Any).unwrap();
    a.connect(0, A_ENDS, 1).unwrap();
    let syn_a = drain(&mut a, 1);
    let iss = seq_of(&syn_a[0]);
    let _ = b.take(&A_TO_B, &syn_a[0], Syns::Taken, 0, 1, 0);
    let synack = drain(&mut b, 1);
    assert_eq!(synack.len(), 1);
    let rto_at = a.rows[0].incarnation.timers.retransmit;
    let _ = a.take(&B_TO_A, &synack[0], Syns::Taken, 0, rto_at, 0);
    let r = a.rows[0].incarnation;
    println!(
        "state={:?} next={} max={} una={} iss={} ack_owed={}",
        r.state, r.send.next, r.send.max, r.send.una, r.send.iss, r.ack_owed
    );
    let out = drain(&mut a, rto_at);
    dump("answer", &out);
    assert_eq!(out.len(), 1);
    assert_eq!(flags_of(&out[0]) & (F_SYN | F_ACK | F_RST), F_ACK);
    assert_eq!(seq_of(&out[0]), iss.wrapping_add(1));
}
