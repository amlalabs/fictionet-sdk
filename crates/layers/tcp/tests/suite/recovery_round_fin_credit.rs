//! RFC 5681 section 4.3 in NewReno fast recovery (no SACK): "the number of
//! segments transmitted in each RTT MUST be no more than half the number of
//! outstanding segments when the loss was detected."
//!
//! Three 500-octet segments are outstanding when three duplicate ACKs
//! arrive: the budget is `max(3 / 2, 1)` = 1 segment per RTT. A partial ACK
//! inside the fast retransmit ends its round and owes nothing (SND.UNA is
//! below the retransmission's end). The application closes: a FIN alone may
//! use the round's one segment only while no partial ACK is being repaired. A second partial ACK, below the FIN, owes the
//! first unacknowledged segment again (RFC 6582 section 3.2 step 3). No ACK
//! between them covers either send, so the FIN and that retransmission are in
//! one round: the FIN must not take the segment the repair needs.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;

use common::*;

#[test]
fn fin_credit_leaves_the_round_to_the_partial_ack_repair() {
    let mut o = Opts::PLAIN;
    o.sack = false;
    let (mut a, b) = pair(o, 4242);
    // RFC 6582 section 3.2 step 2: SND.UNA must pass `recover` (ISS at
    // first) before a fast retransmit: one segment acknowledged first.
    row_send(&mut a, 0, &[7u8; 500]).unwrap();
    assert_eq!(drain(&mut a, 5).len(), 1);
    let first = a.rows[0].incarnation.send.max;
    let window = a.rows[0].incarnation.last_rx_ack_window;
    let ack = pure_ack(&B_TO_A, &b, first, window, F_ACK);
    let _ = a.take(&B_TO_A, &ack, fictionet_layer_tcp::Syns::Taken, 0, 6, 0);
    let una0 = a.rows[0].incarnation.send.una;
    assert_eq!(una0, first);
    let mut t = 10;
    for _ in 0..3 {
        row_send(&mut a, 0, &[7u8; 500]).unwrap();
        let out = drain(&mut a, t);
        assert_eq!(out.len(), 1);
        assert_eq!(text_len(&out[0]), 500);
    }
    let window = a.rows[0].incarnation.last_rx_ack_window;
    t = 20;
    for _ in 0..3 {
        let d = pure_ack(&B_TO_A, &b, una0, window, F_ACK);
        let _ = a.take(&B_TO_A, &d, fictionet_layer_tcp::Syns::Taken, 0, t, 0);
    }
    let fr = drain(&mut a, t);
    assert_eq!(fr.len(), 1, "fast retransmit");
    assert_eq!(seq_of(&fr[0]) as u64, una0 & 0xffff_ffff);
    assert!(matches!(
        a.rows[0].incarnation.congestion.recovery,
        fictionet_layer_tcp::Recovery::Fast
    ));
    assert_eq!(a.rows[0].incarnation.send_cold.ep_seg_budget, 1);

    // Partial ACK inside the fast retransmit: nothing owed again.
    t = 30;
    let x1 = pure_ack(&B_TO_A, &b, una0 + 250, window, F_ACK);
    let _ = a.take(&B_TO_A, &x1, fictionet_layer_tcp::Syns::Taken, 0, t, 0);
    let after_x1 = drain(&mut a, t);
    assert!(
        after_x1.is_empty(),
        "nothing owed after x1: {}",
        after_x1.len()
    );

    // The application closes; every round from here on is watched.
    a.rows[0].close().unwrap();
    t = 31;
    let mut round: Vec<Vec<u8>> = drain(&mut a, t);
    // Second partial ACK, below the FIN: it covers no send of this round.
    t = 40;
    // The fast retransmit went as one SMSS from SND.UNA; this ACK reaches
    // its end, still below the FIN.
    let rxt = a.rows[0].incarnation.send_cold.rxt;
    assert!(rxt < a.rows[0].incarnation.send.max - 1);
    let x2 = pure_ack(&B_TO_A, &b, rxt, window, F_ACK);
    let _ = a.take(&B_TO_A, &x2, fictionet_layer_tcp::Syns::Taken, 0, t, 0);
    round.extend(drain(&mut a, t));
    let occupying: Vec<(u32, usize, bool)> = round
        .iter()
        .map(|s| (seq_of(s), text_len(s), flags_of(s) & F_FIN != 0))
        .filter(|&(_, n, fin)| n > 0 || fin)
        .collect();
    assert!(
        occupying.len() <= 1,
        "one round of budget 1 carried {occupying:?} (seq, octets, FIN)"
    );
}
