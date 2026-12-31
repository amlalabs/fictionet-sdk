//! A partial acknowledgment that stops at our FIN, after the fast
//! retransmit already carried that FIN (RFC 6582 section 3.2 step 3:
//! "retransmit the first unacknowledged segment"). Without SACK the first
//! unacknowledged segment is then the FIN alone, at the position the fast
//! retransmit sent again in the same loss episode, and it goes at once:
//! every partial ACK asks for that retransmission.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;
use crate::common::row_send;

use common::{B_TO_A, F_ACK, F_FIN, Opts, drain, flags_of, pair, pure_ack, seq_of, text_len};
use fictionet_layer_tcp::{Recovery, State, Syns};

#[test]
fn partial_ack_at_a_resent_fin_sends_the_fin_again() {
    let (mut a, b) = pair(
        Opts {
            sack: false,
            ..Opts::PLAIN
        },
        5,
    );
    // Some data first, acknowledged, so SND.UNA is past `recover` (ISS).
    assert_eq!(row_send(&mut a, 0, &[0x5a; 10]).unwrap(), 10);
    drain(&mut a, 2);
    let una = a.rows[0].incarnation.send.una + 10;
    for now in 3..5 {
        let s = pure_ack(&B_TO_A, &b, una, 1000, F_ACK);
        let _ = a.take(&B_TO_A, &s, Syns::Taken, 0, now, 0);
    }
    assert_eq!(a.rows[0].incarnation.send.una, una);
    assert_eq!(row_send(&mut a, 0, &[0x5a; 100]).unwrap(), 100);
    a.rows[0].close().unwrap();
    // The data and the FIN go and are lost.
    let first = drain(&mut a, 10);
    assert!(!first.is_empty());
    assert_eq!(a.rows[0].incarnation.state, State::FinWait1);
    assert_eq!(a.rows[0].incarnation.send.max, una + 101);
    // Duplicate ACKs at SND.UNA: fast retransmit of the data with the FIN.
    for i in 0..4 {
        let s = pure_ack(&B_TO_A, &b, una, 1000, F_ACK);
        let _ = a.take(&B_TO_A, &s, Syns::Taken, 0, 11 + i, 0);
    }
    assert_eq!(
        a.rows[0].incarnation.congestion.recovery,
        Recovery::Fast,
        "three duplicate ACKs enter fast recovery"
    );
    let again = drain(&mut a, 15);
    let fast = again
        .iter()
        .find(|s| text_len(s) > 0)
        .expect("the fast retransmit");
    assert_eq!(seq_of(fast), fictionet_layer_tcp::wire(una));
    assert_eq!(text_len(fast), 100);
    assert_ne!(flags_of(fast) & F_FIN, 0, "the FIN goes with the data");
    // The peer acknowledges the data and not the FIN: a partial ACK
    // (recover is the FIN's position).
    let s = pure_ack(&B_TO_A, &b, una + 100, 1000, F_ACK);
    let _ = a.take(&B_TO_A, &s, Syns::Taken, 0, 16, 0);
    let row = a.rows[0].incarnation;
    assert_eq!(row.send.una, una + 100);
    assert_eq!(row.congestion.recovery, Recovery::Fast, "a partial ACK");
    // The first unacknowledged segment, the FIN alone, goes at once: one
    // millisecond later and long before the retransmission timer, though
    // its position already went again in this loss episode.
    assert!(row.timers.retransmit > 17);
    let third = drain(&mut a, 17);
    let fins: Vec<_> = third.iter().filter(|s| flags_of(s) & F_FIN != 0).collect();
    assert_eq!(fins.len(), 1, "the FIN goes again after the partial ACK");
    assert_eq!(seq_of(fins[0]), fictionet_layer_tcp::wire(una + 100));
    assert_eq!(text_len(fins[0]), 0);
}
