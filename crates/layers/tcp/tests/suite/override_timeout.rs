//! The sender's override timeout (RFC 9293 section 3.8.6.2.1): text that the
//! silly window rules hold back goes when the timeout runs out. "The
//! override timeout should be in the range 0.1 - 1.0 seconds." Linux sends at
//! its probe timer, whose floor is 0.2 s, and so does this end: a peer that
//! keeps a small window open then takes five segments a second, not one.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;

use common::*;
use fictionet_layer_tcp::Syns;

/// Buffers small enough for a window without a scale.
const SMALL: Opts = Opts {
    bytes: 32_768,
    ..Opts::PLAIN
};

/// A peer whose largest window was 1,152 octets answers every segment with a
/// window of 463: less than a segment, less than half the largest window, less
/// than the text that waits.
#[test]
fn a_small_window_is_used_every_fifth_of_a_second() {
    let (mut a, b) = pair(SMALL, 571);
    let mut una = a.rows[0].incarnation.send.una;
    a.rows[0].incarnation.send.max_window = 1152;
    let seg = pure_ack(&B_TO_A, &b, una, 463, F_ACK);
    let _ = a.take(&B_TO_A, &seg, Syns::Taken, 0, 10, 0);
    assert_eq!(row_send(&mut a, 0, &[7; 4000]).unwrap(), 4000);
    let mut now = 10;
    for _ in 0..5 {
        assert_eq!(drain(&mut a, now).len(), 0, "held back at {now}");
        let due = a.rows[0].incarnation.timers.wake;
        assert_eq!(due - now, 200, "the override timeout");
        assert_eq!(drain(&mut a, due - 1).len(), 0);
        let out = drain(&mut a, due);
        assert_eq!(out.len(), 1);
        assert_eq!(text_len(&out[0]), 463);
        una += 463;
        now = due + 6;
        let seg = pure_ack(&B_TO_A, &b, una, 463, F_ACK);
        let _ = a.take(&B_TO_A, &seg, Syns::Taken, 0, now, 0);
    }
}

/// A window of zero is not a small window: its probe waits for the
/// retransmission timeout (section 3.8.6.1).
#[test]
fn a_zero_window_probe_keeps_the_retransmission_timeout() {
    let (mut a, b) = pair(SMALL, 572);
    let una = a.rows[0].incarnation.send.una;
    let seg = pure_ack(&B_TO_A, &b, una, 0, F_ACK);
    let _ = a.take(&B_TO_A, &seg, Syns::Taken, 0, 10, 0);
    assert_eq!(row_send(&mut a, 0, &[7; 4000]).unwrap(), 4000);
    assert_eq!(drain(&mut a, 10).len(), 0);
    assert_eq!(
        a.rows[0].incarnation.timers.wake,
        10 + a.rows[0].rto_ms(),
        "the first probe"
    );
}
