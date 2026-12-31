//! PSH on the last buffered segment. RFC 9293 section 3.9.1.2 (MUST-61):
//! "The sender of data MUST set the PSH bit in the last buffered segment".
//! The segment that takes the last octet queued carries PSH; one with text
//! queued behind it does not. A receiver that acknowledges a pushed segment
//! at once then still acknowledges every second full segment of a bulk
//! transfer.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::Syns;
use crate::common::{A_TO_B, F_PSH, Host, Opts, drain, flags_of, pair, row_send, settle};

/// A pair, and A's SMSS.
fn hosts() -> (Host, Host, u64) {
    let (a, b) = pair(Opts::PLAIN, 6363);
    let mss = a.rows[0].incarnation.congestion.mss;
    (a, b, mss)
}

/// Which of the segments A sends now carry PSH.
fn pushed(segs: &[Vec<u8>]) -> Vec<bool> {
    segs.iter().map(|s| flags_of(s) & F_PSH != 0).collect()
}

/// One SEND of three full segments: only the third carries PSH.
#[test]
fn only_the_segment_with_the_last_octet_queued_carries_psh() {
    let (mut a, _, mss) = hosts();
    row_send(&mut a, 0, &vec![1u8; 3 * mss as usize]).unwrap();
    assert_eq!(pushed(&drain(&mut a, 10)), [false, false, true]);
}

/// A SEND of one and a half segments, sent and acknowledged; then another:
/// each time the second segment takes the last octet queued.
#[test]
fn each_emptying_of_the_queue_pushes_its_segment() {
    let (mut a, mut b, mss) = hosts();
    let half = (mss / 2) as usize;
    row_send(&mut a, 0, &vec![1u8; mss as usize + half]).unwrap();
    let first = drain(&mut a, 10);
    assert_eq!(pushed(&first), [false, true]);
    for seg in &first {
        let _ = b.take(&A_TO_B, seg, Syns::Taken, 0, 10, 0);
    }
    settle(&mut a, &mut b, 20);
    row_send(&mut a, 0, &vec![2u8; mss as usize + half]).unwrap();
    assert_eq!(pushed(&drain(&mut a, 20)), [false, true]);
}
