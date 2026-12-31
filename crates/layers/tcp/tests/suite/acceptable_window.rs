use crate::common::{
    A_TO_B, B_TO_A, Opts, drain, pair, pure_ack, received, row_send, settle, text_at,
};
use fictionet_layer_tcp::{ACK, PSH, Syns, acceptable, wire};

/// A segment that starts below RCV.NXT and ends past RCV.NXT + RCV.WND
/// overlaps the whole receive window and is acceptable, so its in-window
/// octets can be trimmed and kept.
#[test]
fn a_segment_spanning_the_whole_window_is_acceptable() {
    let next = 1_000_000;
    let window = 100;
    assert!(
        acceptable(next, window, (next - 10) as u32, window + 20),
        "a segment covering RCV.NXT .. RCV.NXT + RCV.WND is judged unacceptable"
    );
}

/// The window's worth of new text in a segment that spans the receive window
/// from below RCV.NXT past RCV.NXT + RCV.WND is kept and acknowledged at
/// once, rather than dropped.
#[test]
fn the_new_text_of_a_segment_spanning_the_window_is_kept() {
    let opts = Opts {
        bytes: 1024,
        ..Opts::PLAIN
    };
    let (mut a, mut b) = pair(opts, 1000);
    assert_eq!(row_send(&mut a, 0, &[1; 100]), Ok(100));
    settle(&mut a, &mut b, 10);
    assert_eq!(received(&b).len(), 100);
    let r = &b.rows[0];
    let next = r.incarnation.recv.next;
    let window = r.receive_window();
    assert!(window > 0, "b still has room");
    let mut text = vec![3; 100 + window as usize + 200];
    text[100..100 + window as usize].fill(2);
    let header = pure_ack(&A_TO_B, &a, r.incarnation.send.next, 65535, ACK | PSH);
    let bytes = text_at(&A_TO_B, &header, wire(next).wrapping_sub(100), &text);
    let _ = b.take(&A_TO_B, &bytes, Syns::Taken, 0, 20, 0);
    assert_eq!(
        b.rows[0].incarnation.recv.next,
        next + window,
        "the octets RCV.NXT .. RCV.NXT + RCV.WND of the segment were not taken"
    );
    let mut expected = vec![1; 100];
    expected.resize(100 + window as usize, 2);
    assert_eq!(received(&b), expected);
}

/// A zero-length segment at the right edge RCV.NXT + RCV.WND is acceptable
/// even when the receive window is open, so a pure ACK from a peer that has
/// filled our window is processed.
#[test]
fn an_ack_at_the_right_edge_of_the_window_is_acceptable() {
    let next = 1_000_000;
    let window = 100;
    assert!(
        acceptable(next, window, (next + window) as u32, 0),
        "a zero-length segment at RCV.NXT + RCV.WND is judged unacceptable"
    );
}

#[test]
fn a_segment_outside_the_receive_window_is_unacceptable() {
    let next = 1_000_000;
    let window = 100;
    let first = next - 10;
    assert!(!acceptable(next, window, wire(first), next - first));
    assert!(!acceptable(next, window, wire(next + window), 1));
    assert!(!acceptable(next, 0, wire(first), window + 20));
}

/// `b` sends 50 octets that `a` takes without its ACK reaching `b`, then `a`'s
/// pure ACK of them arrives at sequence number `at(RCV.NXT, RCV.WND)`;
/// returns whether `b`'s SND.UNA reached SND.NXT.
fn ack_at(at: fn(u64, u64) -> u64) -> bool {
    let opts = Opts {
        bytes: 1024,
        ..Opts::PLAIN
    };
    let (mut a, mut b) = pair(opts, 1000);
    assert_eq!(row_send(&mut b, 0, &[2; 50]), Ok(50));
    for segment in drain(&mut b, 10) {
        let _ = a.take(&B_TO_A, &segment, Syns::Taken, 0, 10, 0);
    }
    drain(&mut a, 10);
    let r = &b.rows[0];
    assert!(
        r.incarnation.send.una < r.incarnation.send.next,
        "in flight"
    );
    let seq = at(r.incarnation.recv.next, r.receive_window());
    let header = pure_ack(&A_TO_B, &a, r.incarnation.send.next, 65535, ACK);
    let bytes = text_at(&A_TO_B, &header, wire(seq), &[]);
    let _ = b.take(&A_TO_B, &bytes, Syns::Taken, 0, 20, 0);
    let r = &b.rows[0];
    r.incarnation.send.una == r.incarnation.send.next
}

/// End to end: a pure ACK at the right edge of our open receive window
/// acknowledges the data we sent.
#[test]
fn an_ack_at_the_right_edge_of_the_window_acknowledges_our_data() {
    assert!(
        ack_at(|next, window| next + window),
        "the ACK at RCV.NXT + RCV.WND was dropped"
    );
}

/// Control: the same ACK at RCV.NXT is taken.
#[test]
fn an_ack_at_rcv_nxt_acknowledges_our_data() {
    assert!(ack_at(|next, _| next));
}

/// A pure ACK after the open window does not acknowledge outstanding data.
#[test]
fn an_ack_beyond_the_right_edge_is_dropped() {
    assert!(!ack_at(|next, window| next + window + 1));
}
