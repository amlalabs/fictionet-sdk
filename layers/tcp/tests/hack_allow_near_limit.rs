//! A bare ACK owed by a RECEIVE that frees room (RFC 9293 3.8.6.2.2) goes
//! out with the window unchanged when RCV.NXT is near the lifted sequence
//! ceiling (`seq::LIMIT`): `consume` owes the ACK from the free room, but
//! `window_offered` keeps the old window there (`window_offered_near_limit`).
//!
//! The near-limit row is constructed (RCV.NXT and the right edge moved up by
//! the same amount, the offered window kept); a real run reaches it only
//! after about 2^62 octets received. The control run without the move sends
//! the larger window.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

mod witness_common;

/// `seq::LIMIT` (layers/tcp/src/seq.rs), the lifted sequence ceiling.
const LIMIT: u64 = 4_611_686_018_427_387_904;

use witness_common::*;

fn window_of(seg: &[u8]) -> u16 {
    u16::from_be_bytes([seg[14], seg[15]])
}

/// Returns (window B offered before the read, segments B sends after the read).
fn run(near_limit: bool) -> (u16, Vec<Vec<u8>>) {
    let (mut a, mut b) = pair(Opts::PLAIN, 21);
    let text = vec![7u8; 40000];
    a.rows[0].send_data(&text, false).unwrap();
    settle(&mut a, &mut b, 2);
    // Let B's delayed ACK go: every arrival is acknowledged before the read.
    let acks = drain(&mut b, 2000);
    for s in &acks {
        let _ = a.take(&B_TO_A, s, fictionet_layer_tcp::Syns::Taken, 2000);
    }
    settle(&mut a, &mut b, 2000);
    assert_eq!(b.rows[0].incarnation.recv.unacknowledged, 0);
    assert!(!b.rows[0].incarnation.ack_owed);
    assert_eq!(b.rows[0].recv_buffer.len, 40000);
    // The window B's last ACK offered: the right edge less RCV.NXT, scaled down.
    let inc = &b.rows[0].incarnation;
    let before = ((inc.recv.edge - inc.recv.next) >> inc.agreed.receive_shift) as u16;
    if near_limit {
        let r = &mut b.rows[0].incarnation.recv;
        let offered = r.edge - r.next;
        let next = LIMIT - 1 - 60000;
        r.next = next;
        r.edge = next + offered;
    }
    b.rows[0].receive_read(40000).unwrap();
    assert!(
        b.rows[0].incarnation.ack_owed,
        "the read owes a window update"
    );
    (before, drain(&mut b, 2000))
}

#[test]
fn control_read_sends_a_larger_window() {
    let (before, segs) = run(false);
    assert_eq!(segs.len(), 1);
    assert_eq!(text_len(&segs[0]), 0);
    assert!(flags_of(&segs[0]) & F_ACK != 0);
    assert!(
        window_of(&segs[0]) > before,
        "{} > {}",
        window_of(&segs[0]),
        before
    );
}

#[test]
fn near_limit_read_sends_the_same_window() {
    let (before, segs) = run(true);
    assert_eq!(segs.len(), 1);
    assert_eq!(text_len(&segs[0]), 0);
    assert!(flags_of(&segs[0]) & F_ACK != 0);
    assert_eq!(
        window_of(&segs[0]),
        before,
        "a bare ACK with no window update"
    );
}
