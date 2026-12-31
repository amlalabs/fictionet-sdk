//! A RECEIVE that frees room owes a window update (RFC 9293 3.8.6.2.2) only
//! when the window actually offered grows. Near the lifted sequence ceiling
//! (`seq::LIMIT`) `window_offered` offers `LIMIT - 2 - RCV.NXT`
//! (`window_offered_near_limit`), which is larger than the old window here,
//! so the read owes an ACK and it goes out as a window update whose right
//! edge stays below `LIMIT - 1`: no bare ACK without a window update.
//!
//! The near-limit row is constructed (RCV.NXT and the right edge moved up by
//! the same amount, the offered window kept); a real run reaches it only
//! after about 2^62 octets received. The control run without the move sends
//! the larger window.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;
use crate::common::SendData;

/// `seq::LIMIT` (crates/layers/tcp/src/seq.rs), the lifted sequence ceiling.
const LIMIT: u64 = 4_611_686_018_427_387_904;

use common::*;

fn window_of(seg: &[u8]) -> u16 {
    u16::from_be_bytes([seg[14], seg[15]])
}

/// Returns (window B offered before the read, whether the read owes an ACK,
/// segments B sends after the read).
fn run(near_limit: bool) -> (u16, bool, Vec<Vec<u8>>) {
    let (mut a, mut b) = pair(Opts::PLAIN, 21);
    let text = vec![7u8; 40000];
    a.rows[0].send_data(&text, false).unwrap();
    settle(&mut a, &mut b, 2);
    // Let B's delayed ACK go: every arrival is acknowledged before the read.
    let acks = drain(&mut b, 2000);
    for s in &acks {
        let _ = a.take(&B_TO_A, s, fictionet_layer_tcp::Syns::Taken, 0, 2000, 0);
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
    row_receive(&mut b, 0, 40000).unwrap();
    let owed = b.rows[0].incarnation.ack_owed;
    (before, owed, drain(&mut b, 2000))
}

#[test]
fn control_read_sends_a_larger_window() {
    let (before, owed, segs) = run(false);
    assert!(owed, "the read owes a window update");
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
fn near_limit_read_sends_a_window_update_below_limit() {
    let (before, owed, segs) = run(true);
    assert!(owed, "the read owes a window update");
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
