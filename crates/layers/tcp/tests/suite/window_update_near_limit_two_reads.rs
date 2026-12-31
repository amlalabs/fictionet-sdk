//! Two RECEIVE calls near the lifted sequence ceiling (`seq::LIMIT`). The first
//! frees room and owes a window update: `consume` finds the offered window
//! grows (`window_offered` is the room). The second frees more room, so
//! RCV.NXT plus the room would cross `LIMIT - 1`; `window_offered_near_limit`
//! then offers `LIMIT - 2 - RCV.NXT`, at least the first read's window. The
//! ACK the first read owed goes out as a window update, offering more than
//! the last ACK did (RFC 5681 section 4.2; `AckCountOk`,
//! `RowEmitMinimalStep.hack_allow`), and the right edge stays below
//! `LIMIT - 1`.
//!
//! The near-limit row is constructed (RCV.NXT and the right edge moved up by
//! the same amount, the offered window kept), as in `window_update_near_limit`;
//! a real run reaches it only after about 2^62 octets received.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;
use crate::common::SendData;

/// `seq::LIMIT` (crates/layers/tcp/src/seq.rs), the lifted sequence ceiling.
const LIMIT: u64 = 4_611_686_018_427_387_904;

use common::*;

fn window_of(seg: &[u8]) -> u16 {
    u16::from_be_bytes([seg[14], seg[15]])
}

#[test]
fn second_read_near_limit_still_sends_a_window_update() {
    let (mut a, mut b) = pair(Opts::PLAIN, 21);
    let text = vec![7u8; 40000];
    a.rows[0].send_data(&text, false).unwrap();
    settle(&mut a, &mut b, 2);
    let acks = drain(&mut b, 2000);
    for s in &acks {
        let _ = a.take(&B_TO_A, s, fictionet_layer_tcp::Syns::Taken, 0, 2000, 0);
    }
    settle(&mut a, &mut b, 2000);
    assert_eq!(b.rows[0].incarnation.recv.unacknowledged, 0);
    assert!(!b.rows[0].incarnation.ack_owed);
    let held = b.rows[0].recv_buffer.len as u64;
    assert_eq!(held, 40000);
    let cap = b.rows[0].recv_buffer.capacity() as u64;
    let shift = b.rows[0].incarnation.agreed.receive_shift;
    let inc = &b.rows[0].incarnation;
    let offered = inc.recv.edge - inc.recv.next;
    let before = (offered >> shift) as u16;
    // The first read leaves this much room; the second empties the buffer.
    let first = 20000u64;
    let room1 = cap - (held - first);
    let ceiling = 65535u64 << shift;
    assert!(room1 < ceiling && room1 < cap, "room {room1} cap {cap}");
    // RCV.NXT so that RCV.NXT + room1 stays below LIMIT - 1 but RCV.NXT +
    // min(cap, 65535 << shift) does not.
    let next = LIMIT - 1 - (room1 + 1);
    {
        let r = &mut b.rows[0].incarnation.recv;
        r.next = next;
        r.edge = next + offered;
    }
    row_receive(&mut b, 0, first as usize).unwrap();
    assert!(
        b.rows[0].incarnation.ack_owed,
        "the first read owes a window update"
    );
    row_receive(&mut b, 0, (held - first) as usize).unwrap();
    assert_eq!(
        b.rows[0].window_offered(),
        LIMIT - 2 - next,
        "after the second read the window offered stops just below LIMIT - 1"
    );
    assert!(LIMIT - 2 - next >= room1);
    let segs = drain(&mut b, 2000);
    assert_eq!(segs.len(), 1);
    assert_eq!(text_len(&segs[0]), 0);
    assert!(flags_of(&segs[0]) & F_ACK != 0);
    assert!(
        window_of(&segs[0]) > before,
        "the ACK is a window update: {} > {}",
        window_of(&segs[0]),
        before
    );
    let inc = &b.rows[0].incarnation;
    assert!(inc.recv.edge < LIMIT - 1);
}
