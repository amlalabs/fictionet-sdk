//! A RECEIVE that returns no octets owes no window update.
//!
//! An ICMP Packet Too Big lowers the send MSS (icmp.rs), so the update step
//! min(RCV.BUFF / 2, Eff.snd.MSS) falls and `window_offered` moves from the
//! kept window to the free room with no read (`hwu_icmp_mss_drop`). A RECEIVE
//! with an empty buffer to read into (host_receive: n = min(out.len(), avail)
//! = 0) calls `consume(0)` (user.rs). It freed no octets, so it owes no ACK:
//! no bare ACK goes, and the ACK allowance stays spent
//! (`RowEmitMinimalStep.hwu`: a window update goes only after a RECEIVE that
//! returned octets since the last ACK-bearing segment sent).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

mod witness_common;

use fictionet_interface_datagrams::IcmpMessage;
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall, TcpName};
use fictionet_layer_tcp::Effect;
use witness_common::*;

fn too_big_v4(mtu: u16) -> IcmpMessage {
    let m = mtu.to_be_bytes();
    IcmpMessage {
        kind: 3,
        code: 4,
        rest: [0, 0, m[0], m[1]],
    }
}

fn is_bare_ack(s: &[u8]) -> bool {
    text_len(s) == 0 && flags_of(s) & F_ACK != 0 && flags_of(s) & (F_SYN | F_FIN | F_RST) == 0
}

fn window_field(s: &[u8]) -> u64 {
    u64::from(u16::from_be_bytes([s[14], s[15]]))
}

#[test]
fn zero_octet_receive_owes_no_window_update() {
    let (mut a, mut b) = pair(Opts::PLAIN, 29);
    let cap = b.rows[0].recv_buffer.capacity() as u64;
    // A fills more than half of B's buffer; B acknowledges every arrival.
    let fill = (cap as usize) * 5 / 8;
    let mut sent_total = 0;
    while sent_total < fill {
        let n = (fill - sent_total).min(8000);
        a.rows[0].send_data(&vec![7u8; n], false).unwrap();
        sent_total += n;
        settle(&mut a, &mut b, 2);
        for s in &drain(&mut b, 2000) {
            let _ = a.take(&B_TO_A, s, fictionet_layer_tcp::Syns::Taken, 2000);
        }
        settle(&mut a, &mut b, 2000);
    }
    assert_eq!(b.rows[0].recv_buffer.len, fill);
    assert!(!b.rows[0].incarnation.ack_owed);
    let step0 = b.rows[0].update_step();
    // B reads 1000 octets: fewer than the update step, so no window moves
    // and no ACK is owed.
    let name = TcpName {
        row: 0,
        generation: b.rows[0].generation,
    };
    let mut out = vec![0u8; 1000];
    assert_eq!(
        b.host_call(2001, TcpHostCall::Receive { name }, &[], &mut out),
        TcpHostAnswer::Received(1000)
    );
    assert!(1000 < step0);
    assert!(!b.rows[0].incarnation.ack_owed);
    let kept = b.rows[0].receive_window();
    assert!(2 * kept <= cap, "kept window at most half the buffer");
    assert_eq!(b.rows[0].window_offered(), kept);
    // B's last ACK-bearing send: 100 octets of data, which announces the
    // kept window and spends the ACK allowance (ackAllowance: (0, true)).
    b.rows[0].send_data(&[9u8; 100], false).unwrap();
    let sent = drain(&mut b, 2002);
    assert_eq!(sent.len(), 1);
    assert_eq!(text_len(&sent[0]), 100);
    assert!(flags_of(&sent[0]) & F_ACK != 0);
    let shift = b.rows[0].incarnation.agreed.receive_shift;
    assert!(window_field(&sent[0]) << shift <= kept);
    // The ICMP Packet Too Big quoting it lowers the send MSS to 536; the
    // offer grows with no read.
    assert_eq!(
        b.rows[0].icmp_error(too_big_v4(576), false, seq_of(&sent[0])),
        Effect::Kept
    );
    assert_eq!(b.rows[0].incarnation.agreed.send_mss, 536);
    assert!(b.rows[0].window_offered() > kept);
    assert!(!b.rows[0].incarnation.ack_owed);
    // A RECEIVE into an empty buffer returns no octets ...
    let mut empty: [u8; 0] = [];
    assert_eq!(
        b.host_call(2003, TcpHostCall::Receive { name }, &[], &mut empty),
        TcpHostAnswer::Received(0)
    );
    // ... and owes no ACK: it freed no octets.
    assert!(!b.rows[0].incarnation.ack_owed);
    let after = drain(&mut b, 2003);
    assert!(!after.iter().any(|s| is_bare_ack(s)), "no bare ACK goes");
}
