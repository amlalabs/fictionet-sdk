//! `RowEmitMinimalStep.win_le` on a SYN,ACK: the window it offers is at most
//! the post-emit right edge less the pre-emit RCV.NXT. Checked at every
//! segment pulled in a passive open closed in SYN-RECEIVED that gets a FIN
//! whose ACK does not cover our SYN, then retransmits its SYN,ACK. The FIN is
//! refused: taken, it would move RCV.NXT up one while the edge stays, and the
//! room offered by the SYN,ACK (min(room, 65535), RFC 7323 section 2.2) could
//! pass the edge by one.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;
use crate::common::Opens;

use common::*;
use fictionet_layer_tcp::{Bound, State, Syns};
use fictionet_proto_tcp::segment::{self, Outgoing, Summary};

const IRS: u32 = 7000;

fn from_a(seq: u32, ack: u32, flags: u8) -> Vec<u8> {
    let out = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window: 65535,
        urgent: 0,
        options: Summary::absent(),
    };
    let header = segment::encode(&A_TO_B, &out, &[]).expect("fits");
    header.bytes[..header.len as usize].to_vec()
}

/// Pulls every segment at `now`, checking `win_le` on each SYN,ACK; returns
/// the segments and the violations (window, edge' - next).
fn pull_checked(h: &mut Host, now: u64, bad: &mut Vec<(u16, u64)>) -> Vec<Vec<u8>> {
    let mut out = vec![0u8; 70000];
    let mut got = Vec::new();
    loop {
        let next = h.rows[0].incarnation.recv.next;
        let Some((n, _)) = pull(h, &mut out, now) else {
            break;
        };
        let s = out[..n].to_vec();
        let f = flags_of(&s);
        if f & F_SYN != 0 && f & F_ACK != 0 {
            let window = u16::from_be_bytes([s[14], s[15]]);
            let room = h.rows[0].incarnation.recv.edge - next;
            if u64::from(window) > room {
                bad.push((window, room));
            }
        }
        got.push(s);
    }
    got
}

#[test]
fn syn_ack_window_within_edge_after_a_refused_fin() {
    let mut b = made(2048, 9);
    b.listen(0, 80, Bound::Any).unwrap();
    let mut bad = Vec::new();
    let _ = b.take(&A_TO_B, &from_a(IRS, 0, F_SYN), Syns::Taken, 0, 0, 0);
    let got = pull_checked(&mut b, 0, &mut bad);
    let iss = seq_of(&got[0]);
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    b.rows[0].close().expect("CLOSE");
    let _ = pull_checked(&mut b, 10, &mut bad);
    assert_eq!(b.rows[0].incarnation.state, State::FinWait1);
    let next = b.rows[0].incarnation.recv.next;
    let _ = b.take(
        &A_TO_B,
        &from_a(IRS + 1, iss, F_FIN | F_ACK),
        Syns::Taken,
        0,
        20,
        0,
    );
    assert_eq!(b.rows[0].incarnation.state, State::FinWait1);
    assert_eq!(b.rows[0].incarnation.recv.next, next);
    let _ = pull_checked(&mut b, 20, &mut bad);
    let rto_at = b.rows[0].incarnation.timers.retransmit;
    let got = pull_checked(&mut b, rto_at, &mut bad);
    assert!(
        got.iter().any(|s| flags_of(s) & F_SYN != 0),
        "the SYN,ACK goes again"
    );
    assert!(bad.is_empty(), "win_le fails on a SYN,ACK: {bad:?}");
}
