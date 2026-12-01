//! A retransmission timeout with ordinary text outstanding while the
//! peer's window is closed is a loss timeout (RFC 5681 section 3.1): cwnd
//! falls to one SMSS, and with ECN agreed the first new data after the
//! reduction carries CWR (RFC 3168 section 6.1.2). Only the single octet
//! first sent as a persist probe is exempt (RFC 9293 section 3.8.6.1).
//!
//! The first two tests are the regressions of the witnesses
//! `closed_window_expiry_with_text_outstanding_keeps_cwnd_above_smss` and
//! `closed_window_expiry_with_text_outstanding_owes_no_cwr`
//! (rebuild/claude-falsify a06d395240, c5b331a3fb).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

mod witness_common;

use fictionet_layer_tcp::{FAR, State, Syns, lift_seq, wire};
use fictionet_proto_tcp::segment::{self, Outgoing, Summary};
use witness_common::*;

/// B's ACK to A acknowledging `ack` with `window`, at B's SND.NXT `seq`.
fn b_ack(a: &mut Host, seq: u64, ack: u64, window: u16, now: u64) {
    let r = a.rows[0].incarnation;
    let mut options = Summary::absent();
    options.sack_len = 0;
    let out = Outgoing {
        source_port: r.ends.remote_port,
        destination_port: r.ends.local_port,
        sequence: wire(seq),
        acknowledgment: wire(ack),
        flags: F_ACK,
        window,
        urgent: 0,
        options,
    };
    let n = segment::header_len(&B_TO_A, &out, 0, 0).expect("header");
    let mut buf = vec![0u8; n];
    assert!(segment::write(&B_TO_A, &out, &[], n, &mut buf));
    let _ = a.take(&B_TO_A, &buf, Syns::Taken, now);
}

/// Runs A's timers until its retransmission timer expires. Returns the
/// time, the segments sent at it and the row after it.
fn until_expiry(a: &mut Host) -> (u64, Vec<Vec<u8>>, fictionet_layer_tcp::Incarnation) {
    for _ in 0..20 {
        let r = a.rows[0].incarnation;
        let due = r.timers.retransmit.min(r.timers.persist);
        assert_ne!(due, FAR);
        let out = drain(a, due);
        let r2 = a.rows[0].incarnation;
        if r2.retrans.retransmissions > r.retrans.retransmissions {
            assert_eq!(r.send.window, 0, "the window is closed at the expiry");
            return (due, out, r2);
        }
    }
    panic!("no retransmission timer expiry");
}

/// A sends 300 octets; B acknowledges none of them and closes its window;
/// A's retransmission timer expires with the 300 octets outstanding: cwnd
/// falls to one SMSS.
#[test]
fn closed_window_expiry_with_text_outstanding_cuts_cwnd_to_smss() {
    let (mut a, b) = pair(Opts::PLAIN, 616);
    let bseq = b.rows[0].incarnation.send.next;
    drop(b);
    let mss = a.rows[0].incarnation.congestion.mss;
    let una = a.rows[0].incarnation.send.una;
    assert_eq!(a.rows[0].send(&[1; 300]).unwrap(), 300);
    assert_eq!(drain(&mut a, 10).len(), 1);
    b_ack(&mut a, bseq, una, 0, 20);
    let r = a.rows[0].incarnation;
    assert_eq!(r.send.window, 0, "the window is closed");
    assert_eq!(r.send.max - r.send.una, 300, "300 octets outstanding");
    assert!(r.congestion.cwnd > mss);
    let (_, _, r2) = until_expiry(&mut a);
    assert_eq!(r2.send.max - r2.send.una, 300);
    assert_eq!(r2.congestion.cwnd, r2.congestion.mss, "cwnd falls to SMSS");
}

/// ECN agreed: A's 300 octets go with ECT(0); B acknowledges none and
/// closes its window; the retransmission timer expires with the 300
/// octets outstanding. CWR is owed from the reduction until the first new
/// data: B acknowledges everything and opens its window, and A's next new
/// data carries CWR.
#[test]
fn closed_window_expiry_with_text_outstanding_owes_cwr() {
    let mut o = Opts::PLAIN;
    o.ecn = true;
    let (mut a, b) = pair(o, 727);
    let bseq = b.rows[0].incarnation.send.next;
    drop(b);
    let una = a.rows[0].incarnation.send.una;
    assert_eq!(a.rows[0].send(&[1; 300]).unwrap(), 300);
    assert_eq!(
        a.rows[0].tx_tos(una, 300, F_ACK | F_PSH) & 0x03,
        0x02,
        "ECT(0) on the first new data"
    );
    assert_eq!(drain(&mut a, 10).len(), 1);
    b_ack(&mut a, bseq, una, 0, 20);
    let r = a.rows[0].incarnation;
    assert_eq!(r.send.window, 0, "the window is closed");
    assert_eq!(r.send.max - r.send.una, 300, "300 octets outstanding");
    let (due, _, r2) = until_expiry(&mut a);
    assert_eq!(r2.state, State::Established);
    assert!(r2.ecn.cwr_owed, "CWR owed after the reduction");
    let end = r2.send.max;
    b_ack(&mut a, bseq, end, u16::MAX, due + 5);
    assert!(
        a.rows[0].incarnation.ecn.cwr_owed,
        "still owed: no new data yet"
    );
    assert_eq!(a.rows[0].send(&[2; 100]).unwrap(), 100);
    let out = drain(&mut a, due + 5);
    let new = out
        .iter()
        .find(|s| text_len(s) > 0 && lift_seq(end, seq_of(s)) >= end)
        .expect("new data once the window opens");
    assert_eq!(flags_of(new) & F_SYN, 0);
    assert_eq!(flags_of(new) & F_CWR, F_CWR, "CWR on the first new data");
    assert!(!a.rows[0].incarnation.ecn.cwr_owed);
}

/// The persist probe exemption stays: ECN agreed, A's first 100 octets are
/// acknowledged and B closes its window; A's one-octet probe goes on the
/// persist timer and the retransmission timer then expires with only the
/// probe outstanding: no cut, no CWR owed.
#[test]
fn probe_expiry_keeps_cwnd_and_owes_no_cwr() {
    let mut o = Opts::PLAIN;
    o.ecn = true;
    let (mut a, b) = pair(o, 717);
    let bseq = b.rows[0].incarnation.send.next;
    drop(b);
    assert_eq!(a.rows[0].send(&[1; 100]).unwrap(), 100);
    assert_eq!(drain(&mut a, 10).len(), 1);
    let end = a.rows[0].incarnation.send.max;
    b_ack(&mut a, bseq, end, 0, 20);
    assert_eq!(a.rows[0].incarnation.send.window, 0);
    assert_eq!(a.rows[0].send(&[2; 100]).unwrap(), 100);
    assert!(drain(&mut a, 20).is_empty(), "the window is closed");
    let (_, _, r2) = until_expiry(&mut a);
    assert_eq!(r2.send.max - r2.send.una, 1, "only the probe octet");
    assert!(r2.congestion.cwnd > r2.congestion.mss, "no cut for a probe");
    assert!(!r2.ecn.cwr_owed, "no CWR owed for a probe");
}
