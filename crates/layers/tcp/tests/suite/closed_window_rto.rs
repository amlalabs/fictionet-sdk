//! A retransmission timeout with ordinary text outstanding while the
//! peer's window is closed is a loss timeout (RFC 5681 section 3.1): cwnd
//! falls to one SMSS, and with ECN agreed the first new data after the
//! reduction carries CWR (RFC 3168 section 6.1.2). Only the single octet
//! first sent as a persist probe is exempt (RFC 9293 section 3.8.6.1).
//!
//! The first two tests failed before the fix: cwnd stayed above one SMSS,
//! and no CWR was owed.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;

use common::*;
use fictionet_layer_tcp::{FAR, State, Syns, lift_seq, wire};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

/// B's ACK to A acknowledging `ack` with `window`, at B's SND.NXT `seq`.
fn b_ack(a: &mut Host, seq: u64, ack: u64, window: u16, now: u64) {
    b_ack_on(&B_TO_A, a, seq, ack, window, now);
}

/// `b_ack` on `net`.
fn b_ack_on(net: &Network, a: &mut Host, seq: u64, ack: u64, window: u16, now: u64) {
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
    let n = segment::header_len(net, &out, 0, 0).expect("header");
    let mut buf = vec![0u8; n];
    assert!(segment::write(net, &out, &[], n, &mut buf));
    let _ = a.take(net, &buf, Syns::Taken, now);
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
    assert_eq!(row_send(&mut a, 0, &[1; 300]).unwrap(), 300);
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
    assert_eq!(row_send(&mut a, 0, &[1; 300]).unwrap(), 300);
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
    assert_eq!(row_send(&mut a, 0, &[2; 100]).unwrap(), 100);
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
    assert_eq!(row_send(&mut a, 0, &[1; 100]).unwrap(), 100);
    assert_eq!(drain(&mut a, 10).len(), 1);
    let end = a.rows[0].incarnation.send.max;
    b_ack(&mut a, bseq, end, 0, 20);
    assert_eq!(a.rows[0].incarnation.send.window, 0);
    assert_eq!(row_send(&mut a, 0, &[2; 100]).unwrap(), 100);
    assert!(drain(&mut a, 20).is_empty(), "the window is closed");
    let (_, _, r2) = until_expiry(&mut a);
    assert_eq!(r2.send.max - r2.send.una, 1, "only the probe octet");
    assert!(r2.congestion.cwnd > r2.congestion.mss, "no cut for a probe");
    assert!(!r2.ecn.cwr_owed, "no CWR owed for a probe");
}

/// Once every octet sent is acknowledged, nothing is outstanding and the
/// retransmit timer is off (RFC 6298 section 5.2), so no resend is due. A
/// sends one octet and its FIN, B closes its window without acknowledging
/// them, and B's ACK of the FIN arrives when A's retransmit timer expires:
/// the timer selects a resend, the ACK leaves nothing outstanding, and A
/// rests in FIN-WAIT-2 with no resend pending.
#[test]
fn an_ack_of_everything_sent_leaves_no_resend() {
    const A6: u128 = 0x2001_0db8 << 96 | 1;
    const B6: u128 = 0x2001_0db8 << 96 | 2;
    let families = [
        (A_TO_B, B_TO_A),
        (
            Network::V6 {
                source: A6,
                destination: B6,
            },
            Network::V6 {
                source: B6,
                destination: A6,
            },
        ),
    ];
    for ((a_to_b, b_to_a), reopen) in families.into_iter().flat_map(|f| [(f, false), (f, true)]) {
        let (mut a, b) = pair_on(Opts::PLAIN, 617, a_to_b, b_to_a);
        let bseq = b.rows[0].incarnation.send.next;
        drop(b);
        let una = a.rows[0].incarnation.send.una;
        assert_eq!(row_send(&mut a, 0, &[7]).unwrap(), 1);
        a.rows[0].close().unwrap();
        let sent = drain(&mut a, 10);
        assert!(
            sent.iter().any(|s| flags_of(s) & F_FIN != 0),
            "the FIN is sent"
        );
        b_ack_on(&b_to_a, &mut a, bseq, una, 0, 20);
        assert_eq!(a.rows[0].incarnation.send.window, 0, "the window is closed");
        let due = a.rows[0].incarnation.timers.retransmit;
        assert_ne!(due, FAR);
        // The ACK arrives at the expiry: taking it runs the due timer first,
        // which selects a resend, and nothing is pulled before the ACK.
        let max = a.rows[0].incarnation.send.max;
        b_ack_on(
            &b_to_a,
            &mut a,
            bseq,
            max,
            if reopen { 8192 } else { 0 },
            due,
        );
        let r = a.rows[0].incarnation;
        assert_eq!(r.state, State::FinWait2);
        assert_eq!((r.send.una, r.send.next), (r.send.max, r.send.max));
        assert!(
            matches!(r.resend, fictionet_layer_tcp::conn::Resend::No),
            "{a_to_b:?}, window reopened {reopen}: resend {:?}",
            r.resend
        );
        assert!(drain(&mut a, due).is_empty());
    }
}

/// DST seed 1416000039394 (stream lab): a probe expiry makes no
/// reduction, so the next window of data is not one reduced for. ECN
/// agreed; A's probe expires with only the probe octet outstanding; B
/// opens its window without taking the octet, A sends new data, and B's
/// ACK at SND.UNA carries ECN-Echo. That ECN-Echo is the first since the
/// last reduction: cwnd is cut and CWR is owed (RFC 3168 6.1.2; Linux's
/// probe timer, tcp_probe_timer, enters no CA state, so the ECN-Echo
/// enters CWR).
#[test]
fn an_ecn_echo_after_a_probe_expiry_is_answered() {
    let mut o = Opts::PLAIN;
    o.ecn = true;
    let (mut a, b) = pair(o, 717);
    let bseq = b.rows[0].incarnation.send.next;
    drop(b);
    assert_eq!(row_send(&mut a, 0, &[1; 100]).unwrap(), 100);
    assert_eq!(drain(&mut a, 10).len(), 1);
    let end = a.rows[0].incarnation.send.max;
    b_ack(&mut a, bseq, end, 0, 20);
    assert_eq!(row_send(&mut a, 0, &[2; 3000]).unwrap(), 3000);
    assert!(drain(&mut a, 20).is_empty(), "the window is closed");
    let (due, _, r2) = until_expiry(&mut a);
    assert_eq!(r2.send.max - r2.send.una, 1, "only the probe octet");
    assert!(!r2.ecn.cwr_owed, "no CWR owed for a probe");
    let una = r2.send.una;
    b_ack(&mut a, bseq, una, u16::MAX, due + 5);
    let out = drain(&mut a, due + 5);
    assert!(
        out.iter().any(|s| text_len(s) > 1),
        "new data once the window opens"
    );
    let before = a.rows[0].incarnation.congestion.cwnd;
    let r = a.rows[0].incarnation;
    let mut options = Summary::absent();
    options.sack_len = 0;
    let echo = Outgoing {
        source_port: r.ends.remote_port,
        destination_port: r.ends.local_port,
        sequence: wire(bseq),
        acknowledgment: wire(una),
        flags: F_ACK | F_ECE,
        window: u16::MAX,
        urgent: 0,
        options,
    };
    let n = segment::header_len(&B_TO_A, &echo, 0, 0).expect("header");
    let mut buf = vec![0u8; n];
    assert!(segment::write(&B_TO_A, &echo, &[], n, &mut buf));
    let _ = a.take(&B_TO_A, &buf, Syns::Taken, due + 10);
    let r3 = a.rows[0].incarnation;
    assert!(
        r3.ecn.cwr_owed,
        "CWR owed for the first ECN-Echo since a reduction"
    );
    assert!(
        r3.congestion.cwnd < before,
        "cwnd cut: {} -> {}",
        before,
        r3.congestion.cwnd
    );
}
