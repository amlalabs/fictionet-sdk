//! Native checks for the Limited Transmit credit row invariant of
//! `cwndBnd_new`: `limited_credit != 0 -> limitedTransmitAllowed` (RFC 3042
//! section 2, RFC 5681 section 3.2 step 1, RFC 6675 section 2).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

mod witness_common;

use fictionet_layer_tcp::{Recovery, Sack, wire};
use fictionet_proto_tcp::segment::{self, Outgoing, SackBlock, Summary};
use witness_common::{B_TO_A, F_ACK, Host, Opts, drain, pair};

fn b_ack(a: &mut Host, seq: u64, ack: u64, sack: &[(u64, u64)], now: u64) {
    let r = a.rows[0].incarnation;
    let mut options = Summary::absent();
    for (i, &(l, rr)) in sack.iter().enumerate() {
        options.sack[i] = SackBlock {
            left: wire(l),
            right: wire(rr),
        };
    }
    options.sack_len = sack.len() as u8;
    let out = Outgoing {
        source_port: r.ends.remote_port,
        destination_port: r.ends.local_port,
        sequence: wire(seq),
        acknowledgment: wire(ack),
        flags: F_ACK,
        window: u16::MAX,
        urgent: 0,
        options,
    };
    let n = segment::header_len(&B_TO_A, &out, 0, 0).expect("header");
    let mut buf = vec![0u8; n];
    assert!(segment::write(&B_TO_A, &out, &[], n, &mut buf));
    let _ = a.take(&B_TO_A, &buf, fictionet_layer_tcp::Syns::Taken, now);
}

fn show(at: &str, a: &Host) {
    let r = a.rows[0].incarnation;
    eprintln!(
        "{at}: una {} nxt {} max {} cwnd {} dup {} credit {} rec {:?} rto {}",
        r.send.una,
        r.send.next,
        r.send.max,
        r.congestion.cwnd,
        r.congestion.duplicate_acks,
        r.send_cold.limited_credit,
        r.congestion.recovery,
        r.timers.retransmit
    );
}

/// With SACK agreed, a duplicate ACK reports a block; the retransmission
/// timer then fires, which clears the native scoreboard (RFC 2018 section
/// 5.1). A duplicate ACK after it that reports the same block again counts
/// natively as new SACK information and gives a Limited Transmit credit,
/// while the spec's `newSackInfo` compares it with every block received
/// before and finds nothing new, so `limitedTransmitAllowed` is false.
#[test]
fn limited_transmit_credit_from_a_block_reported_before_the_timeout() {
    let (mut a, b) = pair(Opts::PLAIN, 5151);
    assert!(matches!(a.rows[0].incarnation.agreed.sack, Sack::On));
    let bseq = b.rows[0].incarnation.send.next;
    let mss = a.rows[0].incarnation.congestion.mss;
    let now = 10;
    a.rows[0].send(&vec![7u8; 20 * mss as usize]).unwrap();
    let _ = drain(&mut a, now);
    show("sent", &a);
    let u = a.rows[0].incarnation.send.una;
    let block = (u + mss, u + 2 * mss);
    b_ack(&mut a, bseq, u, &[block], now + 1);
    show("dup 1", &a);
    assert_eq!(a.rows[0].incarnation.send_cold.limited_credit, 1);
    let _ = drain(&mut a, now + 1);
    show("pulled", &a);
    let t = a.rows[0].incarnation.timers.retransmit;
    a.tick(t);
    let _ = drain(&mut a, t);
    show("timeout", &a);
    assert_eq!(a.rows[0].incarnation.congestion.duplicate_acks, 0);
    assert_eq!(a.rows[0].incarnation.send.una, u, "nothing acknowledged");
    // The same block again: the spec's newSackInfo finds it within the
    // block of duplicate ACK 1.
    b_ack(&mut a, bseq, u, &[block], t + 1);
    show("dup after timeout", &a);
    let r = a.rows[0].incarnation;
    assert_eq!(r.congestion.duplicate_acks, 1);
    assert_ne!(r.congestion.recovery, Recovery::Fast);
    assert_eq!(r.send_cold.limited_credit, 1, "credit from an old block");
}

/// The same with one segment outstanding: after the timeout's
/// retransmission SND.NXT = SND.MAX and the flight is one SMSS = cwnd, so
/// the credit from the re-reported block is used: new data at SND.MAX, one
/// SMSS past SND.UNA, at cwnd. `cwndBnd_new` needs `limitedTransmitAllowed`
/// there (no other disjunct holds), and the spec's `newSackInfo` is false.
#[test]
fn limited_transmit_send_from_a_block_reported_before_the_timeout() {
    let (mut a, b) = pair(Opts::PLAIN, 5252);
    assert!(matches!(a.rows[0].incarnation.agreed.sack, Sack::On));
    let bseq = b.rows[0].incarnation.send.next;
    let mss = a.rows[0].incarnation.congestion.mss;
    let now = 10;
    a.rows[0].send(&vec![7u8; mss as usize]).unwrap();
    let _ = drain(&mut a, now);
    show("sent one", &a);
    let u = a.rows[0].incarnation.send.una;
    assert_eq!(a.rows[0].incarnation.send.max, u + mss);
    // Duplicate ACK 1 reports part of the segment; nothing is unsent, so no
    // credit.
    let block = (u + 100, u + mss);
    b_ack(&mut a, bseq, u, &[block], now + 1);
    show("dup 1", &a);
    assert_eq!(a.rows[0].incarnation.congestion.duplicate_acks, 1);
    assert_eq!(a.rows[0].incarnation.send_cold.limited_credit, 0);
    let t = a.rows[0].incarnation.timers.retransmit;
    a.tick(t);
    let _ = drain(&mut a, t);
    show("timeout", &a);
    let r = a.rows[0].incarnation;
    assert_eq!(r.send.next, r.send.max);
    assert_eq!(r.congestion.cwnd, mss);
    a.rows[0].send(&vec![8u8; 4 * mss as usize]).unwrap();
    let held = drain(&mut a, t);
    show("queued", &a);
    assert_eq!(a.rows[0].incarnation.send.max, u + mss, "cwnd holds new data");
    assert!(held.iter().all(|s| witness_common::text_len(s) == 0));
    // The same block again.
    b_ack(&mut a, bseq, u, &[block], t + 1);
    show("dup after timeout", &a);
    let r = a.rows[0].incarnation;
    assert_eq!(r.congestion.duplicate_acks, 1);
    assert_eq!(r.send_cold.limited_credit, 1, "credit from an old block");
    let out = drain(&mut a, t + 1);
    show("pulled", &a);
    let r2 = a.rows[0].incarnation;
    assert_eq!(r2.send.una, u);
    assert_eq!(r2.send.max, u + 2 * mss, "a Limited Transmit segment");
    assert!(out.iter().any(|s| witness_common::text_len(s) == mss as usize));
    assert_eq!(r.congestion.cwnd, mss, "its octets reach cwnd past SND.UNA");
}
