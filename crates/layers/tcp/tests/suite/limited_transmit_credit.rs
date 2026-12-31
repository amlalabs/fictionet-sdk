//! Native checks for the Limited Transmit credit row invariant of
//! `cwndBnd_new`: `limited_credit != 0 -> limitedTransmitAllowed` (RFC 3042
//! section 2, RFC 5681 section 3.2 step 1, RFC 6675 section 2).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;
use crate::common::FireTimers;
use crate::common::row_send;

use common::{B_TO_A, F_ACK, Host, Opts, drain, pair};
use fictionet_layer_tcp::{Recovery, Sack, wire};
use fictionet_proto_tcp::segment::{self, Outgoing, SackBlock, Summary};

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
    let _ = a.take(&B_TO_A, &buf, fictionet_layer_tcp::Syns::Taken, 0, now, 0);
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
    row_send(&mut a, 0, &vec![7u8; 20 * mss as usize]).unwrap();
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
    a.fire_timers(t);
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
/// retransmission SND.NXT = SND.MAX and the flight is one SMSS = cwnd. The
/// first 100 octets are still in the pipe, so cwnd - pipe is below one SMSS
/// and the credit from the re-reported block sends nothing (RFC 6675
/// section 5, step 3.3).
#[test]
fn a_credit_after_the_timeout_waits_for_room_in_the_pipe() {
    let (mut a, b) = pair(Opts::PLAIN, 5252);
    assert!(matches!(a.rows[0].incarnation.agreed.sack, Sack::On));
    let bseq = b.rows[0].incarnation.send.next;
    let mss = a.rows[0].incarnation.congestion.mss;
    let now = 10;
    row_send(&mut a, 0, &vec![7u8; mss as usize]).unwrap();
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
    a.fire_timers(t);
    let _ = drain(&mut a, t);
    show("timeout", &a);
    let r = a.rows[0].incarnation;
    assert_eq!(r.send.next, r.send.max);
    assert_eq!(r.congestion.cwnd, mss);
    row_send(&mut a, 0, &vec![8u8; 4 * mss as usize]).unwrap();
    let held = drain(&mut a, t);
    show("queued", &a);
    assert_eq!(
        a.rows[0].incarnation.send.max,
        u + mss,
        "cwnd holds new data"
    );
    assert!(held.iter().all(|s| common::text_len(s) == 0));
    // The same block again.
    b_ack(&mut a, bseq, u, &[block], t + 1);
    show("dup after timeout", &a);
    let r = a.rows[0].incarnation;
    assert_eq!(r.congestion.duplicate_acks, 1);
    assert_eq!(r.send_cold.limited_credit, 1, "credit from an old block");
    let out = drain(&mut a, t + 1);
    show("pulled", &a);
    assert_eq!(a.rows[0].incarnation.send.max, u + mss, "no new data");
    assert!(out.iter().all(|s| common::text_len(s) == 0));
}

/// The segments of the initial window are out, the last of them half an
/// SMSS. A first duplicate ACK takes 100 octets out of the pipe, which
/// leaves room for less than one SMSS, so no further segment goes, though
/// one of half an SMSS would fit under cwnd (RFC 5681 section 3.1, RFC 6675
/// section 5, step 3.3). A block that leaves a whole SMSS lets it go.
#[test]
fn a_segment_past_the_initial_window_waits_for_room_in_the_pipe() {
    let (mut a, b) = pair(Opts::PLAIN, 5454);
    a.rows[0].set_nagle(false);
    assert!(matches!(a.rows[0].incarnation.agreed.sack, Sack::On));
    let bseq = b.rows[0].incarnation.send.next;
    let r = a.rows[0].incarnation;
    let (mss, cwnd, u) = (r.congestion.mss, r.congestion.cwnd, r.send.una);
    let half = mss / 2;
    row_send(&mut a, 0, &vec![7u8; (cwnd - half) as usize]).unwrap();
    let _ = drain(&mut a, 10);
    let sent = u + cwnd - half;
    assert_eq!(a.rows[0].incarnation.send.max, sent, "the initial window");
    row_send(&mut a, 0, &vec![8u8; half as usize]).unwrap();
    let _ = drain(&mut a, 10);
    assert_eq!(a.rows[0].incarnation.send.max, sent, "one segment too many");
    b_ack(&mut a, bseq, u, &[(u + mss, u + mss + 100)], 11);
    show("100 octets", &a);
    let _ = drain(&mut a, 11);
    assert_eq!(a.rows[0].incarnation.send.max, sent, "no room in the pipe");
    b_ack(&mut a, bseq, u, &[(u + mss, u + 2 * mss)], 12);
    show("a segment", &a);
    let _ = drain(&mut a, 12);
    assert_eq!(a.rows[0].incarnation.send.max, sent + half);
}

fn b_ack_w(a: &mut Host, seq: u64, ack: u64, sack: &[(u64, u64)], window: u16, now: u64) {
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
        window,
        urgent: 0,
        options,
    };
    let n = segment::header_len(&B_TO_A, &out, 0, 0).expect("header");
    let mut buf = vec![0u8; n];
    assert!(segment::write(&B_TO_A, &out, &[], n, &mut buf));
    let _ = a.take(&B_TO_A, &buf, fictionet_layer_tcp::Syns::Taken, 0, now, 0);
}

/// The full-scoreboard case: a valid block
/// that arrives when the scoreboard has no place left is dropped natively
/// (`Runs::add`) but held by the spec (`sackedBlocksSinceRto`). Once an ACK
/// of new data frees places, a duplicate ACK that repeats it is no new
/// SACK information (RFC 5681 section 3.2 step 1, RFC 6675 section 2): a
/// block counts as new only on a hole at or past `dropped`, so no Limited
/// Transmit credit.
#[test]
fn limited_transmit_from_a_block_the_full_scoreboard_dropped() {
    let (mut a, b) = pair(Opts::PLAIN, 5353);
    assert!(matches!(a.rows[0].incarnation.agreed.sack, Sack::On));
    let bseq = b.rows[0].incarnation.send.next;
    let mss = a.rows[0].incarnation.congestion.mss;
    let cap = a.rows[0].sacked.rows.len() as u64;
    let now = 10;
    row_send(&mut a, 0, &vec![7u8; mss as usize]).unwrap();
    let _ = drain(&mut a, now);
    let u = a.rows[0].incarnation.send.una;
    let t = a.rows[0].incarnation.timers.retransmit;
    a.fire_timers(t);
    let _ = drain(&mut a, t);
    show("timeout", &a);
    row_send(&mut a, 0, &vec![8u8; 8 * mss as usize]).unwrap();
    let _ = drain(&mut a, t);
    show("queued", &a);
    // One-octet blocks at u + 100 + 2k, four per ACK; the window alternates
    // so none is a duplicate ACK.
    // Ten low blocks (the ACK below frees their places), the rest above it.
    let blocks: Vec<(u64, u64)> = (0..cap + 4)
        .map(|k| {
            let at = if k < 10 {
                u + 100 + 2 * k
            } else {
                u + 800 + 2 * k
            };
            (at, at + 1)
        })
        .collect();
    assert!(blocks.last().unwrap().1 <= u + mss);
    let mut w = 60000u16;
    for chunk in blocks.chunks(4) {
        w ^= 1;
        b_ack_w(&mut a, bseq, u, chunk, w, t + 1);
    }
    let sb = &a.rows[0].sacked;
    eprintln!("cap {cap} len {} dropped {}", sb.len, sb.dropped);
    assert!(sb.dropped > 0, "the scoreboard dropped a block");
    show("filled", &a);
    let x = *blocks.last().unwrap();
    // An ACK of new data past the ten low runs frees their places; half an
    // SMSS acknowledged in slow start leaves room for one segment, which
    // fills cwnd.
    let ack = u + mss / 2;
    w ^= 1;
    b_ack_w(&mut a, bseq, ack, &[], w, t + 2);
    show("advanced", &a);
    let _ = drain(&mut a, t + 2);
    show("pulled", &a);
    let r = a.rows[0].incarnation;
    assert_eq!(r.send.next, r.send.max);
    assert!(
        r.send.max - r.send.una >= r.congestion.cwnd,
        "flight at cwnd"
    );
    // The duplicate ACK repeats the dropped block. Natively it cannot tell
    // whether the block was reported before (the scoreboard had no place
    // for it), so it is no new SACK information: no credit, no new data.
    b_ack_w(&mut a, bseq, ack, &[x], w, t + 3);
    show("dup", &a);
    let r = a.rows[0].incarnation;
    assert_eq!(r.congestion.duplicate_acks, 1);
    assert_eq!(
        r.send_cold.limited_credit, 0,
        "no credit from a dropped block"
    );
    let before = r.send.max;
    let _ = drain(&mut a, t + 3);
    show("lt", &a);
    assert_eq!(
        a.rows[0].incarnation.send.max, before,
        "no Limited Transmit segment"
    );
}

/// With Nagle enabled and unacknowledged data in flight, Limited Transmit
/// must not bypass Nagle and sender silly-window avoidance to emit a sub-MSS
/// segment of new data on a duplicate ACK (RFC 9293 sections 3.7.4 and
/// 3.8.6.2.1).
#[test]
fn limited_transmit_respects_nagle_and_holds_sub_mss_tail() {
    let (mut a, b) = pair(Opts::PLAIN, 5353);
    a.rows[0].set_nagle(true);
    assert!(matches!(a.rows[0].incarnation.agreed.sack, Sack::On));
    let bseq = b.rows[0].incarnation.send.next;
    let mss = a.rows[0].incarnation.congestion.mss;
    let cwnd = a.rows[0].incarnation.congestion.cwnd;
    assert!(cwnd >= 2 * mss, "initial window holds multiple segments");
    let now = 10;
    let tail = 264usize;
    assert!((tail as u64) < mss);
    row_send(&mut a, 0, &vec![7u8; cwnd as usize + tail]).unwrap();
    let initial = drain(&mut a, now);
    assert!(!initial.is_empty(), "initial flight sent");
    let u = a.rows[0].incarnation.send.una;
    let before = a.rows[0].incarnation.send.max;
    assert_eq!(before - u, cwnd, "flight fills cwnd while tail waits");
    b_ack(&mut a, bseq, u, &[(u + mss, u + 2 * mss)], now + 1);
    let extra = drain(&mut a, now + 1);
    assert!(
        extra.is_empty(),
        "Nagle must hold the {tail}-byte sub-MSS tail while {} bytes remain unacknowledged",
        before - u
    );
    assert_eq!(
        a.rows[0].incarnation.send.max, before,
        "no sub-MSS new data sent on duplicate ACK with Nagle enabled"
    );
}
