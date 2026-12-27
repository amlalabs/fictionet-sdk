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
    let r2 = a.rows[0].incarnation;
    assert_eq!(r2.send.una, u);
    assert_eq!(r2.send.max, u + 2 * mss, "a Limited Transmit segment");
    assert!(out.iter().any(|s| common::text_len(s) == mss as usize));
    assert_eq!(r.congestion.cwnd, mss, "its octets reach cwnd past SND.UNA");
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
    let _ = a.take(&B_TO_A, &buf, fictionet_layer_tcp::Syns::Taken, now);
}

/// A sender whose full scoreboard dropped blocks after a timeout, and whose flight then fills cwnd.
struct Dropped {
    a: Host,
    bseq: u64,
    ack: u64,
    window: u16,
    /// The last block the scoreboard dropped.
    last: (u64, u64),
    now: u64,
}

fn full_scoreboard_dropped() -> Dropped {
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
    Dropped {
        a,
        bseq,
        ack,
        window: w,
        last: x,
        now: t + 3,
    }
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
    let Dropped {
        mut a,
        bseq,
        ack,
        window,
        last,
        now,
    } = full_scoreboard_dropped();
    // The duplicate ACK repeats the dropped block. Natively it cannot tell
    // whether the block was reported before (the scoreboard had no place
    // for it), so it is no new SACK information: no credit, no new data.
    b_ack_w(&mut a, bseq, ack, &[last], window, now);
    show("dup", &a);
    let r = a.rows[0].incarnation;
    assert_eq!(r.congestion.duplicate_acks, 1);
    assert_eq!(
        r.send_cold.limited_credit, 0,
        "no credit from a dropped block"
    );
    let before = r.send.max;
    let _ = drain(&mut a, now);
    show("lt", &a);
    assert_eq!(
        a.rows[0].incarnation.send.max, before,
        "no Limited Transmit segment"
    );
}

/// Three blocks below the last dropped one are new, and the scoreboard cannot tell: RFC 6675 section 2 counts their
/// ACKs, and the row does not. The next block it can tell is the fourth duplicate, and Limited Transmit is for the
/// first two (RFC 3042 section 2).
#[test]
fn no_limited_transmit_while_dropped_blocks_leave_the_count_short() {
    let Dropped {
        mut a,
        bseq,
        ack,
        window,
        last,
        now,
    } = full_scoreboard_dropped();
    for at in [ack + 10, ack + 12, ack + 14] {
        b_ack_w(&mut a, bseq, ack, &[(at, at + 1)], window, now);
        assert_eq!(a.rows[0].incarnation.send_cold.limited_credit, 0);
    }
    let above = last.1 + 10;
    b_ack_w(&mut a, bseq, ack, &[(above, above + 1)], window, now);
    show("fourth", &a);
    assert_eq!(a.rows[0].incarnation.send_cold.limited_credit, 0);
    let before = a.rows[0].incarnation.send.max;
    let _ = drain(&mut a, now);
    assert_eq!(a.rows[0].incarnation.send.max, before);
}

/// An ACK below SND.UNA fills the scoreboard, and the next one's block is dropped. A third ACK with a new block then
/// arrives below the dropped one. The scoreboard cannot tell, but RFC 6675 section 2 counts it, and Limited Transmit
/// is for the first two (RFC 3042 section 2), so the credit they gave ends.
#[test]
fn a_block_the_scoreboard_cannot_judge_ends_the_credit() {
    let (mut a, b) = pair(Opts::PLAIN, 5454);
    assert!(matches!(a.rows[0].incarnation.agreed.sack, Sack::On));
    let bseq = b.rows[0].incarnation.send.next;
    let mss = a.rows[0].incarnation.congestion.mss;
    let cap = a.rows[0].sacked.rows.len() as u64;
    row_send(&mut a, 0, &vec![7u8; 3 * mss as usize]).unwrap();
    let _ = drain(&mut a, 10);
    let old = a.rows[0].incarnation.send.una;
    let una = old + mss;
    b_ack(&mut a, bseq, una, &[], 11);
    let t = a.rows[0].incarnation.timers.retransmit;
    a.fire_timers(t);
    let _ = drain(&mut a, t);
    row_send(&mut a, 0, &vec![8u8; 8 * mss as usize]).unwrap();
    let run = |k: u64| (una + 100 + 4 * k, una + 101 + 4 * k);
    let runs: Vec<_> = (0..cap).map(run).collect();
    for chunk in runs.chunks(4) {
        b_ack(&mut a, bseq, old, chunk, t + 1);
    }
    assert_eq!(a.rows[0].sacked.len as u64, cap);
    assert!(a.rows[0].sacked.dropped <= una);
    for (count, k) in [(1, 0), (2, 1)] {
        let (left, right) = run(k);
        b_ack(&mut a, bseq, una, &[(left, right + 1)], t + 1);
        assert_eq!(a.rows[0].incarnation.send_cold.limited_credit, count);
    }
    b_ack(&mut a, bseq, old, &[run(cap)], t + 1);
    assert!(a.rows[0].sacked.dropped > una);
    let below = una + 50;
    b_ack_w(&mut a, bseq, una, &[(below, below + 1)], 60000, t + 1);
    show("third", &a);
    assert_eq!(a.rows[0].incarnation.send_cold.limited_credit, 0);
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
