//! Native checks for `EmitStreamOblResidual.cwndBnd_new` (RFC 5681
//! section 3.2 step 1, RFC 3042, RFC 6675 section 2, RFC 6582 section 3.2).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

mod witness_common;

use fictionet_layer_tcp::{Recovery, Sack, wire};
use fictionet_proto_tcp::segment::{self, Outgoing, SackBlock, Summary};
use witness_common::{B_TO_A, F_ACK, Host, Opts, drain, pair, text_len};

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

/// With SACK agreed, a first duplicate ACK with new SACK information gives
/// one Limited Transmit credit; a second duplicate ACK with no new SACK
/// information ends it, so the next pull sends no new data.
#[test]
fn limited_transmit_after_a_duplicate_ack_without_new_sack_information() {
    let (mut a, b) = pair(Opts::PLAIN, 4242);
    assert!(matches!(a.rows[0].incarnation.agreed.sack, Sack::On));
    let bseq = b.rows[0].incarnation.send.next;
    let mss = a.rows[0].incarnation.congestion.mss;
    let now = 10;
    a.rows[0].send(&vec![7u8; 20 * mss as usize]).unwrap();
    let first = drain(&mut a, now);
    let r0 = a.rows[0].incarnation;
    let u = r0.send.una;
    let flight = r0.send.max - u;
    assert!(!first.is_empty());
    assert!(
        flight >= r0.congestion.cwnd,
        "flight {flight} cwnd {}",
        r0.congestion.cwnd
    );
    // Duplicate ACK 1: SACKs the second segment (new SACK information).
    b_ack(&mut a, bseq, u, &[(u + mss, u + 2 * mss)], now + 1);
    let r1 = a.rows[0].incarnation;
    assert_eq!(r1.congestion.duplicate_acks, 1);
    assert_eq!(r1.send_cold.limited_credit, 1);
    // Duplicate ACK 2, before any pull: the same block, nothing new. Under
    // SACK it neither gives nor keeps the Limited Transmit credit ("a sender
    // using SACK MUST NOT send new data unless the incoming duplicate
    // acknowledgment contains new SACK information").
    b_ack(&mut a, bseq, u, &[(u + mss, u + 2 * mss)], now + 1);
    let r2 = a.rows[0].incarnation;
    assert_eq!(r2.congestion.duplicate_acks, 2);
    assert_eq!(r2.congestion.recovery, Recovery::None);
    assert_eq!(r2.send_cold.limited_credit, 0, "the credit ends");
    let out = drain(&mut a, now + 1);
    let r3 = a.rows[0].incarnation;
    assert_eq!(r3.send.max, r2.send.max, "no new data");
    assert!(out.iter().all(|s| text_len(s) == 0));
}

/// Without SACK, partial ACKs of less than one SMSS each deflate cwnd by the
/// octets acknowledged with nothing added back (RFC 6582 section 3.2 step 3),
/// so cwnd falls below one segment while fast recovery goes on; the
/// retransmission of the first unacknowledged segment (`plan_first`) has no
/// cwnd check and sends octets at offsets at or past cwnd from SND.UNA.
#[test]
fn newreno_partial_ack_resend_past_a_deflated_cwnd() {
    let o = Opts {
        sack: false,
        ..Opts::PLAIN
    };
    let (mut a, b) = pair(o, 5151);
    assert!(matches!(a.rows[0].incarnation.agreed.sack, Sack::Off));
    let bseq = b.rows[0].incarnation.send.next;
    let mss = a.rows[0].incarnation.congestion.mss;
    let mut now = 10;
    // Grow cwnd to at least 10 segments.
    for _ in 0..40 {
        let r = a.rows[0].incarnation;
        if r.congestion.cwnd >= 10 * mss {
            break;
        }
        let k = (r.congestion.cwnd / mss) as usize;
        a.rows[0].send(&vec![1u8; k * mss as usize]).unwrap();
        let _ = drain(&mut a, now);
        let max = a.rows[0].incarnation.send.max;
        now += 40;
        let mut at = a.rows[0].incarnation.send.una;
        while at < max {
            at = (at + mss).min(max);
            b_ack(&mut a, bseq, at, &[], now);
            let _ = drain(&mut a, now);
        }
        now += 1;
    }
    let r = a.rows[0].incarnation;
    assert!(r.congestion.cwnd >= 10 * mss, "cwnd {}", r.congestion.cwnd);
    a.rows[0].send(&vec![2u8; 10 * mss as usize]).unwrap();
    let out0 = drain(&mut a, now);
    assert_eq!(out0.len(), 10);
    let u = a.rows[0].incarnation.send.una;
    now += 40;
    for _ in 0..3 {
        b_ack(&mut a, bseq, u, &[], now);
    }
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    let _ = drain(&mut a, now);
    let mut found = None;
    let mut una = u;
    for _ in 0..30 {
        now += 1;
        una += mss - 1;
        b_ack(&mut a, bseq, una, &[], now);
        let r = a.rows[0].incarnation;
        if r.congestion.recovery != Recovery::Fast {
            break;
        }
        let out = drain(&mut a, now);
        for s in out.iter().filter(|s| text_len(s) > 0) {
            let seq = witness_common::seq_of(s);
            if seq == r.send.una as u32 && text_len(s) as u64 > r.congestion.cwnd {
                found = Some((r.congestion.cwnd, text_len(s)));
            }
        }
        if found.is_some() {
            break;
        }
    }
    let (cwnd, text) = found.expect("a resend at SND.UNA longer than cwnd");
    assert!(cwnd < text as u64);
}

/// Before any ACK of new data, with the initial window's segments all sent,
/// a duplicate ACK's Limited Transmit credit sends one more segment of new
/// data (`plan_limited_transmit` runs before the initial window's count in
/// `plan_new_cold`): more new-data segments than the initial window allows
/// (RFC 5681 section 3.1) while SND.UNA = ISS + 1 and no recovery.
#[test]
fn limited_transmit_past_the_initial_window_count() {
    let o = Opts {
        sack: false,
        ..Opts::PLAIN
    };
    let (mut a, b) = pair(o, 6161);
    let bseq = b.rows[0].incarnation.send.next;
    let r0 = a.rows[0].incarnation;
    let mss = r0.congestion.mss;
    assert_eq!(r0.send.una, r0.send.iss + 1);
    let iw = if mss > 2190 {
        2
    } else if mss > 1095 {
        3
    } else {
        4
    };
    let now = 10;
    a.rows[0].send(&vec![5u8; 20 * mss as usize]).unwrap();
    let first: Vec<_> = drain(&mut a, now)
        .into_iter()
        .filter(|s| text_len(s) > 0)
        .collect();
    assert_eq!(first.len(), iw, "the initial window");
    let u = a.rows[0].incarnation.send.una;
    b_ack(&mut a, bseq, u, &[], now + 1);
    assert_eq!(a.rows[0].incarnation.congestion.duplicate_acks, 1);
    let more: Vec<_> = drain(&mut a, now + 1)
        .into_iter()
        .filter(|s| text_len(s) > 0)
        .collect();
    let r = a.rows[0].incarnation;
    assert_eq!(r.send.una, r.send.iss + 1, "no ACK of new data");
    assert_eq!(r.congestion.recovery, Recovery::None);
    assert_eq!(more.len(), 1, "one Limited Transmit segment of new data");
    assert!(first.len() + more.len() > iw);
}

fn b_ack_flags(a: &mut Host, seq: u64, ack: u64, sack: &[(u64, u64)], flags: u8, now: u64) {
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
        flags,
        window: u16::MAX,
        urgent: 0,
        options,
    };
    let n = segment::header_len(&B_TO_A, &out, 0, 0).expect("header");
    let mut buf = vec![0u8; n];
    assert!(segment::write(&B_TO_A, &out, &[], n, &mut buf));
    let _ = a.take(&B_TO_A, &buf, fictionet_layer_tcp::Syns::Taken, now);
}

/// With SACK, an ACK that lands inside a SACKed run trims the run to start
/// at the new SND.UNA (`prune_below`). SACK loss recovery entered with an
/// ECN-Echo keeps ssthresh, and cwnd, at most the ssthresh before (here two
/// SMSS). The fast retransmit (`plan_first`, from SND.UNA = HighRxt) starts
/// at the first hole, past that run: it must still stay within cwnd from
/// SND.UNA (RFC 5681 section 2), like `plan_lost`.
#[test]
fn sack_fast_retransmit_past_a_run_at_snd_una() {
    let o = Opts {
        ecn: true,
        ..Opts::PLAIN
    };
    let (mut a, b) = pair(o, 7272);
    assert!(matches!(a.rows[0].incarnation.agreed.sack, Sack::On));
    let bseq = b.rows[0].incarnation.send.next;
    let mss = a.rows[0].incarnation.congestion.mss;
    let mut now = 10;
    // Rounds: each sends a cwnd of segments and acknowledges them one by one;
    // one ECN-Echo on the first round (the initial window) brings ssthresh to
    // at most two SMSS, then congestion avoidance grows cwnd past 8 SMSS.
    let mut echoed = false;
    for _ in 0..200 {
        let r = a.rows[0].incarnation;
        if echoed && r.congestion.cwnd >= 9 * mss {
            break;
        }
        let k = (r.congestion.cwnd / mss).max(1) as usize;
        a.rows[0].send(&vec![1u8; k * mss as usize]).unwrap();
        let _ = drain(&mut a, now);
        let max = a.rows[0].incarnation.send.max;
        now += 40;
        let mut at = a.rows[0].incarnation.send.una;
        let echo = !echoed;
        while at < max {
            at = (at + mss).min(max);
            let f = if echo {
                F_ACK | witness_common::F_ECE
            } else {
                F_ACK
            };
            b_ack_flags(&mut a, bseq, at, &[], f, now);
            let _ = drain(&mut a, now);
        }
        echoed |= echo;
        now += 1;
    }
    let r = a.rows[0].incarnation;
    assert!(
        r.congestion.cwnd >= 9 * mss && r.congestion.ssthresh <= 2 * mss,
        "cwnd {} ssthresh {}",
        r.congestion.cwnd,
        r.congestion.ssthresh
    );
    a.rows[0].send(&vec![2u8; 8 * mss as usize]).unwrap();
    let out0 = drain(&mut a, now);
    assert_eq!(out0.iter().filter(|s| text_len(s) > 0).count(), 8);
    let u = a.rows[0].incarnation.send.una;
    now += 40;
    // SACK [u + SMSS, u + 3 SMSS): two SMSS, not lost.
    b_ack(&mut a, bseq, u, &[(u + mss, u + 3 * mss)], now);
    let _ = drain(&mut a, now);
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::None);
    // An ACK one octet into that run: the run now starts at SND.UNA.
    b_ack(&mut a, bseq, u + mss + 1, &[], now);
    let _ = drain(&mut a, now);
    let una = a.rows[0].incarnation.send.una;
    assert_eq!(una, u + mss + 1);
    // A duplicate ACK with ECN-Echo SACKs [u + 4 SMSS, u + 7 SMSS): the hole
    // below it is lost; SACK recovery starts with cwnd <= ssthresh before.
    b_ack_flags(
        &mut a,
        bseq,
        una,
        &[(u + 4 * mss, u + 7 * mss)],
        F_ACK | witness_common::F_ECE,
        now,
    );
    let r = a.rows[0].incarnation;
    assert_eq!(r.congestion.recovery, Recovery::Fast);
    assert_eq!(format!("{:?}", r.resend), "First");
    let out = drain(&mut a, now);
    for s in out.iter().filter(|s| text_len(s) > 0) {
        let off = u64::from(witness_common::seq_of(s)).wrapping_sub(una) & 0xffff_ffff;
        assert!(
            off + text_len(s) as u64 <= r.congestion.cwnd,
            "a resend at offset {off} with {} octets past cwnd {}",
            text_len(s),
            r.congestion.cwnd
        );
    }
}
