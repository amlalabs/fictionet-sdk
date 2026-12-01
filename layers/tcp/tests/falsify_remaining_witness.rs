//! Witnesses for the statements `tests/falsify_remaining.rs` (the checker in
//! `src/trace/falsify.rs`) found false as typed. Each test drives the native
//! host to the step and asserts the native facts that, with the spec
//! definition named in its comment, make the statement's clause false.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

mod witness_common;

use fictionet_core::layer::Layer;
use fictionet_layer_tcp::{Bound, Ends, FAR, Recovery, State, Syns, lift_seq, wire};
use fictionet_proto_tcp::segment::{self, Outgoing, SackBlock, Summary};
use witness_common::*;

/// `RowEmitMinimalStep.hstream_obl` / `EmitStreamOblResidual.retxTim_new`.
///
/// Crossed SYNs (RFC 9293 section 3.5, figure 7): A and B both OPEN
/// actively, each takes the other's SYN in SYN-SENT and answers with a
/// <SYN,ACK> at its ISS, at time 2, long before any retransmission timeout
/// (the initial RTO is 1 s). That <SYN,ACK> is a `streamSend` that
/// `retransmits` position ISS (the SYN at ISS went at time 1 and is still
/// outstanding: SND.UNA = ISS < SND.NXT = ISS + 1), and `fastRetransmit` is
/// false (no duplicate ACKs). `retxTim_new` then needs one of: a loss
/// episode (none: no loss detected, recovery not Fast), the last send of
/// ISS at least one RTO before the emit with a `timerExpired` since (none:
/// 2 - 1 < 1000, no expiry), or a Packet Too Big in response (none). So
/// the clause is false at this emit.
#[test]
fn crossed_syn_ack_retransmits_iss_with_no_loss_timeout_or_pmtu() {
    let mut a = made(65536, 11);
    let mut b = made(65536, 12);
    a.connect(
        0,
        Ends {
            network: A_TO_B,
            local_port: 10000,
            remote_port: 20000,
        },
        1,
    )
    .unwrap();
    b.connect(
        0,
        Ends {
            network: B_TO_A,
            local_port: 20000,
            remote_port: 10000,
        },
        1,
    )
    .unwrap();
    let syn_a = drain(&mut a, 1);
    let syn_b = drain(&mut b, 1);
    assert_eq!(syn_a.len(), 1);
    assert_eq!(syn_b.len(), 1);
    assert_eq!(flags_of(&syn_a[0]) & (F_SYN | F_ACK), F_SYN);
    let rto = a.rows[0].incarnation.rtt.rto() as u64;
    assert!(rto >= 1000);
    // A takes B's SYN in SYN-SENT: SYN-RECEIVED, a <SYN,ACK> owed.
    let _ = a.take(&B_TO_A, &syn_b[0], Syns::Taken, 2);
    let before = a.rows[0].incarnation;
    assert_eq!(before.state, State::SynReceived);
    assert_eq!(before.send.una, before.send.iss, "our SYN unacknowledged");
    assert_eq!(before.send.max, before.send.iss + 1, "our SYN went");
    assert_ne!(
        before.congestion.recovery,
        Recovery::Fast,
        "no loss episode"
    );
    assert_eq!(before.congestion.duplicate_acks, 0);
    assert_eq!(before.retrans.retransmissions, 0, "no timeout");
    assert!(before.timers.retransmit == FAR || before.timers.retransmit > 2);
    let out = drain(&mut a, 2);
    assert_eq!(out.len(), 1);
    let s = &out[0];
    assert_eq!(flags_of(s) & (F_SYN | F_ACK | F_RST), F_SYN | F_ACK);
    // It occupies ISS, still outstanding: a retransmission of ISS at time 2,
    // one millisecond after the SYN, with no expiry in between.
    assert_eq!(lift_seq(before.send.una, seq_of(s)), before.send.iss);
    assert!(2 - 1 < rto);
    let after = a.rows[0].incarnation;
    assert_eq!(after.retrans.retransmissions, 0);
    assert_ne!(after.congestion.recovery, Recovery::Fast);
}

/// `EmitTouchedResidual.retrans_sync`, its first clause `stalledSince a tr
/// (UInt32.ofNat row.send.una.val) = some row.retrans.una_since.val`.
///
/// The first segment of text is prepared at 110 and the layer below defers
/// it (`deferred`, logged `.lowerDeferred 110`); the native row starts its
/// stall clock there (`una_since = 110`). The link comes up and the segment
/// is emitted at 500 (`.sent` at 500): SND.UNA < SND.MAX after the emit and
/// `una_since` stays 110. `stalledSince` (Endpoint.lean) sets its value
/// only on a `.sent` occupying the position, clears it on every other entry
/// after which the position is not outstanding (`.lowerDeferred` sends
/// nothing, so SND.UNA is not outstanding after it), and so is `some 500`.
#[test]
fn deferred_first_send_keeps_una_since_at_the_deferral() {
    let o = Opts::PLAIN;
    let (mut a, _b) = pair(o, 77);
    let una = a.rows[0].incarnation.send.una;
    assert_eq!(a.rows[0].incarnation.send.max, una, "nothing outstanding");
    assert_eq!(a.rows[0].send(b"data").unwrap(), 4);
    a.prepare(110).expect("the text is offered");
    a.deferred(110);
    let r = a.rows[0].incarnation;
    assert_eq!(r.send.max, una, "nothing went");
    assert_eq!(r.retrans.una_since, 110);
    let rto = r.rtt.rto() as u64;
    assert!(500 < 110 + rto, "no timeout before the send");
    a.unblocked();
    let out = drain(&mut a, 500);
    assert_eq!(out.len(), 1);
    assert_eq!(text_len(&out[0]), 4);
    let r = a.rows[0].incarnation;
    assert!(r.send.una < r.send.max, "the text is outstanding");
    assert_eq!(r.retrans.retransmissions, 0);
    // The spec's stalledSince is 500, the time of the only `.sent` of
    // SND.UNA; the row's una_since is the deferral's 110.
    assert_eq!(r.retrans.una_since, 110);
}

/// `EmitTouchedResidual.retrans_sync`, first clause, near the end of the
/// host clock: text sent at `FAR - 1500` is lost; the retransmission timer
/// expires one RTO later, and the backed-off deadline (`now + 2 RTO`) is
/// past `u64::MAX`, so the timer saturates to `FAR` (unarmed). The spec's
/// `stalledSince` keeps the first send's time (a `.timerExpired` and a
/// resend keep it while the position stays outstanding). Found false on
/// 6ac4464c34 (the resend restarted `una_since` at the expiry); since
/// b544049745 a stall restart needs SND.MAX = SND.UNA, and `una_since`
/// keeps the first send: the clause holds here.
#[test]
fn saturated_rto_deadline_keeps_una_since_at_the_first_send() {
    let (mut a, _b) = pair(Opts::PLAIN, 99);
    let t0 = FAR - 1500;
    assert_eq!(a.rows[0].send(&[7; 100]).unwrap(), 100);
    let first = drain(&mut a, t0);
    assert_eq!(first.len(), 1, "the text goes (and is lost)");
    let r = a.rows[0].incarnation;
    assert!(r.send.una < r.send.max);
    assert_eq!(r.retrans.una_since, t0);
    let expiry = r.timers.retransmit;
    assert!(expiry != FAR && expiry > t0);
    let resend = drain(&mut a, expiry);
    assert_eq!(resend.len(), 1, "the timer's retransmission");
    assert_eq!(seq_of(&resend[0]), seq_of(&first[0]));
    let r = a.rows[0].incarnation;
    assert!(r.send.una < r.send.max, "SND.UNA outstanding throughout");
    assert_eq!(
        r.timers.retransmit, FAR,
        "the backed-off deadline saturates"
    );
    assert_eq!(r.retrans.una_since, t0, "stalledSince: the first send");
}

/// B's ACK to A: SEG.ACK `ack` (lifted), SACK blocks `sack` (lifted), at
/// RCV.NXT of A's peer (B's SND.NXT, unchanged: B sends no text).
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
    let _ = a.take(&B_TO_A, &buf, Syns::Taken, now);
}

/// `RowEmitMinimalStep.hstream_obl` / `EmitStreamOblResidual.cwndBnd_new`,
/// the clause for a position sent before: `sentBefore ∧ OrigInWindow ∧
/// (y - SND.UNA) < c.cwnd` with `c = congestionNow` (the native cwnd by
/// `cong_sync`). In loss recovery an ACK past the recovery point that
/// still leaves SACKed data above a hole ends the episode and opens a new
/// one (cwnd = ssthresh), and the next segment the row retransmits is the
/// first unSACKed one above the highest SACK block, `cwnd` or more octets
/// past SND.UNA (found by the checker in DST seed 1000539, ours-smol).
/// None of the clause's other disjuncts holds: the window is open, and
/// limited transmit needs `inRecovery` false.
#[test]
fn recovery_resend_at_or_past_cwnd_from_una() {
    let mut o = Opts::PLAIN;
    o.bytes = 1 << 20;
    let (mut a, b) = pair(o, 4242);
    let bseq = b.rows[0].incarnation.send.next;
    drop(b);
    let mss = a.rows[0].incarnation.congestion.mss;
    let mut now = 10;
    // Slow start to at least 24 segments, every segment acknowledged.
    for _ in 0..200 {
        let r = a.rows[0].incarnation;
        if r.congestion.cwnd >= 24 * mss {
            break;
        }
        let k = (r.congestion.cwnd / mss) as usize + 2;
        a.rows[0].send(&vec![1u8; k * mss as usize]).unwrap();
        let _ = drain(&mut a, now);
        let max = a.rows[0].incarnation.send.max;
        let mut at = a.rows[0].incarnation.send.una;
        while at < max {
            at = (at + mss).min(max);
            now += 1;
            b_ack(&mut a, bseq, at, &[], now);
            let _ = drain(&mut a, now);
        }
        // Anything left queued goes and is acknowledged too.
        for _ in 0..50 {
            let r = a.rows[0].incarnation;
            if r.send.una == r.send.max && a.rows[0].send_buffer.len == 0 {
                break;
            }
            now += 1;
            let _ = drain(&mut a, now);
            let max = a.rows[0].incarnation.send.max;
            b_ack(&mut a, bseq, max, &[], now);
        }
    }
    let cwnd0 = a.rows[0].incarnation.congestion.cwnd;
    assert!(cwnd0 >= 24 * mss, "cwnd {cwnd0}");
    // Ten segments P0..P9 out; plenty more queued for the recovery.
    let u = a.rows[0].incarnation.send.una;
    let p = |i: u64| u + i * mss;
    a.rows[0].send(&vec![2u8; 60 * mss as usize]).unwrap();
    now += 1;
    let _ = drain(&mut a, now);
    let max0 = a.rows[0].incarnation.send.max;
    assert!(max0 >= p(10));
    // P0 lost: duplicates SACKing P1.. enter recovery and resend P0; more
    // duplicates clock out new data.
    let top0 = max0;
    for i in 0..40u64 {
        now += 1;
        let right = (p(2 + i)).min(top0);
        b_ack(&mut a, bseq, u, &[(p(1), right)], now);
        let _ = drain(&mut a, now);
    }
    let r = a.rows[0].incarnation;
    assert_eq!(r.congestion.recovery, Recovery::Fast, "in recovery");
    let recover = r.congestion.recover;
    let max1 = r.send.max;
    assert!(
        max1 > recover + 1 + 4 * mss,
        "new data went past the recovery point: una {} max0 {} max1 {max1} recover {recover} cwnd {} queued {}",
        r.send.una,
        max0 - u,
        r.congestion.cwnd,
        a.rows[0].send_buffer.len
    );
    // The full ACK: P0 repaired, everything up to recover + 1 and a little
    // beyond acknowledged, a SACK block above a hole, the tail unSACKed.
    let ack = recover + 1 + mss;
    let hole_end = ack + mss;
    let sack_top = max1 - 3 * mss;
    assert!(sack_top > hole_end);
    // The hole at the new SND.UNA was resent during the old episode
    // (it was below SACKed data with three segments above it).
    now += 1;
    b_ack(
        &mut a,
        bseq,
        u,
        &[(p(1), recover + 1), (hole_end, sack_top)],
        now,
    );
    let _ = drain(&mut a, now);
    now += 1;
    b_ack(&mut a, bseq, ack, &[(hole_end, sack_top)], now);
    let pre = a.rows[0].incarnation;
    let out = drain(&mut a, now);
    let mut far = None;
    for s in &out {
        let seq = lift_seq(pre.send.una, seq_of(s));
        if text_len(s) > 0 && seq < pre.send.max && seq - pre.send.una >= pre.congestion.cwnd {
            far = Some(seq);
            break;
        }
    }
    let seqs: Vec<u64> = out
        .iter()
        .map(|s| lift_seq(pre.send.una, seq_of(s)) - pre.send.una)
        .collect();
    let seq = far.unwrap_or_else(|| {
        panic!(
            "no resend at or past cwnd: una {} max {} cwnd {} ssthresh {} recovery {:?} recover {} sent offsets {seqs:?} (sack_top - una {})",
            pre.send.una,
            pre.send.max,
            pre.congestion.cwnd,
            pre.congestion.ssthresh,
            pre.congestion.recovery,
            pre.congestion.recover,
            sack_top - pre.send.una
        )
    });
    assert_eq!(pre.congestion.recovery, Recovery::Fast);
    assert!(
        pre.send.window > seq - pre.send.una,
        "inside the peer window"
    );
}

/// `RowEmitMinimalStep.hsend` / `SendOk`'s `SendRules`, the owed-replies
/// clause: the first owed reply `r` must be answered (`ReplyOk a p s r`),
/// and `ReplyOk (.ack n)` needs SYN clear.
///
/// Passive open: B in LISTEN takes A's SYN, enters SYN-RECEIVED and sends
/// its <SYN,ACK> (the owed `.synAck` answered; it is lost). A's SYN arrives
/// again (a retransmission) once B's retransmission timer is due:
/// SEG.SEQ = IRS is below RCV.NXT = IRS + 1, not acceptable, and in a
/// passive SYN-RECEIVED the RFC 5961 SYN branch is excluded, so `ActionOk`
/// leaves `.replyAck` (§3.10.7.4 first check) and `demandedReply` owes
/// `.ack RCV.NXT`. B's next segment is the timer's <SYN,ACK> (SYN set):
/// `ReplyOk (.ack n)` is false, and so is the clause (it is no reset).
/// (Before the timer is due B answers with a bare ACK, which is fine.)
#[test]
fn syn_received_answers_an_owed_ack_with_a_syn_ack() {
    let mut a = made(65536, 31);
    let mut b = made(65536, 32);
    b.listen(0, 80, Bound::Any).unwrap();
    a.connect(
        0,
        Ends {
            network: A_TO_B,
            local_port: 10000,
            remote_port: 80,
        },
        1,
    )
    .unwrap();
    let syn_a = drain(&mut a, 1);
    assert_eq!(syn_a.len(), 1);
    let _ = b.take(&A_TO_B, &syn_a[0], Syns::Taken, 2);
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    let first = drain(&mut b, 2);
    assert_eq!(first.len(), 1);
    assert_eq!(flags_of(&first[0]) & (F_SYN | F_ACK), F_SYN | F_ACK);
    assert!(!b.rows[0].incarnation.ack_owed, "the <SYN,ACK> answered");
    // A's SYN again once B's timer is due; B's <SYN,ACK> was lost.
    let r = b.rows[0].incarnation;
    let due = r.timers.retransmit;
    assert!(due != FAR && due > 3);
    let _ = b.take(&A_TO_B, &syn_a[0], Syns::Taken, due);
    let r2 = b.rows[0].incarnation;
    assert_eq!(r2.state, State::SynReceived);
    assert_eq!(r2.recv.next, r.recv.next, "not acceptable: below RCV.NXT");
    assert!(r2.ack_owed, "answered (.replyAck)");
    let out = drain(&mut b, due);
    assert!(!out.is_empty());
    assert_eq!(
        flags_of(&out[0]) & (F_SYN | F_ACK | F_RST),
        F_SYN | F_ACK,
        "the answer to the owed .ack is a <SYN,ACK>"
    );
}

/// `RowEmitMinimalStep.hstream_obl` / `EmitStreamOblResidual.first_syn_isn`:
/// the first SYN (no ISS yet) sits at `isnClock x.t + isnOffset net ports`,
/// `x.t` the time it is sent. The SYN is prepared at 100 (the ISS seated
/// from the clock at 100, `seat_syn_iss`), the layer below defers it, and
/// it goes at 5000 with the ISS of 100: `isn(key, ends, 5000)` differs.
#[test]
fn deferred_first_syn_keeps_the_iss_of_its_preparation() {
    let mut a = made(65536, 41);
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 20000,
    };
    a.connect(0, ends, 1).unwrap();
    a.prepare(100).expect("the SYN is offered");
    a.deferred(100);
    assert_eq!(
        a.rows[0].incarnation.send.max,
        a.rows[0].incarnation.send.iss
    );
    a.unblocked();
    let out = drain(&mut a, 5000);
    assert_eq!(out.len(), 1);
    assert_eq!(flags_of(&out[0]) & (F_SYN | F_ACK), F_SYN, "our first SYN");
    let mut key = [0u8; 32];
    key[..4].copy_from_slice(&41u32.to_le_bytes());
    assert_eq!(seq_of(&out[0]), fictionet_layer_tcp::isn(&key, &ends, 100));
    assert_ne!(seq_of(&out[0]), fictionet_layer_tcp::isn(&key, &ends, 5000));
}

/// `RowEmitMinimalStep.hstream_obl` / `EmitStreamOblResidual.congRec_new_tim`
/// (and `CongestionRecordsOk`'s timer rule it restates): after a
/// `.timerExpired` with a position outstanding (`earliestOutstanding`, SND.UNA
/// != SND.NXT) on an established connection, a congestion record with cwnd
/// <= SMSS must precede the next stream send carrying data.
///
/// B closes its window; A's zero-window probe (one octet at SND.UNA) goes
/// on the persist timer and is then outstanding; A's retransmission timer
/// (persist off) expires and A sends the probe again: cwnd stays at its
/// value above SMSS (no reduction, no congestion record), and that resend
/// carries data.
#[test]
fn probe_retransmission_after_expiry_keeps_cwnd_above_smss() {
    let (mut a, b) = pair(Opts::PLAIN, 515);
    let bseq = b.rows[0].incarnation.send.next;
    drop(b);
    let mss = a.rows[0].incarnation.congestion.mss;
    assert_eq!(a.rows[0].send(&[1; 100]).unwrap(), 100);
    let first = drain(&mut a, 10);
    assert_eq!(first.len(), 1);
    let end = a.rows[0].incarnation.send.max;
    // B acknowledges it all and closes its window.
    let r = a.rows[0].incarnation;
    let mut options = Summary::absent();
    options.sack_len = 0;
    let out = Outgoing {
        source_port: r.ends.remote_port,
        destination_port: r.ends.local_port,
        sequence: wire(bseq),
        acknowledgment: wire(end),
        flags: F_ACK,
        window: 0,
        urgent: 0,
        options,
    };
    let n = segment::header_len(&B_TO_A, &out, 0, 0).expect("header");
    let mut buf = vec![0u8; n];
    assert!(segment::write(&B_TO_A, &out, &[], n, &mut buf));
    let _ = a.take(&B_TO_A, &buf, Syns::Taken, 20);
    assert_eq!(a.rows[0].incarnation.send.window, 0);
    assert_eq!(a.rows[0].send(&[2; 100]).unwrap(), 100);
    assert!(drain(&mut a, 20).is_empty(), "the window is closed");
    // The probe goes on the persist timer.
    let mut now = 20;
    let mut probe = None;
    for _ in 0..20 {
        let r = a.rows[0].incarnation;
        let next = r.timers.persist.min(r.timers.retransmit);
        assert_ne!(next, FAR);
        now = next;
        let out = drain(&mut a, now);
        if let Some(s) = out.iter().find(|s| text_len(s) == 1) {
            probe = Some(s.clone());
            break;
        }
    }
    let probe = probe.expect("a zero-window probe");
    let r = a.rows[0].incarnation;
    assert_eq!(lift_seq(r.send.una, seq_of(&probe)), r.send.una);
    assert!(r.send.una < r.send.next, "the probe octet is outstanding");
    assert_eq!(r.timers.persist, FAR, "persist off");
    let due = r.timers.retransmit;
    assert_ne!(due, FAR, "the retransmission timer runs");
    let cwnd = r.congestion.cwnd;
    assert!(cwnd > mss, "cwnd {cwnd} above SMSS {mss}");
    // The retransmission timer expires: the probe goes again, with data.
    let out = drain(&mut a, due);
    let again = out
        .iter()
        .find(|s| text_len(s) > 0)
        .expect("the probe again");
    assert_eq!(seq_of(again), seq_of(&probe));
    let r2 = a.rows[0].incarnation;
    assert!(
        r2.retrans.retransmissions > r.retrans.retransmissions,
        "an expiry"
    );
    assert_eq!(r2.congestion.cwnd, cwnd, "no reduction to SMSS");
    assert!(r2.congestion.cwnd > r2.congestion.mss);
}

/// `congRec_new_tim` on a closed window with more than the probe octet
/// outstanding (outside the exclusion ruled 18:47, "flight is the one
/// probe octet at SND.UNA and SND.WND = 0"): A sends 300 octets; B
/// acknowledges none of them and closes its window; A's retransmission
/// timer expires with 300 octets outstanding and SND.WND = 0, and A's next
/// data segment goes with cwnd unchanged above SMSS.
#[test]
fn closed_window_expiry_with_text_outstanding_keeps_cwnd_above_smss() {
    let (mut a, b) = pair(Opts::PLAIN, 616);
    let bseq = b.rows[0].incarnation.send.next;
    drop(b);
    let mss = a.rows[0].incarnation.congestion.mss;
    let una = a.rows[0].incarnation.send.una;
    assert_eq!(a.rows[0].send(&[1; 300]).unwrap(), 300);
    let first = drain(&mut a, 10);
    assert_eq!(first.len(), 1);
    // B acknowledges nothing new and closes its window.
    let r = a.rows[0].incarnation;
    let mut options = Summary::absent();
    options.sack_len = 0;
    let out = Outgoing {
        source_port: r.ends.remote_port,
        destination_port: r.ends.local_port,
        sequence: wire(bseq),
        acknowledgment: wire(una),
        flags: F_ACK,
        window: 0,
        urgent: 0,
        options,
    };
    let n = segment::header_len(&B_TO_A, &out, 0, 0).expect("header");
    let mut buf = vec![0u8; n];
    assert!(segment::write(&B_TO_A, &out, &[], n, &mut buf));
    let _ = a.take(&B_TO_A, &buf, Syns::Taken, 20);
    let r = a.rows[0].incarnation;
    assert_eq!(r.send.window, 0, "the window is closed");
    assert_eq!(r.send.max - r.send.una, 300, "300 octets outstanding");
    let cwnd = r.congestion.cwnd;
    assert!(cwnd > mss);
    // Timers run until the retransmission timer expires with the text
    // outstanding and the window closed.
    let mut found = None;
    for _ in 0..20 {
        let r = a.rows[0].incarnation;
        let due = r.timers.retransmit.min(r.timers.persist);
        assert_ne!(due, FAR);
        let out = drain(&mut a, due);
        let r2 = a.rows[0].incarnation;
        if r2.retrans.retransmissions > r.retrans.retransmissions {
            assert_eq!(r.send.window, 0);
            assert!(
                r.send.max - r.send.una > 1,
                "more than a probe octet outstanding"
            );
            found = Some((out, r2));
            break;
        }
    }
    let (out, r2) = found.expect("a retransmission timer expiry");
    let data = out
        .iter()
        .find(|s| text_len(s) > 0)
        .expect("a data segment");
    assert_eq!(lift_seq(r2.send.una, seq_of(data)), r2.send.una);
    assert_eq!(r2.congestion.cwnd, cwnd, "no reduction to SMSS");
    assert!(r2.congestion.cwnd > r2.congestion.mss);
}

/// B's ACK to A with `flags` (ACK plus ECE, say), window `window`, SACK
/// blocks `sack` (lifted), at B's SND.NXT `seq`.
fn b_ack_with(
    a: &mut Host,
    seq: u64,
    ack: u64,
    sack: &[(u64, u64)],
    flags: u8,
    window: u16,
    now: u64,
) {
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
        window,
        urgent: 0,
        options,
    };
    let n = segment::header_len(&B_TO_A, &out, 0, 0).expect("header");
    let mut buf = vec![0u8; n];
    assert!(segment::write(&B_TO_A, &out, &[], n, &mut buf));
    let _ = a.take(&B_TO_A, &buf, Syns::Taken, now);
}

/// `RowEmitMinimalStep.hstream_obl` / `EmitStreamOblResidual.cwndRed_new_tim`:
/// after a `.timerExpired` on an established connection that has sent ECT
/// (`ectEver`), a `cwndReduced` entry must come before the next non-SYN
/// segment with new data that is not a window probe (RFC 3168 section
/// 6.1.2's CWR rule, `cwrPending`).
///
/// ECN agreed; A's first 100 octets go with the window open (ECT(0),
/// `tx_tos`). B acknowledges them and closes its window; A's zero-window
/// probe goes on the persist timer and its retransmission timer then
/// expires (SND.WND = 0, the probe outstanding): the native treats the
/// probe timeout as no congestion signal (no cwnd cut, `cwr_owed` stays
/// false, so no `cwndReduced`). B opens its window and A's next new data
/// goes without CWR.
#[test]
fn zero_window_probe_expiry_owes_no_cwr_on_the_next_new_data() {
    let mut o = Opts::PLAIN;
    o.ecn = true;
    let (mut a, b) = pair(o, 717);
    let bseq = b.rows[0].incarnation.send.next;
    drop(b);
    let max = a.rows[0].incarnation.send.max;
    assert_eq!(a.rows[0].send(&[1; 100]).unwrap(), 100);
    assert_eq!(
        a.rows[0].tx_tos(max, 100, F_ACK | F_PSH) & 0x03,
        0x02,
        "ECT(0) on the first new data: ectEver"
    );
    let first = drain(&mut a, 10);
    assert_eq!(first.len(), 1);
    assert_eq!(text_len(&first[0]), 100);
    let end = a.rows[0].incarnation.send.max;
    b_ack_with(&mut a, bseq, end, &[], F_ACK, 0, 20);
    assert_eq!(a.rows[0].incarnation.send.window, 0);
    assert_eq!(a.rows[0].send(&[2; 100]).unwrap(), 100);
    assert!(drain(&mut a, 20).is_empty(), "the window is closed");
    let mut probed = false;
    for _ in 0..20 {
        let r = a.rows[0].incarnation;
        let next = r.timers.persist.min(r.timers.retransmit);
        assert_ne!(next, FAR);
        if drain(&mut a, next).iter().any(|s| text_len(s) == 1) {
            probed = true;
            break;
        }
    }
    assert!(probed, "a zero-window probe");
    let r = a.rows[0].incarnation;
    assert!(r.send.una < r.send.max, "the probe octet is outstanding");
    let due = r.timers.retransmit;
    assert_ne!(due, FAR);
    let _ = drain(&mut a, due);
    let r2 = a.rows[0].incarnation;
    assert!(
        r2.retrans.retransmissions > r.retrans.retransmissions,
        "a retransmission timer expiry (the .timerExpired)"
    );
    assert_eq!(r.send.window, 0);
    assert!(!r2.ecn.cwr_owed, "no CWR owed after the probe timeout");
    // B takes the probe octet and opens its window.
    let now = due + 5;
    let una = r2.send.una + 1;
    b_ack_with(&mut a, bseq, una, &[], F_ACK, u16::MAX, now);
    assert!(a.rows[0].incarnation.send.window > 0);
    let out = drain(&mut a, now);
    let pre_max = r2.send.max;
    let new = out
        .iter()
        .find(|s| text_len(s) > 0 && lift_seq(una, seq_of(s)) + text_len(s) as u64 > pre_max)
        .expect("new data once the window opens");
    assert_eq!(flags_of(new) & F_SYN, 0);
    assert_eq!(
        flags_of(new) & F_CWR,
        0,
        "no CWR: no cwndReduced since the expiry"
    );
}

/// `RowEmitMinimalStep.hstream_obl` / `EmitStreamOblResidual.lossRec7_ok`:
/// within one minimum RTT of a stream send made in a loss episode, at
/// most max(segments / 2, 1) stream sends with data, `segments` the
/// segments outstanding when the episode began.
///
/// SACK agreed, every RTT sample 40 ms. Seven segments P0..P6 out at T;
/// at T + 40 a duplicate ACK SACKs P1..P3 (P0 lost by RFC 6675): recovery,
/// P0 resent at T + 40. At T + 41 the ACK of P0's first transmission
/// arrives (SND.UNA to P6, below the recovery point, the rest SACKed):
/// it covers the resent P0, so the native's recovery round ends, and A
/// sends new data at T + 41, more segments in all than the budget within
/// one minimum RTT of the resend.
#[test]
fn spurious_resend_acked_early_lets_more_than_half_go_within_min_rtt() {
    let (mut a, bseq, t) = pair_delayed(1 << 20, 9191, 40);
    let mss = a.rows[0].incarnation.congestion.mss;
    let mut now = t + 10;
    // Grow cwnd to at least 7 segments, every ACK 40 ms after its segment.
    for _ in 0..20 {
        let r = a.rows[0].incarnation;
        if r.congestion.cwnd >= 7 * mss {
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
        assert_eq!(
            a.rows[0].incarnation.send.una,
            a.rows[0].incarnation.send.max
        );
        now += 1;
    }
    let r = a.rows[0].incarnation;
    assert!(r.congestion.cwnd >= 7 * mss, "cwnd {}", r.congestion.cwnd);
    // Seven segments out at T.
    let u = r.send.una;
    let p = |i: u64| u + i * mss;
    a.rows[0].send(&vec![2u8; 7 * mss as usize]).unwrap();
    let t0 = now;
    let out0 = drain(&mut a, t0);
    assert_eq!(out0.len(), 7, "seven segments");
    a.rows[0].send(&vec![3u8; 40 * mss as usize]).unwrap();
    // T + 40: a duplicate ACK SACKing P1..P3.
    now = t0 + 40;
    b_ack(&mut a, bseq, u, &[(p(1), p(4))], now);
    let out1 = drain(&mut a, now);
    let r1 = a.rows[0].incarnation;
    assert_eq!(r1.congestion.recovery, Recovery::Fast, "recovery entered");
    let recover = r1.congestion.recover;
    // T + 41: the ACK of P0's first transmission and P1..P5, P6 SACKed.
    now += 1;
    b_ack(&mut a, bseq, p(6), &[(p(6), p(7))], now);
    let r2 = a.rows[0].incarnation;
    let out2 = drain(&mut a, now);
    let r3 = a.rows[0].incarnation;
    let sends: Vec<(u64, usize)> = out1
        .iter()
        .chain(out2.iter())
        .map(|s| (lift_seq(u, seq_of(s)) - u, text_len(s)))
        .collect();
    let with_data = sends.iter().filter(|s| s.1 > 0).count();
    assert_eq!(
        r3.congestion.recovery,
        Recovery::Fast,
        "still in the episode"
    );
    assert!(
        r2.send.una < recover + 1,
        "SND.UNA below the recovery point"
    );
    assert!(
        with_data > 7 / 2,
        "{with_data} stream sends with data within 1 ms of the resend, budget {}",
        7 / 2
    );
}

/// A and B ESTABLISHED (SACK agreed, no Timestamps, Nagle off) with every
/// segment of the handshake taking `delay` ms: A's SYN at 1, B's <SYN,ACK>
/// at 1 + delay, A's ACK at 1 + 2 delay. Answers A, B's SND.NXT and the
/// time A's ACK reached B (B is dropped: the tests write B's segments).
fn pair_delayed(bytes: usize, seed: u32, delay: u64) -> (Host, u64, u64) {
    let mut a = made(bytes, seed);
    let mut b = made(bytes, seed.wrapping_mul(7).wrapping_add(900_000));
    b.listen(0, 80, Bound::Any).unwrap();
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
    let syn = drain(&mut a, 1);
    assert_eq!(syn.len(), 1);
    let _ = b.take(&A_TO_B, &syn[0], Syns::Taken, 1 + delay);
    let syn_ack = drain(&mut b, 1 + delay);
    assert_eq!(syn_ack.len(), 1);
    let _ = a.take(&B_TO_A, &syn_ack[0], Syns::Taken, 1 + 2 * delay);
    let ack = drain(&mut a, 1 + 2 * delay);
    assert_eq!(ack.len(), 1);
    let _ = b.take(&A_TO_B, &ack[0], Syns::Taken, 1 + 3 * delay);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    a.rows[0].set_nagle(false);
    let bseq = b.rows[0].incarnation.send.next;
    (a, bseq, 1 + 3 * delay)
}

/// `RowEmitMinimalStep.hstream_obl` / `EmitStreamOblResidual.cwndRed_new_tim`
/// on an expiry with nothing on the wire: ECN agreed, A's first 100 octets
/// go with ECT(0) and are acknowledged. A's next text is prepared at 200
/// and the layer below defers it (`.lowerDeferred`): SND.UNA = SND.MAX,
/// the retransmission timer runs for the waiting first segment and
/// expires (the `.timerExpired`): no cwnd cut, no CWR owed. The link comes
/// up and the text goes as new data without CWR.
#[test]
fn deferred_first_send_expiry_owes_no_cwr_on_the_new_data() {
    let mut o = Opts::PLAIN;
    o.ecn = true;
    let (mut a, b) = pair(o, 919);
    let bseq = b.rows[0].incarnation.send.next;
    drop(b);
    let max = a.rows[0].incarnation.send.max;
    assert_eq!(a.rows[0].send(&[1; 100]).unwrap(), 100);
    assert_eq!(
        a.rows[0].tx_tos(max, 100, F_ACK | F_PSH) & 0x03,
        0x02,
        "ECT(0) on the first new data: ectEver"
    );
    assert_eq!(drain(&mut a, 10).len(), 1);
    let end = a.rows[0].incarnation.send.max;
    b_ack_with(&mut a, bseq, end, &[], F_ACK, u16::MAX, 20);
    let r = a.rows[0].incarnation;
    assert_eq!(r.send.una, r.send.max);
    assert!(!r.ecn.cwr_owed);
    assert_eq!(a.rows[0].send(&[2; 100]).unwrap(), 100);
    a.prepare(200).expect("the text is offered");
    a.deferred(200);
    let r = a.rows[0].incarnation;
    assert_eq!(r.send.una, r.send.max, "nothing on the wire");
    let due = r.timers.retransmit;
    assert_ne!(due, FAR, "the timer runs for the waiting segment");
    let cwnd = r.congestion.cwnd;
    a.tick(due);
    let r2 = a.rows[0].incarnation;
    assert!(
        r2.retrans.retransmissions > r.retrans.retransmissions,
        "a retransmission timer expiry (the .timerExpired)"
    );
    assert_eq!(r2.state, State::Established);
    assert_eq!(r2.congestion.cwnd, cwnd, "no cut");
    assert!(!r2.ecn.cwr_owed, "no CWR owed");
    a.unblocked();
    let out = drain(&mut a, due + 1);
    let new = out.iter().find(|s| text_len(s) > 0).expect("the text goes");
    assert_eq!(lift_seq(r2.send.una, seq_of(new)), r2.send.max, "new data");
    assert_eq!(flags_of(new) & F_SYN, 0);
    assert_eq!(
        flags_of(new) & F_CWR,
        0,
        "no CWR: no cwndReduced since the expiry"
    );
}

/// `cwndRed_new_tim` on a closed window with text outstanding (the class
/// ruled 18:49 a loss signal, native fix pending): ECN agreed, A sends 300
/// octets with ECT(0); B acknowledges none and closes its window; A's
/// retransmission timer expires with 300 octets outstanding and SND.WND =
/// 0: no cut and no CWR owed (the zero-window branch). B then acknowledges
/// everything and opens its window; A's next new data goes without CWR.
#[test]
fn closed_window_expiry_with_text_outstanding_owes_no_cwr() {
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
        "ECT(0) on the first new data: ectEver"
    );
    assert_eq!(drain(&mut a, 10).len(), 1);
    b_ack_with(&mut a, bseq, una, &[], F_ACK, 0, 20);
    let r = a.rows[0].incarnation;
    assert_eq!(r.send.window, 0, "the window is closed");
    assert_eq!(r.send.max - r.send.una, 300, "300 octets outstanding");
    let mut found = None;
    for _ in 0..20 {
        let r = a.rows[0].incarnation;
        let due = r.timers.retransmit.min(r.timers.persist);
        assert_ne!(due, FAR);
        let _ = drain(&mut a, due);
        let r2 = a.rows[0].incarnation;
        if r2.retrans.retransmissions > r.retrans.retransmissions {
            assert_eq!(r.send.window, 0);
            assert_eq!(r.send.max - r.send.una, 300);
            found = Some((due, r2));
            break;
        }
    }
    let (due, r2) = found.expect("a retransmission timer expiry");
    assert_eq!(r2.state, State::Established);
    assert!(!r2.ecn.cwr_owed, "no CWR owed after the expiry");
    // B acknowledges the 300 octets and opens its window.
    let end = r2.send.max;
    b_ack_with(&mut a, bseq, end, &[], F_ACK, u16::MAX, due + 5);
    assert_eq!(a.rows[0].send(&[2; 100]).unwrap(), 100);
    let out = drain(&mut a, due + 5);
    let new = out
        .iter()
        .find(|s| text_len(s) > 0 && lift_seq(end, seq_of(s)) >= end)
        .expect("new data once the window opens");
    assert_eq!(flags_of(new) & F_SYN, 0);
    assert_eq!(
        flags_of(new) & F_CWR,
        0,
        "no CWR: no cwndReduced since the expiry"
    );
}

/// `EmitTouchedResidual.cong_sync`, `rowCongestionHistory`'s
/// `rowAvoidanceHistory` (TcpLayerTopInv), once the stream passes 2^32
/// octets (CLAUDE-row-emit-4, board 20:10; ruled 20:09:38: restate).
///
/// Reno, no SACK. An early fast-retransmit episode ends (cwnd = ssthresh:
/// congestion avoidance). A sends text at lifted `S0` (send `i0`), and the
/// ACKs after it grow cwnd in congestion avoidance (congestion records
/// after `i0` with growth, no loss). Then 2^32 further octets go with no
/// loss. The emit whose new text covers `y = S0 + 2^32` has the same
/// 32-bit position as `i0`'s first octet (`UInt32.ofNat y`), before it
/// SND.MAX <= y and after it y < SND.MAX: send `i0` occupies `ofNat y`, so
/// the history needs no avoidance growth since `i0`, but cwnd grew.
/// Streamed through a 1 MiB send buffer; about 4 GiB of segments are built.
#[test]
#[ignore = "streams 2^32 octets: run with --release --ignored"]
fn avoidance_growth_before_a_send_whose_position_wraps() {
    let mut o = Opts::PLAIN;
    o.sack = false;
    o.bytes = 1 << 20;
    let (mut a, b) = pair(o, 4343);
    let bseq = b.rows[0].incarnation.send.next;
    drop(b);
    let mss = a.rows[0].incarnation.congestion.mss;
    let mut now = 10;
    // Slow start to 8 segments, every segment acknowledged.
    for _ in 0..50 {
        let r = a.rows[0].incarnation;
        if r.congestion.cwnd >= 8 * mss {
            break;
        }
        let k = (r.congestion.cwnd / mss) as usize;
        a.rows[0].send(&vec![1u8; k * mss as usize]).unwrap();
        let _ = drain(&mut a, now);
        let max = a.rows[0].incarnation.send.max;
        let mut at = a.rows[0].incarnation.send.una;
        now += 1;
        while at < max {
            at = (at + mss).min(max);
            b_ack(&mut a, bseq, at, &[], now);
            let _ = drain(&mut a, now);
        }
    }
    assert!(a.rows[0].incarnation.congestion.cwnd >= 8 * mss);
    // The early episode: P0 lost, three duplicate ACKs, the fast
    // retransmit, then the ACK of everything.
    let u = a.rows[0].incarnation.send.una;
    a.rows[0].send(&vec![2u8; 6 * mss as usize]).unwrap();
    now += 1;
    let out = drain(&mut a, now);
    assert!(out.len() >= 5, "{} segments", out.len());
    for _ in 0..3 {
        now += 1;
        b_ack(&mut a, bseq, u, &[], now);
        let _ = drain(&mut a, now);
    }
    assert_eq!(
        a.rows[0].incarnation.congestion.recovery,
        Recovery::Fast,
        "fast retransmit"
    );
    now += 1;
    let max = a.rows[0].incarnation.send.max;
    b_ack(&mut a, bseq, max, &[], now);
    let _ = drain(&mut a, now);
    let r = a.rows[0].incarnation;
    assert_eq!(r.send.una, r.send.max);
    assert_ne!(r.congestion.recovery, Recovery::Fast, "the episode ended");
    assert!(r.congestion.cwnd <= r.congestion.ssthresh.max(mss) + mss);
    let ssthresh = r.congestion.ssthresh;
    // Send i0 at S0.
    let s0 = r.send.max;
    let cwnd0 = r.congestion.cwnd;
    a.rows[0].send(&vec![3u8; mss as usize]).unwrap();
    now += 1;
    let first = drain(&mut a, now);
    assert_eq!(first.len(), 1);
    assert_eq!(lift_seq(s0, seq_of(&first[0])), s0, "send i0 at S0");
    // Pump 2^32 octets and a little more, one cumulative ACK per round,
    // the window open, no loss.
    let y = s0 + (1u64 << 32);
    let chunk = vec![4u8; 1 << 20];
    let mut out = vec![0u8; 70000];
    let mut covering = None;
    let mut grew = false;
    while covering.is_none() {
        let room = a.rows[0].send_buffer.capacity() - a.rows[0].send_buffer.len;
        if room > 0 {
            a.rows[0].send(&chunk[..room]).unwrap();
        }
        while let Some((n, _)) = a.pull(&mut out, now) {
            let pre = a.rows[0].incarnation;
            let seg = &out[..n];
            let at = lift_seq(pre.send.una, seq_of(seg));
            let len = text_len(seg) as u64;
            if covering.is_none() && len > 0 && at <= y && y < at + len {
                covering = Some((at, wire(at), seg.to_vec()));
            }
        }
        let r = a.rows[0].incarnation;
        assert_ne!(r.congestion.recovery, Recovery::Fast, "no loss");
        assert_eq!(r.retrans.retransmissions, 0, "no timeout");
        now += 1;
        b_ack(&mut a, bseq, r.send.max, &[], now);
        let r2 = a.rows[0].incarnation;
        if r2.congestion.cwnd > cwnd0
            && r2.congestion.cwnd > r2.congestion.ssthresh.min(r.congestion.cwnd)
        {
            grew = true;
        }
        assert_eq!(r2.congestion.ssthresh, ssthresh, "no loss: ssthresh kept");
    }
    let (at, pos, _seg) = covering.unwrap();
    assert!(at <= y);
    assert_eq!(wire(y), wire(s0), "y names i0's 32-bit position");
    assert_eq!(
        (y - at) as u32,
        wire(y).wrapping_sub(pos),
        "the covering emit holds y"
    );
    let r = a.rows[0].incarnation;
    assert!(grew, "cwnd grew in congestion avoidance after i0");
    assert!(
        r.congestion.cwnd >= cwnd0 + mss,
        "growth since i0 at least one SMSS: {} -> {}",
        cwnd0,
        r.congestion.cwnd
    );
    assert!(r.congestion.cwnd >= ssthresh, "congestion avoidance");
}
