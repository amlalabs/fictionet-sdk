//! Witness for `RowEmitMinimalStep.hstream_obl` /
//! `EmitStreamOblResidual.recovery_round_ok` (`RecoveryRoundOk`,
//! `recoveryRoundBound`): with SACK and Timestamps, a round of the spec
//! that starts at a send filling a hole above SND.UNA stays open for one
//! smoothed RTT as it stood before that send, while the native round
//! (`ep_round_check`, timed branch) ends one smoothed RTT as it stands at
//! the ACK, after the last send of the round. An ACK below that send with a
//! fresh TSecr shrinks SRTT in between. The native round keeps the end each
//! send set (`ep_round_until`, its time plus the SRTT then), so it does not
//! end first and the spec round stays within `max(segments / 2, 1)`.
//!
//! The same holds for `EmitStreamOblResidual.lossRec7_ok`: every RTT sample
//! before `i'` is 100 ms (`minRttSample` = 100), and no more than
//! `max(segments / 2, 1)` of the episode's stream sends go in
//! `[t(i'), t(i') + 100)`.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;
use crate::common::Opens;

use common::*;
use fictionet_layer_tcp::{Bound, Ends, Recovery, State, Syns, lift_seq, wire};
use fictionet_proto_tcp::segment::{self, Outgoing, SackBlock, Summary, Timestamps};

/// The Timestamps option of `seg`: (TSval, TSecr).
fn ts_of(seg: &[u8]) -> (u32, u32) {
    let end = header_len(seg);
    let mut i = 20;
    while i < end {
        match seg[i] {
            0 => break,
            1 => i += 1,
            8 => return (word(seg, i + 2), word(seg, i + 6)),
            _ => i += seg[i + 1] as usize,
        }
    }
    panic!("no Timestamps option");
}

/// B's ACK to A with Timestamps (`tsval`, `tsecr`) and SACK blocks (lifted).
fn b_ack_ts(
    a: &mut Host,
    seq: u64,
    ack: u64,
    sack: &[(u64, u64)],
    tsval: u32,
    tsecr: u32,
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
    options.timestamps = Some(Timestamps {
        value: tsval,
        echo: tsecr,
    });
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
    let _ = a.take(&B_TO_A, &buf, Syns::Taken, 0, now, 0);
}

/// SACK and Timestamps agreed, every handshake segment `delay` ms: A's SYN
/// at 1, B's <SYN,ACK> at 1 + delay (A's first RTT sample, 2 delay). Answers
/// A, B's SND.NXT, B's last TSval and the time A's ACK reached B.
fn pair_ts(delay: u64) -> (Host, u64, u32, u64) {
    let mut a = made(65536, 4242);
    let mut b = made(65536, 4242u32.wrapping_mul(7).wrapping_add(900_000));
    b.listen(0, 80, Bound::Any).unwrap();
    b.rows[0].set_timestamps(true);
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
    a.rows[0].set_timestamps(true);
    let syn = drain(&mut a, 1);
    assert_eq!(syn.len(), 1);
    let _ = b.take(&A_TO_B, &syn[0], Syns::Taken, 0, 1 + delay, 0);
    let syn_ack = drain(&mut b, 1 + delay);
    assert_eq!(syn_ack.len(), 1);
    let (b_ts, _) = ts_of(&syn_ack[0]);
    let _ = a.take(&B_TO_A, &syn_ack[0], Syns::Taken, 0, 1 + 2 * delay, 0);
    let ack = drain(&mut a, 1 + 2 * delay);
    assert_eq!(ack.len(), 1);
    let _ = b.take(&A_TO_B, &ack[0], Syns::Taken, 0, 1 + 3 * delay, 0);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    a.rows[0].set_nagle(false);
    let bseq = b.rows[0].incarnation.send.next;
    (a, bseq, b_ts, 1 + 3 * delay)
}

/// A's SRTT starts at 100 ms (the handshake). Eight 200-octet segments
/// S0..S7 go at 200; B SACKs S1, S3, S5, S7 at 300 (S0 and S2 lost, the
/// recovery budget `max(8 / 2, 1)` = 4): A resends S0 (`i`) and S2 (`i'`,
/// a hole above SND.UNA) and sends two new segments, spending the budget.
/// At 301 B's ACK of S0 and S1 (SND.UNA to S2, below `i'`) echoes A's
/// latest TSval: a 1 ms sample, SRTT shrinks below 100. It covers no send
/// from `i'` on. At 300 + SRTT (< 400) a duplicate ACK with the same blocks
/// arrives: the round stays open, since its sends set its end one SRTT as
/// it stood then (100) after them, and A sends nothing more. The spec round
/// from `i'` (roundTrip = SRTT before `i'` = 100) is still open (no ACK
/// covers a send from `i'` on, no received segment at or past 400), and
/// counts at most 4 of the episode's sends. At 400 the next duplicate ACK
/// ends the round.
#[test]
fn srtt_shrunk_below_a_hole_fill_ends_the_native_round_inside_the_spec_round() {
    let (mut a, bseq, b_ts0, _) = pair_ts(50);
    let b_ts = |now: u64| b_ts0.wrapping_add((now - 101) as u32);
    let mss = a.rows[0].incarnation.congestion.mss;
    // Grow cwnd past the initial window, every RTT sample 100 ms.
    let mut t = 200;
    for _ in 0..20 {
        let r = a.rows[0].incarnation;
        if r.congestion.cwnd >= 10 * mss {
            break;
        }
        let k = (r.congestion.cwnd / mss).max(1) as usize;
        row_send(&mut a, 0, &vec![1u8; k * mss as usize]).unwrap();
        let out = drain(&mut a, t);
        assert!(!out.is_empty());
        t += 100;
        let base = a.rows[0].incarnation.send.una;
        for p in &out {
            let end = lift_seq(base, seq_of(p)) + text_len(p) as u64;
            b_ack_ts(&mut a, bseq, end, &[], b_ts(t), ts_of(p).0, t);
            let _ = drain(&mut a, t);
        }
        assert_eq!(
            a.rows[0].incarnation.send.una,
            a.rows[0].incarnation.send.max
        );
        t += 1;
    }
    let r = a.rows[0].incarnation;
    assert!(r.congestion.cwnd >= 10 * mss, "cwnd {}", r.congestion.cwnd);
    let srtt0 = r.rtt.smoothed_rtt();
    assert_eq!(srtt0, Some(100), "every sample 100 ms");
    let u = a.rows[0].incarnation.send.una;
    let s = |k: u64| u + 200 * k;
    // Eight 200-octet segments at T.
    let t0 = t;
    let mut first = Vec::new();
    for _ in 0..8 {
        row_send(&mut a, 0, &[7u8; 200]).unwrap();
        first.extend(drain(&mut a, t));
    }
    assert_eq!(first.len(), 8);
    assert!(first.iter().all(|p| text_len(p) == 200));
    let mut a_ts = ts_of(first.last().unwrap()).0;
    // At T + 100: duplicate ACKs SACKing S1, S3, S5, S7.
    t = t0 + 100;
    let blocks: [&[(u64, u64)]; 4] = [
        &[(s(1), s(2))],
        &[(s(3), s(4)), (s(1), s(2))],
        &[(s(5), s(6)), (s(3), s(4)), (s(1), s(2))],
        &[(s(7), s(8)), (s(5), s(6)), (s(3), s(4))],
    ];
    // (time, offset from u, length) of every data send in the episode.
    let mut sends: Vec<(u64, u64, usize)> = Vec::new();
    for bl in blocks {
        b_ack_ts(&mut a, bseq, u, bl, b_ts(t), a_ts, t);
        for p in drain(&mut a, t) {
            a_ts = ts_of(&p).0;
            if text_len(&p) > 0 {
                sends.push((t, lift_seq(u, seq_of(&p)) - u, text_len(&p)));
            }
        }
    }
    let r = a.rows[0].incarnation;
    assert_eq!(r.congestion.recovery, Recovery::Fast, "recovery entered");
    let budget = r.send_cold.ep_seg_budget;
    assert_eq!(budget, 4, "max(8 / 2, 1)");
    // New data, 200 octets at a time, until the round's budget is spent.
    for _ in 0..8 {
        if a.rows[0].incarnation.send_cold.ep_seg_sent >= budget {
            break;
        }
        row_send(&mut a, 0, &[8u8; 200]).unwrap();
        for p in drain(&mut a, t) {
            a_ts = ts_of(&p).0;
            if text_len(&p) > 0 {
                sends.push((t, lift_seq(u, seq_of(&p)) - u, text_len(&p)));
            }
        }
    }
    eprintln!("round 1: {sends:?}");
    let r = a.rows[0].incarnation;
    assert_eq!(r.send_cold.ep_seg_sent, budget, "budget spent");
    // i' is the resend of S2.
    let ip = sends
        .iter()
        .position(|&(_, off, _)| off == 400)
        .expect("S2 resent");
    assert!(
        sends[..ip].iter().any(|&(_, off, _)| off == 0),
        "S0 resent before S2"
    );
    let i_prime_at = sends[ip].0;
    let srtt_before = srtt0.unwrap();
    // lossRec7_ok: minRttSample before i' is 100 too (every sample 100 ms).
    assert_eq!(a.rows[0].incarnation.min_rtt_sample, Some(100));
    let after_i_prime: Vec<u64> = sends[ip..].iter().map(|&(_, off, _)| off).collect();
    // At T + 101: SND.UNA to S2 (S0 and S1), the other blocks again, TSecr fresh.
    t = t0 + 101;
    let acked_to = s(2);
    let held: &[(u64, u64)] = &[(s(3), s(4)), (s(5), s(6)), (s(7), s(8))];
    b_ack_ts(&mut a, bseq, acked_to, held, b_ts(t), a_ts, t);
    let more = drain(&mut a, t);
    assert!(more.iter().all(|p| text_len(p) == 0), "budget still spent");
    let r = a.rows[0].incarnation;
    assert_eq!(r.send.una, acked_to);
    assert_eq!(
        r.congestion.recovery,
        Recovery::Fast,
        "still in the episode"
    );
    let srtt1 = r.rtt.smoothed_rtt().unwrap();
    assert!(srtt1 < srtt_before, "SRTT shrank: {srtt1}");
    // The ACK covers no send from i' on: SND.UNA stays at or below each
    // start, and no block holds one.
    for &off in &after_i_prime {
        let y = u + off;
        assert!(acked_to <= y);
        assert!(!held.iter().any(|&(l, rr)| l <= y && y < rr));
    }
    // At i' + SRTT (now below i' + SRTT before i'): a duplicate ACK.
    t = i_prime_at + srtt1.max(1);
    assert!(t < i_prime_at + srtt_before, "inside the spec round");
    b_ack_ts(&mut a, bseq, acked_to, held, b_ts(t), a_ts, t);
    let mut late: Vec<(u64, u64, usize)> = Vec::new();
    for p in drain(&mut a, t) {
        if text_len(&p) > 0 {
            late.push((t, lift_seq(u, seq_of(&p)) - u, text_len(&p)));
        }
    }
    for _ in 0..8 {
        row_send(&mut a, 0, &[9u8; 200]).unwrap();
        for p in drain(&mut a, t) {
            if text_len(&p) > 0 {
                late.push((t, lift_seq(u, seq_of(&p)) - u, text_len(&p)));
            }
        }
    }
    eprintln!("after the timed reset at {t}: {late:?}");
    let r = a.rows[0].incarnation;
    assert_eq!(
        r.congestion.recovery,
        Recovery::Fast,
        "still in the episode"
    );
    for &(_, off, _) in &late {
        let y = u + off;
        assert!(acked_to <= y);
        assert!(!held.iter().any(|&(l, rr)| l <= y && y < rr));
    }
    let count = after_i_prime.len() + late.len();
    assert!(
        count as u64 <= budget,
        "{count} episode sends in the spec round from S2's resend, budget {budget}"
    );
    assert!(
        late.is_empty(),
        "the round outlasts the shrunk SRTT: {late:?}"
    );
    // One SRTT as it stood at the round's sends after them, a duplicate ACK
    // ends the round and A sends again.
    t = i_prime_at + srtt_before;
    b_ack_ts(&mut a, bseq, acked_to, held, b_ts(t), a_ts, t);
    let mut next: Vec<u64> = Vec::new();
    for p in drain(&mut a, t) {
        if text_len(&p) > 0 {
            next.push(lift_seq(u, seq_of(&p)) - u);
        }
    }
    assert!(!next.is_empty(), "the round ends one SRTT after its sends");
}

/// `EmitStreamOblResidual.lossRec7_ok` with a SACK of new data: every RTT
/// sample is 100 ms (`minRttSample` = 100). Recovery as above spends the
/// budget of 4 at T + 100 (S0 and S2 resent, two new segments sent). At T + 101 a
/// duplicate ACK SACKs the round's last send, one millisecond after it
/// went. The round does not end before the minimum RTT observed at its sends
/// has passed (`ep_min_until`), so A sends nothing more inside
/// `[T + 100, T + 200)`; at T + 200 the same ACK ends the round.
#[test]
fn sack_of_new_data_inside_min_rtt_ends_the_native_round_inside_the_window() {
    let (mut a, bseq, b_ts0, _) = pair_ts(50);
    let b_ts = |now: u64| b_ts0.wrapping_add((now - 101) as u32);
    let mss = a.rows[0].incarnation.congestion.mss;
    let mut t = 200;
    for _ in 0..20 {
        let r = a.rows[0].incarnation;
        if r.congestion.cwnd >= 10 * mss {
            break;
        }
        let k = (r.congestion.cwnd / mss).max(1) as usize;
        row_send(&mut a, 0, &vec![1u8; k * mss as usize]).unwrap();
        let out = drain(&mut a, t);
        assert!(!out.is_empty());
        t += 100;
        let base = a.rows[0].incarnation.send.una;
        for p in &out {
            let end = lift_seq(base, seq_of(p)) + text_len(p) as u64;
            b_ack_ts(&mut a, bseq, end, &[], b_ts(t), ts_of(p).0, t);
            let _ = drain(&mut a, t);
        }
        t += 1;
    }
    assert_eq!(a.rows[0].incarnation.min_rtt_sample, Some(100));
    let u = a.rows[0].incarnation.send.una;
    let s = |k: u64| u + 200 * k;
    let t0 = t;
    for _ in 0..8 {
        row_send(&mut a, 0, &[7u8; 200]).unwrap();
        let _ = drain(&mut a, t);
    }
    let mut a_ts = 0;
    t = t0 + 100;
    let blocks: [&[(u64, u64)]; 4] = [
        &[(s(1), s(2))],
        &[(s(3), s(4)), (s(1), s(2))],
        &[(s(5), s(6)), (s(3), s(4)), (s(1), s(2))],
        &[(s(7), s(8)), (s(5), s(6)), (s(3), s(4))],
    ];
    let mut sends: Vec<(u64, u64)> = Vec::new();
    for bl in blocks {
        b_ack_ts(&mut a, bseq, u, bl, b_ts(t), a_ts, t);
        for p in drain(&mut a, t) {
            a_ts = ts_of(&p).0;
            if text_len(&p) > 0 {
                sends.push((t, lift_seq(u, seq_of(&p)) - u));
            }
        }
    }
    let budget = a.rows[0].incarnation.send_cold.ep_seg_budget;
    assert_eq!(budget, 4);
    for _ in 0..8 {
        if a.rows[0].incarnation.send_cold.ep_seg_sent >= budget {
            break;
        }
        row_send(&mut a, 0, &[8u8; 200]).unwrap();
        for p in drain(&mut a, t) {
            a_ts = ts_of(&p).0;
            if text_len(&p) > 0 {
                sends.push((t, lift_seq(u, seq_of(&p)) - u));
            }
        }
    }
    eprintln!("round 1: {sends:?}");
    assert_eq!(a.rows[0].incarnation.send_cold.ep_seg_sent, budget);
    let (_, last) = *sends.last().unwrap();
    assert!(last >= 1600, "the round's last send is new data");
    // One millisecond later: a duplicate ACK whose first block holds it.
    t = t0 + 101;
    let held: &[(u64, u64)] = &[(u + last, u + last + 200), (s(7), s(8)), (s(5), s(6))];
    b_ack_ts(&mut a, bseq, u, held, b_ts(t), a_ts, t);
    for p in drain(&mut a, t) {
        if text_len(&p) > 0 {
            sends.push((t, lift_seq(u, seq_of(&p)) - u));
        }
    }
    for _ in 0..8 {
        row_send(&mut a, 0, &[9u8; 200]).unwrap();
        for p in drain(&mut a, t) {
            if text_len(&p) > 0 {
                sends.push((t, lift_seq(u, seq_of(&p)) - u));
            }
        }
    }
    eprintln!("all: {sends:?}");
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    let in_window = sends.iter().filter(|&&(at, _)| at < t0 + 100 + 100).count();
    assert!(
        in_window as u64 <= budget,
        "{in_window} episode sends in [T + 100, T + 200), budget {budget}"
    );
    // At T + 200 the same ACK ends the round and A sends again.
    t = t0 + 200;
    b_ack_ts(&mut a, bseq, u, held, b_ts(t), a_ts, t);
    let mut next = 0;
    for p in drain(&mut a, t) {
        if text_len(&p) > 0 {
            next += 1;
        }
    }
    assert!(next > 0, "the round ends one minimum RTT after its sends");
}

/// `ep_min_until` and `ep_round_until` are running maxima, never cleared. A
/// loss episode that ends while they still lie ahead leaves them stale; a
/// new loss right after still enters recovery and resends at once.
#[test]
fn a_new_episode_after_one_with_a_stale_round_end_resends_at_once() {
    let (mut a, bseq, b_ts0, _) = pair_ts(50);
    let b_ts = |now: u64| b_ts0.wrapping_add((now - 101) as u32);
    let mss = a.rows[0].incarnation.congestion.mss;
    let mut t = 200;
    for _ in 0..20 {
        let r = a.rows[0].incarnation;
        if r.congestion.cwnd >= 10 * mss {
            break;
        }
        let k = (r.congestion.cwnd / mss).max(1) as usize;
        row_send(&mut a, 0, &vec![1u8; k * mss as usize]).unwrap();
        let out = drain(&mut a, t);
        t += 100;
        let base = a.rows[0].incarnation.send.una;
        for p in &out {
            let end = lift_seq(base, seq_of(p)) + text_len(p) as u64;
            b_ack_ts(&mut a, bseq, end, &[], b_ts(t), ts_of(p).0, t);
            let _ = drain(&mut a, t);
        }
        t += 1;
    }
    // First episode: eight segments, S0 lost, SACKs of S1..S4 at T + 100.
    let u = a.rows[0].incarnation.send.una;
    let s = |k: u64| u + 200 * k;
    let t0 = t;
    for _ in 0..8 {
        row_send(&mut a, 0, &[7u8; 200]).unwrap();
        let _ = drain(&mut a, t);
    }
    t = t0 + 100;
    let mut a_ts = 0;
    for k in 1..=4u64 {
        b_ack_ts(&mut a, bseq, u, &[(s(1), s(k + 1))], b_ts(t), a_ts, t);
        for p in drain(&mut a, t) {
            a_ts = ts_of(&p).0;
        }
    }
    let r = a.rows[0].incarnation;
    assert_eq!(r.congestion.recovery, Recovery::Fast, "first episode");
    assert!(
        r.send_cold.ep_seg_sent > 0,
        "the first episode sent its repair"
    );
    let stale = r.send_cold.ep_round_until;
    // One millisecond later everything is acknowledged: the episode ends
    // with its round end still ahead.
    t += 1;
    let all = a.rows[0].incarnation.send.max;
    b_ack_ts(&mut a, bseq, all, &[], b_ts(t), a_ts, t);
    for p in drain(&mut a, t) {
        a_ts = ts_of(&p).0;
    }
    assert_ne!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    assert!(stale > t, "round end {stale} still ahead at {t}");
    // One more segment, acknowledged, takes SND.UNA past the first
    // episode's `recover` (RFC 6582 section 3.2 step 2).
    row_send(&mut a, 0, &[6u8; 200]).unwrap();
    for p in drain(&mut a, t) {
        a_ts = ts_of(&p).0;
    }
    t += 1;
    let all = a.rows[0].incarnation.send.max;
    b_ack_ts(&mut a, bseq, all, &[], b_ts(t), a_ts, t);
    for p in drain(&mut a, t) {
        a_ts = ts_of(&p).0;
    }
    // A second flight right away, its first segment lost.
    let u2 = a.rows[0].incarnation.send.una;
    let s2 = |k: u64| u2 + 200 * k;
    for _ in 0..8 {
        row_send(&mut a, 0, &[8u8; 200]).unwrap();
        for p in drain(&mut a, t) {
            a_ts = ts_of(&p).0;
        }
    }
    t += 1;
    let mut resent = Vec::new();
    for k in 1..=4u64 {
        b_ack_ts(&mut a, bseq, u2, &[(s2(1), s2(k + 1))], b_ts(t), a_ts, t);
        for p in drain(&mut a, t) {
            if text_len(&p) > 0 && lift_seq(u2, seq_of(&p)) == u2 {
                resent.push(t);
            }
        }
    }
    let r = a.rows[0].incarnation;
    assert_eq!(
        r.congestion.recovery,
        Recovery::Fast,
        "second episode entered"
    );
    assert!(
        stale > t,
        "the stale round end {stale} is still ahead at {t}"
    );
    assert_eq!(resent, vec![t], "the lost segment is resent at once");
}
