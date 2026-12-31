//! After a timeout or fast retransmission resends earlier segments, the ACK
//! of a later segment that was sent once still measures the round trip.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;
use common::*;
use fictionet_layer_tcp::{Bound, Syns, addresses_of, flight_runs_for};

fn ack(a: &mut Host, b: &Host, n: u64, now: u64) {
    ack_win(a, b, n, u16::MAX, now);
}

fn ack_win(a: &mut Host, b: &Host, n: u64, win: u16, now: u64) {
    let s = pure_ack(&B_TO_A, b, n, win, F_ACK);
    let _ = a.take(&B_TO_A, &s, Syns::Taken, 0, now, 0);
}

/// One full segment at 100 ms, one at 110; the timer resends the first when
/// `lost`; each is then acknowledged. The smoothed round trip after both.
fn smoothed_two(lost: bool) -> (Option<u64>, u128) {
    let (mut a, b) = pair(Opts::PLAIN, 616);
    let una = a.rows[0].incarnation.send.una;
    row_send(&mut a, 0, &[1; 1460]).unwrap();
    assert_eq!(drain(&mut a, 100).len(), 1);
    row_send(&mut a, 0, &[2; 1460]).unwrap();
    assert_eq!(drain(&mut a, 110).len(), 1);
    let mut t = 300;
    if lost {
        t = a.rows[0].incarnation.timers.retransmit;
        let again = drain(&mut a, t);
        assert_eq!(again.len(), 1);
        assert_eq!(
            text_len(&again[0]),
            1460,
            "only the first segment goes again"
        );
    }
    ack(&mut a, &b, una + 1460, t + 20);
    ack(&mut a, &b, una + 2920, t + 30);
    let s = snap(&a);
    (s.srtt, s.rto)
}

#[test]
fn nothing_lost_measures() {
    assert!(smoothed_two(false).0 > Some(0));
}

#[test]
fn two_segments_second_sent_once_measures_after_timeout() {
    let (srtt, rto) = smoothed_two(true);
    assert!(
        srtt > Some(0),
        "no measurement: srtt {srtt:?}, RTO {rto} ms"
    );
}

/// Four full segments go at 100, 110, 120, 130 ms (after opening cwnd past
/// four segments). A timeout resends the first, then advancing ACKs and
/// timeouts resend the second and third; the fourth was sent once and its
/// ACK must still produce the exact round-trip measurement from 130 ms.
#[test]
fn four_segments_fourth_sent_once_measures_after_three_resent() {
    let (mut a, b) = pair(Opts::PLAIN, 617);
    let init_una = a.rows[0].incarnation.send.una;
    for k in 0..3u64 {
        row_send(&mut a, 0, &[0; 1460]).unwrap();
        let sent = drain(&mut a, 50 + k);
        assert_eq!(sent.len(), 1);
        ack(&mut a, &b, init_una + (k + 1) * 1460, 50 + k + 1);
    }
    let base = a.rows[0].incarnation.send.una;
    for k in 0..4u64 {
        row_send(&mut a, 0, &[(k as u8) + 1; 1460]).unwrap();
        let sent = drain(&mut a, 100 + k * 10);
        assert_eq!(sent.len(), 1, "segment {} goes once", k + 1);
    }
    let mut t = 130u64;
    for m in 0..3u64 {
        t = a.rows[0].incarnation.timers.retransmit;
        let again = drain(&mut a, t);
        assert_eq!(again.len(), 1, "segment {} resent on timeout", m + 1);
        assert_eq!(text_len(&again[0]), 1460);
        ack(&mut a, &b, base + (m + 1) * 1460, t + 20);
    }
    let before = a.rows[0].incarnation.rtt.smoothed_rtt();
    let ack4_time = t + 30;
    ack(&mut a, &b, base + 4 * 1460, ack4_time);
    let after = a.rows[0].incarnation.rtt.smoothed_rtt();
    assert_ne!(
        after, before,
        "fourth segment sent once at 130 ms gave no measurement at {ack4_time} ms (srtt stayed {after:?})"
    );
}

/// A partial retransmission of the first segment (peer advertises a 700-octet
/// window) taints the whole first segment: acknowledging its first 700 octets
/// and then its remaining 760 octets must NOT measure from the tainted segment,
/// while acknowledging the untouched second segment MUST measure from 110 ms.
#[test]
fn partial_retransmit_taints_whole_segment_and_later_clean_segment_measures() {
    let (mut a, b) = pair(Opts::PLAIN, 618);
    let una = a.rows[0].incarnation.send.una;
    row_send(&mut a, 0, &[1; 1460]).unwrap();
    assert_eq!(drain(&mut a, 100).len(), 1);
    row_send(&mut a, 0, &[2; 1460]).unwrap();
    assert_eq!(drain(&mut a, 110).len(), 1);

    let shift = a.rows[0].incarnation.agreed.send_shift;
    let raw_win = (700u64 >> shift) as u16;
    let expected = (u64::from(raw_win) << shift) as usize;
    ack_win(&mut a, &b, una, raw_win, 120);
    let t = a.rows[0].incarnation.timers.retransmit;
    let again = drain(&mut a, t);
    assert_eq!(again.len(), 1);
    assert_eq!(
        text_len(&again[0]),
        expected,
        "timeout retransmits only the partial prefix of segment 1"
    );

    ack_win(&mut a, &b, una + expected as u64, u16::MAX, t + 20);
    let srtt_after_prefix = a.rows[0].incarnation.rtt.smoothed_rtt();

    ack_win(&mut a, &b, una + 1460, u16::MAX, t + 30);
    let srtt_after_1460 = a.rows[0].incarnation.rtt.smoothed_rtt();
    assert_eq!(
        srtt_after_1460, srtt_after_prefix,
        "tainted suffix of partially retransmitted segment 1 must not measure"
    );

    ack_win(&mut a, &b, una + 2920, u16::MAX, t + 40);
    let srtt_after_2920 = a.rows[0].incarnation.rtt.smoothed_rtt();
    assert!(
        srtt_after_2920 > srtt_after_1460,
        "clean segment 2 must measure after tainted segment 1: before {srtt_after_1460:?}, after {srtt_after_2920:?}"
    );
}

/// Four segments go at 100, 110, 120, 130 ms; three duplicate ACKs trigger a
/// fast retransmission of segment 1 alone. Acknowledging segment 1 gives no
/// measurement, and then acknowledging segment 2 (sent once at 110 ms) must
/// measure the round trip.
#[test]
fn segment_sent_once_measures_after_fast_retransmit() {
    let (mut a, b) = pair(
        Opts {
            sack: false,
            ..Opts::PLAIN
        },
        619,
    );
    let init_una = a.rows[0].incarnation.send.una;
    for k in 0..3u64 {
        row_send(&mut a, 0, &[0; 1460]).unwrap();
        assert_eq!(drain(&mut a, 50 + k).len(), 1);
        ack(&mut a, &b, init_una + (k + 1) * 1460, 50 + k + 1);
    }
    let base = a.rows[0].incarnation.send.una;
    for k in 0..4u64 {
        row_send(&mut a, 0, &[(k as u8) + 1; 1460]).unwrap();
        assert_eq!(drain(&mut a, 100 + k * 10).len(), 1);
    }
    for d in 0..3u64 {
        ack(&mut a, &b, base, 140 + d);
    }
    let resent = drain(&mut a, 145);
    assert_eq!(resent.len(), 1, "fast retransmit resends segment 1");
    assert_eq!(text_len(&resent[0]), 1460);

    let before = a.rows[0].incarnation.rtt.smoothed_rtt();
    ack(&mut a, &b, base + 1460, 180);
    assert_eq!(
        a.rows[0].incarnation.rtt.smoothed_rtt(),
        before,
        "ACK of fast-retransmitted segment 1 must not measure"
    );

    ack(&mut a, &b, base + 2920, 200);
    let after = a.rows[0].incarnation.rtt.smoothed_rtt();
    assert_ne!(
        after, before,
        "clean segment 2 after fast retransmit gave no measurement (srtt stayed {after:?})"
    );
}

/// A combined ACK covering a retransmitted segment and a later clean segment
/// takes no own-clock measurement, and preserves the send times of segments
/// still in flight so the next clean ACK measures.
#[test]
fn combined_ack_skips_sample_and_later_clean_ack_measures() {
    let (mut a, b) = pair(Opts::PLAIN, 620);
    let init_una = a.rows[0].incarnation.send.una;
    for k in 0..2u64 {
        row_send(&mut a, 0, &[0; 1460]).unwrap();
        assert_eq!(drain(&mut a, 50 + k).len(), 1);
        ack(&mut a, &b, init_una + (k + 1) * 1460, 50 + k + 1);
    }
    let base = a.rows[0].incarnation.send.una;
    for k in 0..3u64 {
        row_send(&mut a, 0, &[(k as u8) + 1; 1460]).unwrap();
        assert_eq!(drain(&mut a, 100 + k * 10).len(), 1);
    }
    let t = a.rows[0].incarnation.timers.retransmit;
    let again = drain(&mut a, t);
    assert_eq!(again.len(), 1);
    assert_eq!(text_len(&again[0]), 1460);

    let before = a.rows[0].incarnation.rtt.smoothed_rtt();
    ack(&mut a, &b, base + 2 * 1460, t + 20);
    assert_eq!(
        a.rows[0].incarnation.rtt.smoothed_rtt(),
        before,
        "combined ACK covering retransmitted data must not take an own-clock sample"
    );

    ack(&mut a, &b, base + 3 * 1460, t + 40);
    let after = a.rows[0].incarnation.rtt.smoothed_rtt();
    assert_ne!(
        after, before,
        "segment 3 must still measure after a combined ACK skipped sampling"
    );
}

/// Tiny segments (below the minimum path-MTU repair size) still record their
/// send time so a later tiny segment sent once measures after a timeout.
#[test]
fn small_segments_record_send_time_after_timeout() {
    let (mut a, b) = pair(Opts::PLAIN, 621);
    let una = a.rows[0].incarnation.send.una;
    row_send(&mut a, 0, &[1; 1460]).unwrap();
    assert_eq!(drain(&mut a, 100).len(), 1);
    row_send(&mut a, 0, &[2; 8]).unwrap();
    assert_eq!(drain(&mut a, 110).len(), 1);

    let t = a.rows[0].incarnation.timers.retransmit;
    let again = drain(&mut a, t);
    assert_eq!(again.len(), 1);
    assert_eq!(text_len(&again[0]), 1460, "only segment 1 goes again");

    ack(&mut a, &b, una + 1460, t + 20);
    let before = a.rows[0].incarnation.rtt.smoothed_rtt();
    ack(&mut a, &b, una + 1468, t + 40);
    let after = a.rows[0].incarnation.rtt.smoothed_rtt();
    assert!(
        after > before,
        "8-octet segment sent once at 110 ms must measure: before {before:?}, after {after:?}"
    );
}

/// A full segment at the minimum IPv4 MTU (28 octets) followed by one 1-octet
/// segment in a 29-octet send buffer (places for 3 packets): after the timer resends
/// the full segment, acknowledging it and then the 1-octet segment measures.
#[test]
fn enough_places_measure_the_one_small_segment() {
    const FULL: usize = 28;
    let bytes = FULL + 1;
    assert_eq!(flight_runs_for(bytes), 2 * 3);
    let (mut a, mut b) = (made(bytes, 616), made(bytes, 700));
    a.set_device_mtu(68);
    b.set_device_mtu(68);
    b.listen(0, 80, Bound::Any).unwrap();
    let (local_address, remote_address) = addresses_of(&A_TO_B);
    let _ = a.host_call(
        1,
        fictionet_interface_streams::tcp::TcpHostCall::OpenActive {
            row: 0,
            local_address,
            local_port: 10000,
            remote_address,
            remote_port: 80,
        },
    );
    a.rows[0].set_nagle(false);
    settle(&mut a, &mut b, 1);
    for at in [2, 3] {
        row_send(&mut a, 0, &[9]).unwrap();
        settle(&mut a, &mut b, at);
        let n = b.rows[0].recv_buffer.len;
        b.rows[0].consume(n);
        let s = pure_ack(
            &B_TO_A,
            &b,
            a.rows[0].incarnation.send.una,
            bytes as u16,
            F_ACK,
        );
        let _ = a.take(&B_TO_A, &s, Syns::Taken, 0, at, 0);
    }
    assert_eq!(
        a.rows[0].incarnation.send.una,
        a.rows[0].incarnation.send.max
    );
    let una = a.rows[0].incarnation.send.una;
    row_send(&mut a, 0, &[1; FULL]).unwrap();
    let sent = drain(&mut a, 100);
    assert_eq!(sent.len(), 1);
    assert_eq!(text_len(&sent[0]), FULL);
    row_send(&mut a, 0, &[2]).unwrap();
    let sent = drain(&mut a, 110);
    assert_eq!(sent.len(), 1, "a small segment goes at once");
    assert_eq!(text_len(&sent[0]), 1);

    let expiry = a.rows[0].incarnation.timers.retransmit;
    let again = drain(&mut a, expiry);
    assert_eq!(again.len(), 1);
    assert_eq!(text_len(&again[0]), FULL, "only the full one goes again");
    let mut measured = [None; 2];
    for (turn, (upto, at)) in [(0u64, expiry + 100), (1u64, expiry + 101)]
        .into_iter()
        .enumerate()
    {
        let ack_seq = una + FULL as u64 + upto;
        let s = pure_ack(&B_TO_A, &b, ack_seq, bytes as u16, F_ACK);
        let _ = a.take(&B_TO_A, &s, Syns::Taken, 0, at, 0);
        assert_eq!(a.rows[0].incarnation.send.una, ack_seq);
        measured[turn] = snap(&a).srtt;
    }
    assert_ne!(
        measured[0], measured[1],
        "the ACK of the small segment, which was sent once, gives a measurement"
    );
}
