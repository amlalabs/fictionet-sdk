//! One window of data asks for one reduction, whether the network marked or
//! dropped its packets: "the TCP sender's congestion window should be reduced
//! only once in response to a series of dropped and/or CE packets from a
//! single window of data" (RFC 3168 section 6.1.2). CUBIC's `cwnd_prior` and
//! `W_max` are then of the window "just before _cwnd_ was reduced in the last
//! congestion event" (RFC 9438 sections 4.1.2 and 4.7).

use crate::common::{
    A_TO_B, B_TO_A, F_ECE, Host, Opts, drain, fix, pair, row_receive, row_send, row_set, text_len,
    with_flags,
};
use fictionet_interface_streams::tcp::TcpSetting;
use fictionet_layer_tcp::{Recovery, Syns};

/// Grows a sender's window, with CUBIC or Reno, fills it, and loses the first
/// segment: the sender, the peer's duplicate ACKs, and the octets in flight.
fn lost_one(sack: bool, cubic_a: bool) -> (Host, Vec<Vec<u8>>, u64) {
    let opts = Opts {
        cubic_a,
        ecn: true,
        sack,
        bytes: 262_144,
        ..Opts::PLAIN
    };
    let (mut a, mut b) = pair(opts, 5);
    let mut now = 10;
    while a.rows[0].incarnation.congestion.cwnd < 40_000 {
        let _ = row_send(&mut a, 0, &vec![1; 60_000]);
        for s in drain(&mut a, now) {
            let _ = b.take(&A_TO_B, &s, Syns::Taken, 0, now + 10, 0);
        }
        let ready = b.row_unread(0);
        row_receive(&mut b, 0, ready).expect("the octets are ready");
        now += 20;
        for s in drain(&mut b, now) {
            let _ = a.take(&B_TO_A, &s, Syns::Taken, 0, now, 0);
        }
    }
    let _ = row_send(&mut a, 0, &vec![2; 200_000]);
    let sent = drain(&mut a, now);
    let flight = sent.iter().map(|s| text_len(s) as u64).sum();
    let mut acks = Vec::new();
    for s in &sent[1..] {
        let _ = b.take(&A_TO_B, s, Syns::Taken, 0, now, 0);
        acks.append(&mut drain(&mut b, now));
    }
    (a, acks, flight)
}

/// Takes three duplicate ACKs, those in `marked` with ECN-Echo. With
/// `limited`, the sender sends what it may between them (RFC 3042).
fn three(sack: bool, marked: &[usize], limited: bool) {
    let (mut a, acks, flight) = lost_one(sack, true);
    take_three(&mut a, &acks, flight, sack, marked, limited);
}

/// As `three` with SACK, each ACK with a new window: not a duplicate as RFC
/// 5681 counts them, so the scoreboard alone finds the loss (RFC 6675).
fn three_by_sack(marked: &[usize]) {
    let (mut a, mut acks, flight) = lost_one(true, true);
    for (ack, less) in acks.iter_mut().zip(1..) {
        let window = u16::from_be_bytes([ack[14], ack[15]]) - less;
        ack[14..16].copy_from_slice(&window.to_be_bytes());
        fix(&B_TO_A, ack);
    }
    take_three(&mut a, &acks, flight, true, marked, false);
    let c = a.rows[0].incarnation.congestion;
    assert_eq!(c.cwnd, c.ssthresh, "marked {marked:?}");
}

fn take_three(
    a: &mut Host,
    acks: &[Vec<u8>],
    flight: u64,
    sack: bool,
    marked: &[usize],
    limited: bool,
) {
    let before = a.rows[0].incarnation.congestion;
    let case = format!("SACK {sack}, marked {marked:?}, limited transmit {limited}");
    let now = 1_000;
    let mut extra = 0;
    let mut most = before.cwnd;
    for (i, ack) in acks.iter().take(3).enumerate() {
        if marked.contains(&i) {
            let _ = a.take(
                &B_TO_A,
                &with_flags(&B_TO_A, ack, F_ECE, 0),
                Syns::Taken,
                0,
                now,
                0,
            );
            most = most.min(7 * (flight + extra) / 10);
        } else {
            let _ = a.take(&B_TO_A, ack, Syns::Taken, 0, now, 0);
        }
        if limited && i < 2 {
            extra += drain(a, now)
                .iter()
                .map(|s| text_len(s) as u64)
                .sum::<u64>();
        }
    }
    let row = &a.rows[0].incarnation;
    assert!(matches!(row.congestion.recovery, Recovery::Fast), "{case}");
    assert_eq!(limited, extra > 0, "{case}");
    // RFC 5681 section 3.2 step 2: ssthresh is of the flight without the
    // octets of limited transmit.
    assert_eq!(row.congestion.ssthresh, 7 * flight / 10, "{case}");
    // The echo and the loss on one ACK cut cwnd once, to what the echo asks.
    if marked.contains(&2) {
        assert_eq!(row.congestion.cwnd, most, "{case}");
    }
    assert_eq!(row.cc.cubic.cwnd_prior, before.cwnd, "{case}: cwnd_prior");
    assert_eq!(row.cc.cubic.w_max, before.cwnd, "{case}: W_max");
}

#[test]
fn a_loss_alone_cuts_once() {
    for sack in [false, true] {
        three(sack, &[], false);
        three(sack, &[], true);
    }
    three_by_sack(&[]);
}

#[test]
fn an_echo_on_the_third_duplicate_cuts_once() {
    for sack in [false, true] {
        three(sack, &[2], false);
        three(sack, &[2], true);
    }
    three_by_sack(&[2]);
}

#[test]
fn an_echo_before_the_third_duplicate_cuts_once() {
    for sack in [false, true] {
        three(sack, &[0], false);
        three(sack, &[1], false);
        three(sack, &[0, 1, 2], false);
    }
    three_by_sack(&[0]);
}

/// Reno reduced the window on the echo, then the user turned CUBIC on. CUBIC
/// has nothing kept of that reduction, so the loss gives it its first values.
#[test]
fn a_loss_after_cubic_is_turned_on_sets_its_window() {
    for sack in [false, true] {
        let (mut a, acks, _) = lost_one(sack, false);
        let now = 1_000;
        let echo = with_flags(&B_TO_A, &acks[0], F_ECE, 0);
        let full = a.rows[0].incarnation.congestion.cwnd;
        let _ = a.take(&B_TO_A, &echo, Syns::Taken, 0, now, 0);
        row_set(&mut a, 0, TcpSetting::Cubic(true));
        let _ = a.take(&B_TO_A, &acks[1], Syns::Taken, 0, now, 0);
        let before = a.rows[0].incarnation.congestion.cwnd;
        assert!(before < full, "SACK {sack}: the echo cut cwnd");
        let _ = a.take(&B_TO_A, &acks[2], Syns::Taken, 0, now, 0);
        let row = &a.rows[0].incarnation;
        assert!(matches!(row.congestion.recovery, Recovery::Fast));
        assert_eq!(row.cc.cubic.cwnd_prior, before, "SACK {sack}: cwnd_prior");
        assert_eq!(row.cc.cubic.w_max, before, "SACK {sack}: W_max");
    }
}
