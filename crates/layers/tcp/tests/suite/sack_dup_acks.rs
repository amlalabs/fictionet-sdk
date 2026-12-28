//! RFC 6675 section 2 and section 5 SACK duplicate-ACK counting and entry
//! into loss recovery, plus non-SACK RFC 6582 section 3.2 and post-RTO
//! RFC 6675 section 5.1 controls.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::{
    A_TO_B, B_TO_A, F_ACK, F_PSH, FireTimers, Host, Opens, pull, row_send, settle,
};
use fictionet_layer_tcp::{
    Algorithm, Arenas, Bound, Config, Conn, Ends, NO_RESET, RESETS, Recovery, Run, Sack, State,
    Syns, Tcp, layout, runs_for, wire,
};
use fictionet_proto_tcp::segment::{self, Outgoing, SackBlock, Summary};

fn make_host(bytes: usize, runs: usize, seed: u32) -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs,
        early_runs: runs,
        resets: RESETS,
    };
    let need = layout(&config);
    let rows = (0..need.rows)
        .map(|_| {
            Conn::closed(
                vec![0; need.receive_bytes],
                vec![0; need.send_bytes],
                vec![Run::EMPTY; need.early],
                vec![Run::EMPTY; need.runs],
            )
        })
        .collect();
    let mut key = [0u8; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(
        &config,
        Arenas {
            rows,
            owed: vec![NO_RESET; need.owed],
        },
        key,
    )
    .expect("arenas fit")
}

/// Opens a SACK connection with sender scoreboard capacity `runs` and small
/// MTU (1000) so four small segments go out in the initial window before any
/// data is acknowledged.
fn open_sack_sender(runs: usize, seed: u32) -> (Host, u64) {
    let mut a = make_host(65536, runs, seed);
    let mut b = make_host(65536, runs_for(65536), seed + 100);
    a.set_device_mtu(1000);
    b.set_device_mtu(1000);
    b.listen(0, 80, Bound::Any).unwrap();
    b.rows[0].set_timestamps(false);
    b.rows[0].set_congestion_control(Algorithm::Reno);
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect_on_device(0, ends, 1, 1000).unwrap();
    a.set_device_mtu(1000);
    a.rows[0].set_timestamps(false);
    a.rows[0].set_nagle(false);
    a.rows[0].set_congestion_control(Algorithm::Reno);
    settle(&mut a, &mut b, 1);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(a.rows[0].incarnation.agreed.sack, Sack::On);
    assert_eq!(
        a.rows[0].incarnation.send.una,
        a.rows[0].incarnation.send.iss + 1
    );
    let b_next = b.rows[0].incarnation.send.next;
    (a, b_next)
}

fn send_ack(
    a: &mut Host,
    seq: u64,
    ack: u64,
    window: u16,
    text: &[u8],
    sack: &[(u64, u64)],
    now: u64,
) {
    let mut options = Summary::absent();
    for (i, &(left, right)) in sack.iter().enumerate() {
        options.sack[i] = SackBlock {
            left: wire(left),
            right: wire(right),
        };
    }
    options.sack_len = sack.len() as u8;
    let flags = if text.is_empty() {
        F_ACK
    } else {
        F_ACK | F_PSH
    };
    let seg = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: wire(seq),
        acknowledgment: wire(ack),
        flags,
        window,
        urgent: 0,
        options,
    };
    let hlen = segment::header_len(&B_TO_A, &seg, 0, 0).expect("header");
    let mut buf = vec![0u8; hlen + text.len()];
    buf[hlen..].copy_from_slice(text);
    assert!(segment::write(&B_TO_A, &seg, &[], hlen, &mut buf));
    let _ = a.take(&B_TO_A, &buf, Syns::Taken, now);
}

fn pull_small_segments(a: &mut Host, count: usize, size: usize, now: u64) -> Vec<Vec<u8>> {
    let mut out = vec![0u8; 2000];
    let mut segs = Vec::with_capacity(count);
    for k in 0..count {
        row_send(a, 0, &vec![k as u8; size]).unwrap();
        let (n, _) = pull(a, &mut out, now).expect("segment");
        segs.push(out[..n].to_vec());
    }
    segs
}

fn pulled_seq_with_data(a: &mut Host, seq_bytes: &[u8], now: u64) -> bool {
    let mut out = vec![0u8; 2000];
    let mut resent = false;
    while let Some((n, _)) = pull(a, &mut out, now) {
        resent |= &out[4..8] == seq_bytes && n > 4 * (out[12] >> 4) as usize;
    }
    resent
}

/// Edge case (a): a window change on an ACK carrying a new SACK block still
/// counts as a SACK duplicate ACK (RFC 6675 section 2) and enters recovery on
/// the third such ACK even at SND.UNA = ISS + 1.
#[test]
fn sack_dup_acks_count_across_window_changes() {
    let (mut a, b_seq) = open_sack_sender(runs_for(65536), 1101);
    let segs = pull_small_segments(&mut a, 4, 100, 100);
    let u = a.rows[0].incarnation.send.una;
    let w = a.rows[0].incarnation.last_rx_ack_window;

    send_ack(
        &mut a,
        b_seq,
        u,
        w.wrapping_sub(10),
        &[],
        &[(u + 100, u + 200)],
        110,
    );
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::None);
    send_ack(
        &mut a,
        b_seq,
        u,
        w.wrapping_sub(20),
        &[],
        &[(u + 100, u + 300)],
        111,
    );
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::None);
    send_ack(
        &mut a,
        b_seq,
        u,
        w.wrapping_sub(30),
        &[],
        &[(u + 100, u + 400)],
        112,
    );

    assert_eq!(a.rows[0].incarnation.congestion.duplicate_acks, 0);
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    assert!(pulled_seq_with_data(&mut a, &segs[0][4..8], 112));
}

/// Edge case (b): peer data on an ACK carrying a new SACK block still counts
/// as a SACK duplicate ACK (RFC 6675 section 2) and enters recovery on the
/// third such ACK even at SND.UNA = ISS + 1.
#[test]
fn sack_dup_acks_count_with_peer_data() {
    let (mut a, mut b_seq) = open_sack_sender(runs_for(65536), 1102);
    let segs = pull_small_segments(&mut a, 4, 100, 100);
    let u = a.rows[0].incarnation.send.una;
    let w = a.rows[0].incarnation.last_rx_ack_window;

    for (k, hi) in [200u64, 300, 400].into_iter().enumerate() {
        send_ack(
            &mut a,
            b_seq,
            u,
            w,
            b"x",
            &[(u + 100, u + hi)],
            110 + k as u64,
        );
        b_seq += 1;
        if k < 2 {
            assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::None);
        }
    }

    assert_eq!(a.rows[0].incarnation.congestion.duplicate_acks, 0);
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    assert!(pulled_seq_with_data(&mut a, &segs[0][4..8], 115));
}

/// Edge case (c): an advancing cumulative ACK resets SACK DupAcks to zero and,
/// when it also carries new SACK octets above the new SND.UNA, increments the
/// count to one (RFC 6675 section 5), so two further SACK duplicate ACKs enter
/// recovery; without new SACK octets above the new SND.UNA, three are needed.
#[test]
fn sack_dup_acks_reset_on_advancing_ack_and_count_new_sack_above_una() {
    let (mut a, b_seq) = open_sack_sender(runs_for(65536), 1103);
    let segs = pull_small_segments(&mut a, 4, 100, 100);
    let u0 = a.rows[0].incarnation.send.una;
    let w = a.rows[0].incarnation.last_rx_ack_window;

    // Two SACK duplicate ACKs at u0.
    send_ack(&mut a, b_seq, u0, w, &[], &[(u0 + 200, u0 + 250)], 110);
    send_ack(&mut a, b_seq, u0, w, &[], &[(u0 + 200, u0 + 300)], 111);
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::None);

    // Advancing ACK moves SND.UNA to u1 = u0 + 100 AND carries new SACK octets
    // ([u0 + 300, u0 + 350)) strictly above u1: resets to 0 then counts 1.
    let u1 = u0 + 100;
    send_ack(&mut a, b_seq, u1, w, &[], &[(u0 + 200, u0 + 350)], 112);
    assert_eq!(a.rows[0].incarnation.send.una, u1);
    assert_eq!(
        a.rows[0].incarnation.congestion.recovery,
        Recovery::None,
        "cumulative advance reset the count before adding one"
    );

    // One more new SACK (count = 2): still outside recovery.
    send_ack(&mut a, b_seq, u1, w, &[], &[(u0 + 200, u0 + 375)], 113);
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::None);

    // Second new SACK after the advancing ACK (count = 3): enters recovery and
    // resends segment 1 (starting at u1).
    send_ack(&mut a, b_seq, u1, w, &[], &[(u0 + 200, u0 + 400)], 114);
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    assert!(pulled_seq_with_data(&mut a, &segs[1][4..8], 114));

    // Sub-case: advancing ACK carrying only already-SACKed octets resets to 0.
    let (mut a2, b_seq2) = open_sack_sender(runs_for(65536), 1104);
    let _ = pull_small_segments(&mut a2, 4, 100, 100);
    let v0 = a2.rows[0].incarnation.send.una;
    let w2 = a2.rows[0].incarnation.last_rx_ack_window;
    send_ack(&mut a2, b_seq2, v0, w2, &[], &[(v0 + 200, v0 + 250)], 110);
    send_ack(&mut a2, b_seq2, v0, w2, &[], &[(v0 + 200, v0 + 300)], 111);
    let v1 = v0 + 100;
    // Repeats [v0 + 200, v0 + 300) — nothing new above v1.
    send_ack(&mut a2, b_seq2, v1, w2, &[], &[(v0 + 200, v0 + 300)], 112);
    send_ack(&mut a2, b_seq2, v1, w2, &[], &[(v0 + 200, v0 + 340)], 113);
    send_ack(&mut a2, b_seq2, v1, w2, &[], &[(v0 + 200, v0 + 370)], 114);
    assert_eq!(
        a2.rows[0].incarnation.congestion.recovery,
        Recovery::None,
        "only two new SACK ACKs after a plain advancing ACK"
    );
    send_ack(&mut a2, b_seq2, v1, w2, &[], &[(v0 + 200, v0 + 400)], 115);
    assert_eq!(a2.rows[0].incarnation.congestion.recovery, Recovery::Fast);
}

/// Edge case (d): when the SACK scoreboard is full, a new block past the
/// dropped watermark still counts once and repeating it does not double-count.
#[test]
fn sack_dup_acks_on_full_scoreboard_count_once_without_double_counting() {
    // Capacity of 1 run: the second discontiguous block overflows the table.
    let (mut a, b_seq) = open_sack_sender(1, 1105);
    let segs = pull_small_segments(&mut a, 4, 150, 100);
    let u = a.rows[0].incarnation.send.una;
    let w = a.rows[0].incarnation.last_rx_ack_window;

    // 1st discontiguous block fills the single slot (count = 1).
    send_ack(&mut a, b_seq, u, w, &[], &[(u + 150, u + 200)], 110);
    assert_eq!(a.rows[0].sacked.len, 1);
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::None);

    // 2nd discontiguous block overflows the board: raises dropped to u + 300
    // and counts once (count = 2).
    send_ack(&mut a, b_seq, u, w, &[], &[(u + 250, u + 300)], 111);
    assert_eq!(a.rows[0].sacked.len, 1);
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::None);

    // Repeating the dropped block (or any block below dropped) must not count.
    send_ack(&mut a, b_seq, u, w, &[], &[(u + 250, u + 300)], 112);
    send_ack(&mut a, b_seq, u, w, &[], &[(u + 250, u + 300)], 113);
    send_ack(&mut a, b_seq, u, w, &[], &[(u + 200, u + 250)], 114);
    assert_eq!(
        a.rows[0].incarnation.congestion.recovery,
        Recovery::None,
        "repeated or below-dropped blocks must not double-count"
    );

    // A genuinely new block past dropped (u + 350..u + 400) reaches count = 3.
    send_ack(&mut a, b_seq, u, w, &[], &[(u + 350, u + 400)], 115);
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    assert!(pulled_seq_with_data(&mut a, &segs[0][4..8], 115));
}

/// Edge case (e): reports of nothing new (repeated SACK blocks, subranges,
/// merged unions of previously reported runs, or bare ACKs with no SACK
/// blocks) do not advance the SACK duplicate count at SND.UNA = ISS + 1.
#[test]
fn sack_dup_acks_ignore_reports_of_nothing_new() {
    let (mut a, b_seq) = open_sack_sender(runs_for(65536), 1106);
    let segs = pull_small_segments(&mut a, 4, 100, 100);
    let u = a.rows[0].incarnation.send.una;
    let w = a.rows[0].incarnation.last_rx_ack_window;

    // Two genuinely new adjacent SACK blocks (count = 2).
    send_ack(&mut a, b_seq, u, w, &[], &[(u + 100, u + 200)], 110);
    send_ack(&mut a, b_seq, u, w, &[], &[(u + 200, u + 300)], 111);
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::None);

    // Repeating a single block, a subrange, their merged union, or bare ACKs
    // adds nothing new and must not start recovery.
    send_ack(&mut a, b_seq, u, w, &[], &[(u + 100, u + 200)], 112);
    send_ack(&mut a, b_seq, u, w, &[], &[(u + 120, u + 180)], 113);
    send_ack(&mut a, b_seq, u, w, &[], &[(u + 100, u + 300)], 114);
    send_ack(&mut a, b_seq, u, w, &[], &[], 115);
    send_ack(&mut a, b_seq, u, w, &[], &[], 116);
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::None);
    assert!(!pulled_seq_with_data(&mut a, &segs[0][4..8], 116));

    // One genuinely new block (u + 300..u + 400) now brings count to 3.
    send_ack(&mut a, b_seq, u, w, &[], &[(u + 100, u + 400)], 117);
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    assert!(pulled_seq_with_data(&mut a, &segs[0][4..8], 117));
}

/// Control 1 (RFC 6582 section 3.2): without SACK, losing the connection's
/// very first data segment does not fast-retransmit on three duplicate ACKs;
/// the retransmission timer resends it.
#[test]
fn without_sack_first_segment_loss_waits_for_timer() {
    let (mut a, mut b) = (
        make_host(65536, runs_for(65536), 1201),
        make_host(65536, runs_for(65536), 1202),
    );
    a.set_device_mtu(1000);
    b.set_device_mtu(1000);
    b.listen(0, 80, Bound::Any).unwrap();
    let (local_address, remote_address) = fictionet_layer_tcp::addresses_of(&A_TO_B);
    let open = fictionet_interface_streams::tcp::TcpHostCall::OpenActive {
        row: 0,
        local_address,
        local_port: 10000,
        remote_address,
        remote_port: 80,
    };
    let _ = a.host_call(1, open);
    a.rows[0].set_nagle(false);
    // Strip SACK-Permitted during the handshake so SACK is not negotiated.
    crate::common::settle_with(&mut a, &mut b, 1, false);
    assert_eq!(a.rows[0].incarnation.agreed.sack, Sack::Off);

    // Stabilize peer scaled window without advancing A's SND.UNA.
    row_send(&mut b, 0, &[9]).unwrap();
    crate::common::settle_with(&mut a, &mut b, 2, false);
    let n = b.rows[0].recv_buffer.len;
    b.rows[0].consume(n);
    a.fire_timers(500);
    b.fire_timers(500);
    crate::common::settle_with(&mut a, &mut b, 500, false);

    let segs = pull_small_segments(&mut a, 4, 100, 1000);
    let mut out = vec![0u8; 2000];
    for segment in &segs[1..] {
        let _ = b.take(&A_TO_B, segment, Syns::Taken, 1010);
        let (n, _) = pull(&mut b, &mut out, 1010).expect("dup ACK");
        let _ = a.take(&B_TO_A, &out[..n], Syns::Taken, 1020);
    }
    assert_eq!(a.rows[0].incarnation.congestion.duplicate_acks, 3);
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::None);
    assert!(
        !pulled_seq_with_data(&mut a, &segs[0][4..8], 1020),
        "non-SACK follows RFC 6582 section 3.2 and waits for RTO"
    );

    // Firing the retransmission timer resends segment 0.
    let deadline = a.rows[0].incarnation.timers.retransmit;
    a.fire_timers(deadline);
    assert!(pulled_seq_with_data(&mut a, &segs[0][4..8], deadline));
}

/// Control 2 (RFC 6675 section 5.1): after a retransmission timeout, while
/// SND.UNA - 1 < recover, neither three new SACK duplicate ACKs nor three
/// discontiguous SACK blocks start a new recovery phase.
#[test]
fn with_sack_below_recover_after_timeout_does_not_start_recovery() {
    let (mut a, b_seq) = open_sack_sender(runs_for(65536), 1203);
    let segs = pull_small_segments(&mut a, 4, 100, 100);
    let u0 = a.rows[0].incarnation.send.una;
    let w = a.rows[0].incarnation.last_rx_ack_window;
    let max = a.rows[0].incarnation.send.max;

    // Trigger RTO: recover becomes max - 1 and scoreboard is cleared.
    let rto = a.rows[0].incarnation.timers.retransmit;
    a.fire_timers(rto);
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Timeout);
    assert_eq!(a.rows[0].incarnation.congestion.recover, max - 1);
    let _ = pulled_seq_with_data(&mut a, &segs[0][4..8], rto);

    // Before any advancing ACK: three new SACK ACKs must not enter Fast.
    send_ack(&mut a, b_seq, u0, w, &[], &[(u0 + 100, u0 + 200)], rto + 10);
    send_ack(&mut a, b_seq, u0, w, &[], &[(u0 + 100, u0 + 300)], rto + 11);
    send_ack(&mut a, b_seq, u0, w, &[], &[(u0 + 100, u0 + 400)], rto + 12);
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Timeout);

    // Partial advancing ACK leaves Recovery::None with SND.UNA - 1 < recover.
    let u1 = u0 + 100;
    send_ack(&mut a, b_seq, u1, w, &[], &[], rto + 20);
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::None);
    assert!(u1 - 1 < a.rows[0].incarnation.congestion.recover);

    // Three new SACK ACKs below recover still must not start recovery.
    send_ack(&mut a, b_seq, u1, w, &[], &[(u1 + 100, u1 + 150)], rto + 21);
    send_ack(&mut a, b_seq, u1, w, &[], &[(u1 + 150, u1 + 200)], rto + 22);
    send_ack(&mut a, b_seq, u1, w, &[], &[(u1 + 200, u1 + 300)], rto + 23);
    assert_eq!(
        a.rows[0].incarnation.congestion.recovery,
        Recovery::None,
        "RFC 6675 section 5.1 forbids recovery until HighACK >= RecoveryPoint"
    );
}

/// The peer closes its window and leaves a probe unanswered. The window
/// opens, more is sent, and all of it but the first segment is SACKed: that
/// segment goes again at once. An unanswered probe is no retransmission
/// timeout, so the hold of RFC 6675 section 5.1 does not apply.
#[test]
fn sack_recovery_starts_after_an_unanswered_window_probe() {
    let (mut a, b_seq) = open_sack_sender(runs_for(65536), 1202);
    let mut out = vec![0u8; 2000];
    row_send(&mut a, 0, &[7; 100]).unwrap();
    while pull(&mut a, &mut out, 100).is_some() {}
    let una = a.rows[0].incarnation.send.max;
    send_ack(&mut a, b_seq, una, 0, &[], &[], 200);
    row_send(&mut a, 0, &[8; 5000]).unwrap();
    let mut now = 200;
    let mut probes = 0;
    while probes < 2 {
        now += 100;
        assert!(now < 60_000, "no second probe");
        a.fire_timers(now);
        while pull(&mut a, &mut out, now).is_some() {
            probes += 1;
        }
    }
    send_ack(&mut a, b_seq, una, 8000, &[], &[], now + 10);
    while pull(&mut a, &mut out, now + 10).is_some() {}
    let max = a.rows[0].incarnation.send.max;
    let mss = a.rows[0].incarnation.congestion.mss;
    assert!(max > una + 3 * mss, "too little sent: {}", max - una);
    for (k, right) in [(1, una + 2 * mss), (2, una + 3 * mss), (3, max)] {
        send_ack(
            &mut a,
            b_seq,
            una,
            8000,
            &[],
            &[(una + mss, right)],
            now + 10 + k,
        );
    }
    assert!(pulled_seq_with_data(
        &mut a,
        &wire(una).to_be_bytes(),
        now + 13
    ));
}
