//! The advancing ACK (SND.UNA < SEG.ACK <= SND.NXT) and the timers it arms
//! or stops, driven against one host by a peer written segment by segment.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::Opens;
use crate::common::row_set;
use fictionet_layer_tcp::{
    ACK, Algorithm, Arenas, Config, Conn, ECE, Ends, Memory, NO_RESET, Owed, RESETS, Recovery, Run,
    SYN, State, Syns, Tcp, layout, runs_for,
};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;
const A_PORT: u16 = 40000;
const B_PORT: u16 = 80;
/// The peer's initial sequence number.
const IRS: u32 = 7000;
/// SMSS when the peer's SYN carries no MSS option (RFC 9293 section 3.7.1).
const MSS: u64 = 536;

fn host(bytes: usize) -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs: runs_for(bytes),
        early_runs: runs_for(bytes),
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
    key[0] = 9;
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

/// The network a segment from the peer B to A travels.
const FROM_B: Network = Network::V4 {
    source: B,
    destination: A,
};

/// A segment from the peer, with no options.
fn seg(seq: u32, ack: u32, flags: u8, window: u16, text: &[u8]) -> Vec<u8> {
    let out = Outgoing {
        source_port: B_PORT,
        destination_port: A_PORT,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window,
        urgent: 0,
        options: Summary::absent(),
    };
    let hlen = segment::header_len(&FROM_B, &out, 0, text.len()).expect("header fits");
    let mut buf = vec![0u8; hlen + text.len()];
    buf[hlen..].copy_from_slice(text);
    assert!(segment::write(&FROM_B, &out, &[], hlen, &mut buf));
    buf
}

/// A segment A sent: its sequence number, flags and text length.
struct Sent {
    seq: u32,
    flags: u8,
    text: usize,
}

fn pull(a: &mut Host, now: u64) -> Option<Sent> {
    let mut out = vec![0u8; 2000];
    let (n, _) = crate::common::pull(a, &mut out, now)?;
    let offset = usize::from(out[12] >> 4) * 4;
    Some(Sent {
        seq: u32::from_be_bytes([out[4], out[5], out[6], out[7]]),
        flags: out[13],
        text: n - offset,
    })
}

fn pull_all(a: &mut Host, now: u64) -> Vec<Sent> {
    let mut all = Vec::new();
    while let Some(s) = pull(a, now) {
        all.push(s);
    }
    all
}

/// A connected to a peer that sent no options, so no SACK, no timestamps
/// and SMSS 536; ECN agreed when `ecn`. Answers A and its ISS.
fn open(ecn: bool, bytes: usize) -> (Host, u32) {
    let mut a = host(bytes);
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A,
                destination: B,
            },
            local_port: A_PORT,
            remote_port: B_PORT,
        },
        0,
    )
    .expect("connect");
    a.rows[0].set_ecn(ecn);
    let syn = pull(&mut a, 0).expect("SYN");
    assert_ne!(syn.flags & SYN, 0);
    let iss = syn.seq;
    let flags = SYN | ACK | if ecn { ECE } else { 0 };
    let syn_ack = seg(IRS, iss.wrapping_add(1), flags, 65535, &[]);
    a.take(&FROM_B, &syn_ack, Syns::Taken, 10);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    let _ = pull_all(&mut a, 10);
    (a, iss)
}

/// The peer's ACK of `ack` (relative to A's ISS), with `flags` besides ACK.
fn ack(a: &mut Host, iss: u32, ack: u64, flags: u8, now: u64) {
    let s = seg(
        IRS.wrapping_add(1),
        iss.wrapping_add(ack as u32),
        ACK | flags,
        65535,
        &[],
    );
    a.take(&FROM_B, &s, Syns::Taken, now);
}

#[cfg(feature = "cubic")]
#[test]
fn switching_congestion_control_restarts_cubic_growth() {
    use fictionet_layer_tcp::{Cubic, cubic_new_ack};

    let (mut a, iss) = open(true, 131_072);
    row_set(
        &mut a,
        0,
        fictionet_interface_streams::tcp::TcpSetting::Nagle(false),
    );
    crate::common::row_send(&mut a, 0, &[0; MSS as usize]).unwrap();
    assert_eq!(pull_all(&mut a, 20).len(), 1);
    let base = 1 + MSS;
    ack(&mut a, iss, base, 0, 30);

    let row = &mut a.rows[0];
    row.set_congestion_control(Algorithm::Cubic);
    let mut congestion = row.incarnation.congestion;
    congestion.cwnd = 100 * MSS;
    congestion.ssthresh = 90 * MSS;
    let mut cubic = Cubic::INITIAL;
    let mut offset = 1;
    for now in (50..=1000).step_by(50) {
        let acked = congestion.cwnd;
        offset += acked;
        (congestion, cubic) = cubic_new_ack(congestion, cubic, acked, offset, 50, now, false);
    }
    assert!(cubic.epoch_active);
    row.incarnation.congestion = congestion;
    row.incarnation.cc.cubic = cubic;
    row.set_congestion_control(Algorithm::Cubic);
    assert_eq!(row.incarnation.cc.cubic, cubic);

    row.set_congestion_control(Algorithm::Reno);
    let reno_entry = row.incarnation.cc.cubic;
    let flight = congestion.cwnd as usize;
    assert_eq!(
        crate::common::row_send(&mut a, 0, &vec![0; flight]).unwrap(),
        flight
    );
    assert_eq!(
        pull_all(&mut a, 40).iter().map(|s| s.text).sum::<usize>(),
        flight
    );
    ack(&mut a, iss, base + flight as u64, ECE, 50);
    let reduced = a.rows[0].incarnation.congestion.cwnd;
    assert_eq!(reduced, congestion.cwnd / 2);

    crate::common::row_send(&mut a, 0, &[0; MSS as usize]).unwrap();
    assert_eq!(pull_all(&mut a, 60).len(), 1);
    let una = base + flight as u64 + MSS;
    ack(&mut a, iss, una, 0, 70);
    let row = &mut a.rows[0];
    let before = row.incarnation.congestion.cwnd;
    assert_eq!(before, reduced + MSS);
    assert!(before > row.incarnation.congestion.ssthresh);
    row.set_congestion_control(Algorithm::Cubic);
    let cubic_entry = row.incarnation.cc.cubic;

    // Leave queued data so the ACK exercises CUBIC congestion avoidance.
    crate::common::row_send(&mut a, 0, &vec![0; 2 * before as usize]).unwrap();
    assert!(pull_all(&mut a, 80).len() > 1);
    ack(&mut a, iss, una + MSS, 0, 90);
    let after = a.rows[0].incarnation.congestion.cwnd;
    assert!(
        after <= before + MSS,
        "first ACK after switching back grew cwnd from {before} to {after}"
    );
    assert_eq!(reno_entry, Cubic::INITIAL);
    assert_eq!(cubic_entry, Cubic::INITIAL);
}

/// Four segments of SMSS in flight, the first lost: three duplicate ACKs
/// start NewReno fast recovery (RFC 6582 section 3.2 step 2) and the
/// first segment goes again.
fn into_fast_recovery(ecn: bool, algorithm: Algorithm) -> (Host, u32) {
    let (mut a, iss) = open(ecn, 8192);
    a.rows[0].set_congestion_control(algorithm);
    // One segment acknowledged first, so SND.UNA covers `recover` (ISS).
    crate::common::row_send(&mut a, 0, &[1u8; MSS as usize]).expect("send");
    assert_eq!(pull_all(&mut a, 20).len(), 1);
    ack(&mut a, iss, 1 + MSS, 0, 30);
    let base = 1 + MSS;
    crate::common::row_send(&mut a, 0, &[2u8; 4 * MSS as usize]).expect("send");
    let sent = pull_all(&mut a, 40);
    assert!(
        sent.len() >= 4,
        "four segments in flight, got {}",
        sent.len()
    );
    assert!(sent.iter().all(|s| s.text as u64 == MSS));
    for t in 50..53 {
        ack(&mut a, iss, base, 0, t);
    }
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    let again = pull(&mut a, 53).expect("fast retransmit");
    assert_eq!(again.seq, iss.wrapping_add(base as u32));
    let _ = pull_all(&mut a, 53);
    (a, iss)
}

/// RFC 6582 section 3.2 step 3, a partial ACK: "deflate the congestion
/// window by the amount of new data acknowledged by the Cumulative
/// Acknowledgment field. If the partial ACK acknowledges at least one SMSS
/// of new data, then add back SMSS bytes to the congestion window." An
/// ECN-Echo on that ACK (RFC 3168 section 6.1.2) may hold cwnd from
/// growing, but must not leave it larger than the same ACK without ECE.
#[test]
fn partial_ack_with_ece_still_deflates_cwnd() {
    for algorithm in [Algorithm::Reno, Algorithm::Cubic] {
        partial_ack_deflates(algorithm);
    }
}

fn partial_ack_deflates(algorithm: Algorithm) {
    let mut cwnd_after = [0u64; 2];
    for (i, flags) in [0u8, ECE].into_iter().enumerate() {
        let (mut a, iss) = into_fast_recovery(true, algorithm);
        let before = a.rows[0].incarnation.congestion.cwnd;
        let base = 1 + MSS;
        // Two of the four segments acknowledged: a partial ACK.
        ack(&mut a, iss, base + 2 * MSS, flags, 60);
        assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
        cwnd_after[i] = a.rows[0].incarnation.congestion.cwnd;
        assert_eq!(
            cwnd_after[i],
            before - 2 * MSS + MSS,
            "{algorithm:?} partial ACK (flags {flags:#x}): cwnd {before} deflated by 2 SMSS plus 1 SMSS"
        );
    }
    assert!(cwnd_after[1] <= cwnd_after[0]);
}

/// The fast-recovery cwnd bounds the TCP proof reads (`PartialAck`'s cwnd
/// conjuncts and `FullAck`, `adv_reaction_ok_fast`), without SACK, for both
/// controllers, ECN-Echo or not: a partial ACK of fewer than SMSS octets
/// deflates cwnd by exactly those octets and adds nothing back (RFC 6582
/// section 3.2 step 3), so cwnd never rises above cwnd + SMSS; the full ACK
/// that follows leaves cwnd at ssthresh and ends fast recovery.
#[test]
fn fast_recovery_cwnd_bounds_without_sack() {
    for algorithm in [Algorithm::Reno, Algorithm::Cubic] {
        for flags in [0u8, ECE] {
            let (mut a, iss) = into_fast_recovery(true, algorithm);
            let base = 1 + MSS;
            let before = a.rows[0].incarnation.congestion;
            // A partial ACK of 100 octets, fewer than SMSS.
            ack(&mut a, iss, base + 100, flags, 60);
            let after = a.rows[0].incarnation.congestion;
            assert_eq!(after.recovery, Recovery::Fast, "{algorithm:?} {flags:#x}");
            assert!(after.cwnd <= before.cwnd + before.mss);
            assert_eq!(after.cwnd, before.cwnd - 100, "{algorithm:?} {flags:#x}");
            assert!(after.ssthresh <= before.ssthresh);
            // The full ACK: past `recover`, cwnd at ssthresh.
            let recover = a.rows[0].incarnation.congestion.recover;
            let full = recover + 1 - a.rows[0].incarnation.send.iss;
            let _ = pull_all(&mut a, 61);
            ack(&mut a, iss, full, flags, 70);
            let done = a.rows[0].incarnation.congestion;
            assert_ne!(done.recovery, Recovery::Fast, "{algorithm:?} {flags:#x}");
            assert_eq!(done.cwnd, done.ssthresh, "{algorithm:?} {flags:#x}");
            assert!(done.ssthresh <= after.ssthresh);
        }
    }
}

/// RFC 6582 section 3.2 step 3, on every partial ACK: "Retransmit the first
/// unacknowledged segment". Twelve segments in flight, the first, fifth and
/// ninth lost, no SACK, more text queued, every ACK sent twice: the
/// duplicate ACKs inflate cwnd and new text goes out in fast recovery,
/// spending the RFC 5681 section 4.3 round budget. Each partial ACK still sends the next hole at once,
/// never leaving it for the retransmission timer.
#[test]
fn each_partial_ack_retransmits_the_next_hole() {
    let (mut a, iss) = open(false, 65536);
    // Grow cwnd in slow start until twelve segments fit.
    let mut acked = 1u64;
    let mut now = 20;
    while a.rows[0].incarnation.congestion.cwnd < 12 * MSS {
        crate::common::row_send(&mut a, 0, &[1u8; MSS as usize]).expect("send");
        assert_eq!(pull_all(&mut a, now).len(), 1);
        acked += MSS;
        now += 10;
        ack(&mut a, iss, acked, 0, now);
        now += 10;
    }
    let base = acked;
    crate::common::row_send(&mut a, 0, &[2u8; 40 * MSS as usize]).expect("send");
    let sent = pull_all(&mut a, now);
    assert!(sent.len() >= 12, "twelve segments in flight");
    // Nine of the twelve arrive, each ACK sent twice: eighteen duplicate
    // ACKs of `base`.
    let mut resent = Vec::new();
    for _ in 0..18 {
        now += 1;
        ack(&mut a, iss, base, 0, now);
        resent.extend(pull_all(&mut a, now));
    }
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    assert!(
        resent
            .iter()
            .any(|s| s.seq == iss.wrapping_add(base as u32))
    );
    // The peer receives each repair and acknowledges up to the next hole.
    for hole in [4u64, 8] {
        now += 10;
        let una = base + hole * MSS;
        ack(&mut a, iss, una, 0, now);
        assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
        let out = pull_all(&mut a, now);
        assert!(
            out.iter()
                .any(|s| s.seq == iss.wrapping_add(una as u32) && s.text > 0),
            "partial ACK of {una}: the hole at {una} is retransmitted at once"
        );
    }
}

/// RFC 3168 section 6.1.2: "TCP should not react to congestion indications
/// more than once every window of data." Fast retransmit reduces for the
/// window ending at M0. ECN-Echo on the partial ACKs of that window is stale:
/// recovery deflation takes cwnd below one SMSS, yet nothing new is
/// reduced and `reduced_until` stays M0. Once SND.UNA reaches M0, an
/// ECN-Echo for the 100 octets sent in recovery is fresh and reduces again,
/// recording their end.
#[test]
fn stale_echo_during_deflation_is_no_reduction_and_the_next_window_cuts() {
    let (mut a, iss) = open(true, 8192);
    a.rows[0].set_congestion_control(Algorithm::Reno);
    row_set(
        &mut a,
        0,
        fictionet_interface_streams::tcp::TcpSetting::Nagle(false),
    );
    crate::common::row_send(&mut a, 0, &[1u8; MSS as usize]).expect("send");
    assert_eq!(pull_all(&mut a, 20).len(), 1);
    ack(&mut a, iss, 1 + MSS, 0, 30);
    let base = 1 + MSS;
    let flight = 4 * MSS + 10;
    crate::common::row_send(&mut a, 0, &vec![2u8; flight as usize]).expect("send");
    assert_eq!(pull_all(&mut a, 40).len(), 5);
    for t in 50..53 {
        ack(&mut a, iss, base, 0, t);
    }
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    let _ = pull_all(&mut a, 53);
    let m0 = a.rows[0].incarnation.send.max;
    assert_eq!(a.rows[0].incarnation.ecn.reduced_until, m0);
    // 100 new octets go out in recovery.
    crate::common::row_send(&mut a, 0, &[3u8; 100]).expect("send");
    assert_eq!(pull_all(&mut a, 54).len(), 1);
    assert_eq!(a.rows[0].incarnation.send.max, m0 + 100);
    // Partial ACKs of the fast-retransmit window, each under one SMSS and
    // each with ECN-Echo.
    let recover = base + flight;
    let mut acked = base;
    let mut now = 60;
    while acked < recover - 1 {
        acked = (acked + 500).min(recover - 1);
        ack(&mut a, iss, acked, ECE, now);
        let _ = pull_all(&mut a, now);
        now += 1;
        assert_eq!(a.rows[0].incarnation.ecn.reduced_until, m0);
        assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    }
    assert!(a.rows[0].incarnation.congestion.cwnd <= MSS);
    // The ACK of the whole window ends recovery; its echo is stale too.
    ack(&mut a, iss, recover, ECE, now);
    let _ = pull_all(&mut a, now);
    now += 1;
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::None);
    assert_eq!(a.rows[0].incarnation.ecn.reduced_until, m0);
    // An echo for the data sent in recovery reduces once more.
    ack(&mut a, iss, recover + 50, ECE, now);
    assert_eq!(a.rows[0].incarnation.ecn.reduced_until, m0 + 100);
    assert!(a.rows[0].incarnation.ecn.cwr_owed);
}

/// The ACK of our FIN (FIN-WAIT-1 to FIN-WAIT-2) counts acknowledged data
/// octets only. The FIN takes a sequence number but is not data: RFC 5681
/// section 3.1 grows cwnd in slow start by "the number of previously
/// unacknowledged bytes acknowledged", and RFC 6582 section 3.2 step 3
/// deflates by "the amount of new data acknowledged". An ACK covering 100
/// octets and the FIN grows Reno's cwnd by 100; an ACK covering only the
/// FIN leaves cwnd unchanged. CUBIC does not grow on either: once the FIN
/// is acknowledged nothing is unsent or in flight, so the ACK is
/// application-limited (RFC 9438 section 5.8).
#[test]
fn ack_of_fin_counts_data_octets_only() {
    for algorithm in [Algorithm::Reno, Algorithm::Cubic] {
        // Text and FIN acknowledged by one ACK.
        let (mut a, iss) = open(false, 8192);
        a.rows[0].set_congestion_control(algorithm);
        crate::common::row_send(&mut a, 0, &[1u8; 100]).expect("send");
        a.rows[0].close().expect("close");
        assert_eq!(a.rows[0].incarnation.state, State::FinWait1);
        let sent = pull_all(&mut a, 20);
        assert_eq!(sent.iter().map(|s| s.text).sum::<usize>(), 100);
        let c = a.rows[0].incarnation.congestion;
        assert!(c.cwnd < c.ssthresh, "slow start");
        ack(&mut a, iss, 1 + 100 + 1, 0, 30);
        assert_eq!(a.rows[0].incarnation.state, State::FinWait2);
        let grown = match algorithm {
            Algorithm::Reno => c.cwnd + 100,
            Algorithm::Cubic => c.cwnd,
        };
        assert_eq!(
            a.rows[0].incarnation.congestion.cwnd, grown,
            "{algorithm:?}: text and FIN acknowledged"
        );

        // Text acknowledged first, then an ACK of the FIN alone.
        let (mut a, iss) = open(false, 8192);
        a.rows[0].set_congestion_control(algorithm);
        crate::common::row_send(&mut a, 0, &[1u8; 100]).expect("send");
        let _ = pull_all(&mut a, 20);
        ack(&mut a, iss, 1 + 100, 0, 30);
        a.rows[0].close().expect("close");
        let fin = pull_all(&mut a, 40);
        assert_eq!(fin.len(), 1);
        let cwnd = a.rows[0].incarnation.congestion.cwnd;
        ack(&mut a, iss, 1 + 100 + 1, 0, 50);
        assert_eq!(a.rows[0].incarnation.state, State::FinWait2);
        assert_eq!(
            a.rows[0].incarnation.congestion.cwnd, cwnd,
            "{algorithm:?}: FIN alone acknowledged"
        );
    }
}

/// Witness for `TcpLayerTopCubicSync` on the stack: after a CUBIC fast
/// recovery exits (a record that lowers cwnd, so the log's `cubicCaBounds`
/// start again from zero), text stays queued and the peer ACKs one SMSS at a
/// time. Each ACK's congestion and CUBIC state are `cubic_new_ack`'s of the
/// row before (`adv_open_cubic_call`); each avoidance ACK grows cwnd within the
/// log's bounds, mirrored here step by step (`cubic_hcw_bound`,
/// `cubicCaBounds_snoc_received_ca`); and every row with an active epoch meets
/// `rowCubicSync` (`rowCubicSync_ca_ack`, `rowMatchesInc_cubicSync`).
#[cfg(feature = "cubic")]
#[test]
fn cubic_avoidance_stays_within_the_log_bounds() {
    use fictionet_layer_tcp::cubic_new_ack;

    fn ceil_div(a: u64, b: u64) -> u64 {
        a.div_ceil(b)
    }
    let (mut a, iss) = into_fast_recovery(false, Algorithm::Cubic);
    let recover = a.rows[0].incarnation.congestion.recover;
    let full = recover + 1 - a.rows[0].incarnation.send.iss;
    let _ = pull_all(&mut a, 61);
    let mut now = 70;
    ack(&mut a, iss, full, 0, now);
    assert_ne!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    let (mut b1, mut b2) = (0u64, 0u64);
    let mut ca_acks = 0;
    let mut epochs = 0;
    for _ in 0..400 {
        let _ = crate::common::row_send(&mut a, 0, &[3u8; 4 * MSS as usize]);
        let _ = pull_all(&mut a, now);
        let row = &a.rows[0].incarnation;
        let (c, cb) = (row.congestion, row.cc.cubic);
        let una = row.send.una - row.send.iss;
        let max = row.send.max - row.send.iss;
        now += 10;
        if max <= una {
            continue;
        }
        let next = (una + MSS).min(max);
        ack(&mut a, iss, next, 0, now);
        let row2 = &a.rows[0].incarnation;
        let (c2, cb2) = (row2.congestion, row2.cc.cubic);
        let acked = next - una;
        // adv_open_cubic_call: some RTT and application-limited flag give
        // the row's state (the ACK point matters only in fast recovery).
        let called = (0..=10_000u64).any(|rtt| {
            [false, true].iter().any(|&app| {
                let (n, nb) = cubic_new_ack(c, cb, acked, 0, rtt, now, app);
                n.cwnd == c2.cwnd && n.ssthresh == c2.ssthresh && nb == cb2
            })
        });
        assert!(
            called,
            "row state is not cubic_new_ack's: {c:?} {cb:?} -> {c2:?} {cb2:?}"
        );
        if c.recovery != Recovery::Fast && c.ssthresh < c.cwnd {
            ca_acks += 1;
            let west = b2.max(c.cwnd) + ceil_div(3 * acked * c.mss, c.cwnd);
            b1 = (b1.max(c.cwnd) + c.mss.div_ceil(2)).max(west);
            b2 = west;
            if c.cwnd < c2.cwnd {
                assert!(
                    c2.cwnd <= c.cwnd + c.mss || c2.cwnd <= b2,
                    "{c:?} -> {c2:?} {b2}"
                );
                assert!(c2.cwnd <= b1, "{c:?} -> {c2:?} {b1}");
            }
        }
        if c2.cwnd < c.cwnd {
            (b1, b2) = (0, 0);
        }
        if cb2.epoch_active {
            epochs += 1;
            assert_ne!(c2.recovery, Recovery::Fast);
            assert!(row2.send.iss + 1 < row2.send.una);
            assert!(cb2.w_est <= b2.max(c2.cwnd), "{cb2:?} {b2} {c2:?}");
            assert!(cb2.est_rem < 17 * c2.cwnd);
            assert!(cb2.cwnd_cnt < c2.cwnd);
        }
    }
    assert!(ca_acks > 50 && epochs > 50, "{ca_acks} {epochs}");
}

/// RFC 3168 section 6.1.2: "the value of the congestion window is bounded
/// below by a value of one MSS". Without SACK, partial ACKs of under one
/// SMSS each deflate cwnd with nothing added back (RFC 6582 section 3.2 step
/// 3), here to 0. The full ACK carries an ECN-Echo: cwnd is kept from
/// growing to ssthresh, but is one SMSS, and ssthresh with it. New text then
/// goes out within that window.
#[test]
fn echo_full_ack_leaves_one_smss() {
    let (mut a, iss) = open(true, 65536);
    a.rows[0].set_congestion_control(Algorithm::Reno);
    row_set(
        &mut a,
        0,
        fictionet_interface_streams::tcp::TcpSetting::Nagle(false),
    );
    let mut acked = 1u64;
    let mut now = 20;
    while a.rows[0].incarnation.congestion.cwnd < 14 * MSS {
        crate::common::row_send(&mut a, 0, &[1u8; MSS as usize]).expect("send");
        assert_eq!(pull_all(&mut a, now).len(), 1);
        acked += MSS;
        now += 10;
        ack(&mut a, iss, acked, 0, now);
        now += 10;
    }
    let base = acked;
    let flight = 12 * MSS + 10;
    crate::common::row_send(&mut a, 0, &vec![2u8; flight as usize]).expect("send");
    assert_eq!(pull_all(&mut a, now).len(), 13);
    for _ in 0..3 {
        now += 1;
        ack(&mut a, iss, base, 0, now);
    }
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    let _ = pull_all(&mut a, now);
    let recover = base + flight;
    while acked < recover - 1 {
        acked = (acked.max(base) + 500).min(recover - 1);
        now += 1;
        ack(&mut a, iss, acked, ECE, now);
        let _ = pull_all(&mut a, now);
        assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    }
    assert_eq!(a.rows[0].incarnation.congestion.cwnd, 0, "deflated to 0");
    now += 1;
    ack(&mut a, iss, recover, ECE, now);
    let _ = pull_all(&mut a, now);
    let c = a.rows[0].incarnation.congestion;
    assert_eq!(c.recovery, Recovery::None);
    assert_eq!(c.cwnd, MSS, "cwnd bounded below by one SMSS");
    assert_eq!(c.ssthresh, MSS);
    crate::common::row_send(&mut a, 0, &[4u8; 100]).expect("send");
    let out = pull_all(&mut a, now + 1);
    assert_eq!(out.len(), 1);
    assert_eq!(out[0].text, 100);
}
