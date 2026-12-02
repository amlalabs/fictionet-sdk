//! Native witnesses for the ACK classes of `CloseGoInputs`
//! (`TcpLayerTopCloseArriveClosingGoInputs`): a CLOSING row, entered by a
//! simultaneous close with data outstanding (RFC 9293 3.10.7.4), takes
//!
//! * an ACK of nothing new that is not the third duplicate (class E): the
//!   congestion values stay (`optCong = none`, no window cut);
//! * an old ACK, SEG.ACK < SND.UNA (class F): the congestion values stay;
//! * an advancing ACK outside fast recovery (class A): the row stays CLOSING,
//!   outside fast recovery, and cwnd is not cut (`emitCwndRed = false`);
//! * the third duplicate ACK (class E3): the row enters fast recovery in
//!   CLOSING (RFC 5681 3.2), so the loss reaction follows the receive's own
//!   reactions (`rr = lossSuffix`, not `[]`).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_layer_tcp::{
    Algorithm, Arenas, Bound, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, Recovery, Run,
    State, Syns, Tcp, layout, runs_for, wire,
};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Listeners = [fictionet_layer_tcp::Listener; fictionet_layer_tcp::LISTENERS];
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

fn made(bytes: usize, seed: u32) -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs: runs_for(bytes),
        early_runs: fictionet_layer_tcp::EARLY_RUNS,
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
    let arenas = Arenas {
        rows,
        owed: vec![NO_RESET; need.owed],
    };
    let mut key = [0; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(&config, arenas, key).expect("the arenas fit the layout")
}

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;
const A_TO_B: Network = Network::V4 {
    source: A,
    destination: B,
};
const B_TO_A: Network = Network::V4 {
    source: B,
    destination: A,
};
const F_ACK: u8 = 0x10;

fn settle(a: &mut Host, b: &mut Host, now: u64) {
    let mut out = vec![0u8; 70000];
    for _ in 0..10_000 {
        let mut moved = false;
        while let Some(w) = a.pull(&mut out, now) {
            let _ = b.take(&A_TO_B, &out[..w.0], Syns::Taken, now);
            moved = true;
        }
        while let Some(w) = b.pull(&mut out, now) {
            let _ = a.take(&B_TO_A, &out[..w.0], Syns::Taken, now);
            moved = true;
        }
        if !moved {
            return;
        }
    }
}

fn drain(h: &mut Host, now: u64) -> Vec<Vec<u8>> {
    let mut out = vec![0u8; 70000];
    let mut got = Vec::new();
    while let Some((n, _)) = h.pull(&mut out, now) {
        got.push(out[..n].to_vec());
    }
    got
}

/// A and B established, A's congestion window opened by a bulk transfer.
fn warm_pair() -> (Host, Host, u64) {
    let mut a = made(65536, 1000);
    let mut b = made(65536, 900_000);
    b.listen(0, 80, Bound::Any).unwrap();
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
    a.rows[0].set_timestamps(false);
    b.rows[0].set_timestamps(false);
    settle(&mut a, &mut b, 1);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    let data = vec![1u8; 40000];
    let mut at = 0;
    let mut t = 2;
    while at < data.len() {
        at += a.rows[0].send(&data[at..]).unwrap();
        settle(&mut a, &mut b, t);
        let n = b.rows[0].receive_queue();
        b.rows[0].consume(n);
        settle(&mut a, &mut b, t);
        t += 1;
    }
    (a, b, t)
}

/// A CLOSING row with eight segments and our FIN outstanding: A sends the
/// data and closes, B closes before it hears anything, A takes B's FIN.
/// Returns A's segments (data, then the FIN) still unseen by B.
fn closing_pair() -> (Host, Host, Vec<Vec<u8>>, u64) {
    let (mut a, mut b, t) = warm_pair();
    let data = vec![5u8; 8 * 1460];
    assert_eq!(a.rows[0].send(&data).unwrap(), data.len());
    a.rows[0].close().unwrap();
    let from_a = drain(&mut a, t);
    b.rows[0].close().unwrap();
    let from_b = drain(&mut b, t);
    assert!(!from_b.is_empty(), "B's FIN");
    for s in &from_b {
        let _ = a.take(&B_TO_A, s, Syns::Taken, t);
    }
    let r = &a.rows[0].incarnation;
    assert_eq!(r.state, State::Closing);
    assert!(r.send.una < r.send.max);
    assert_eq!(r.congestion.recovery, Recovery::None);
    (a, b, from_a, t)
}

/// A pure ACK from B at A's RCV.NXT, with the window A last took.
fn ack_from_b(a: &Host, ack: u64) -> Vec<u8> {
    let r = &a.rows[0].incarnation;
    let out = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: wire(r.recv.next),
        acknowledgment: wire(ack),
        flags: F_ACK,
        window: r.last_rx_ack_window,
        urgent: 0,
        options: Summary::absent(),
    };
    let header = segment::encode(&B_TO_A, &out, &[]).expect("fits");
    header.bytes[..header.len as usize].to_vec()
}

fn cong(a: &Host) -> (u64, u64, Recovery) {
    let g = &a.rows[0].incarnation.congestion;
    (g.cwnd, g.ssthresh, g.recovery)
}

#[test]
fn class_e_duplicate_keeps_the_congestion_values() {
    let (mut a, _b, _segs, t) = closing_pair();
    let before = cong(&a);
    let una = a.rows[0].incarnation.send.una;
    let dup = ack_from_b(&a, una);
    let _ = a.take(&B_TO_A, &dup, Syns::Taken, t);
    assert_eq!(a.rows[0].incarnation.state, State::Closing);
    assert_eq!(a.rows[0].incarnation.send.una, una);
    assert_eq!(cong(&a), before);
}

#[test]
fn class_f_old_ack_keeps_the_congestion_values() {
    let (mut a, _b, _segs, t) = closing_pair();
    let before = cong(&a);
    let una = a.rows[0].incarnation.send.una;
    let old = ack_from_b(&a, una - 100);
    let _ = a.take(&B_TO_A, &old, Syns::Taken, t);
    assert_eq!(a.rows[0].incarnation.state, State::Closing);
    assert_eq!(a.rows[0].incarnation.send.una, una);
    assert_eq!(cong(&a), before);
}

#[test]
fn class_a_advancing_ack_cuts_nothing() {
    let (mut a, _b, _segs, t) = closing_pair();
    let (cwnd, _, _) = cong(&a);
    let una = a.rows[0].incarnation.send.una;
    let adv = ack_from_b(&a, una + 1460);
    let _ = a.take(&B_TO_A, &adv, Syns::Taken, t);
    let r = &a.rows[0].incarnation;
    assert_eq!(r.state, State::Closing);
    assert_eq!(r.send.una, una + 1460);
    assert_eq!(r.congestion.recovery, Recovery::None);
    assert!(r.congestion.cwnd >= cwnd, "cwnd cut on an advancing ACK");
}

#[test]
fn class_e3_third_duplicate_enters_fast_recovery_in_closing() {
    let (mut a, mut b, segs, t) = closing_pair();
    // B takes everything after the first segment: out of order, so it answers with
    // duplicate ACKs at A's SND.UNA.
    let mut dups = Vec::new();
    for s in &segs[1..] {
        let _ = b.take(&A_TO_B, s, Syns::Taken, t);
        dups.extend(drain(&mut b, t));
    }
    assert!(dups.len() >= 3, "B's duplicate ACKs: {}", dups.len());
    let una = a.rows[0].incarnation.send.una;
    let mut entered = false;
    for d in &dups {
        let _ = a.take(&B_TO_A, d, Syns::Taken, t);
        let r = &a.rows[0].incarnation;
        assert_eq!(r.send.una, una);
        if r.congestion.recovery == Recovery::Fast {
            assert_eq!(r.state, State::Closing);
            entered = true;
            break;
        }
    }
    assert!(entered, "no fast retransmit in CLOSING");
}

/// `close_go_karn_covered`: with Timestamps off, an advancing ACK that does not
/// cover the Karn marker's sequence number leaves the marker active.
#[test]
fn class_a_karn_marker_cleared_only_when_covered() {
    let (mut a, _b, _segs, t) = closing_pair();
    let una = a.rows[0].incarnation.send.una;
    let karn = a.rows[0].incarnation.karn;
    assert!(karn.active, "no Karn marker in flight");
    let ack = una + 1;
    assert!(ack < karn.seq, "the marker is the first segment");
    let adv = ack_from_b(&a, ack);
    let _ = a.take(&B_TO_A, &adv, Syns::Taken, t);
    let r = &a.rows[0].incarnation;
    assert_eq!(r.state, State::Closing);
    assert_eq!(r.send.una, ack);
    assert!(r.karn.active, "the marker was cleared by an ACK below it");
}

/// Witness of `classA_cubic_cw_bound`: a CUBIC CLOSING row that takes an
/// advancing ACK outside fast recovery grows cwnd by at most one SMSS, and
/// neither cuts it nor enters fast recovery (slow start here; the
/// congestion-avoidance arm is bounded by `cubicCaBounds`, open with
/// `cubic_sync`).
#[test]
fn class_a_cubic_advancing_ack_grows_at_most_one_smss() {
    let (mut a, _b, _segs, t) = closing_pair();
    a.rows[0].set_congestion_control(Algorithm::Cubic);
    let (cwnd, ssthresh, _) = cong(&a);
    let mss = a.rows[0].incarnation.congestion.mss;
    let una = a.rows[0].incarnation.send.una;
    let adv = ack_from_b(&a, una + 1460);
    let _ = a.take(&B_TO_A, &adv, Syns::Taken, t);
    let r = &a.rows[0].incarnation;
    assert_eq!(r.state, State::Closing);
    assert_eq!(r.congestion.recovery, Recovery::None);
    let after = r.congestion.cwnd;
    assert!(after >= cwnd, "cwnd cut on an advancing ACK");
    assert!(after <= cwnd + mss, "cwnd grew by more than one SMSS");
    assert_eq!(r.congestion.ssthresh, ssthresh);
}

/// Witness for the scaffold's `classA_cubic_cw_bound_ca` (CLOSING, CUBIC,
/// congestion avoidance; waits on `cubic_sync`): with ssthresh below cwnd and
/// eight segments in flight, advancing ACKs of one SMSS each grow cwnd by at
/// most one SMSS or within the log's second bound, and within its first. The
/// bounds are accumulated as `cubicCaBounds` does from an empty history, so
/// they are at most the log's.
#[test]
fn class_a_cubic_avoidance_ack_stays_within_the_log_bounds() {
    let (mut a, _b, _segs, t) = closing_pair();
    a.rows[0].set_congestion_control(Algorithm::Cubic);
    let mss = a.rows[0].incarnation.congestion.mss;
    a.rows[0].incarnation.congestion.cwnd = 2 * mss;
    a.rows[0].incarnation.congestion.ssthresh = mss;
    let (mut b1, mut b2) = (0u64, 0u64);
    let mut grown = 0;
    for k in 1..=7u64 {
        let before = a.rows[0].incarnation.congestion;
        let una = a.rows[0].incarnation.send.una;
        let adv = ack_from_b(&a, una + mss);
        let _ = a.take(&B_TO_A, &adv, Syns::Taken, t + 10 * k);
        let r = &a.rows[0].incarnation;
        assert_eq!(r.state, State::Closing);
        let after = r.congestion;
        let acked = r.send.una - una;
        assert_eq!(acked, mss);
        assert_ne!(after.recovery, Recovery::Fast);
        if before.recovery != Recovery::Fast && before.ssthresh < before.cwnd {
            let west = b2.max(before.cwnd) + (3 * acked * before.mss).div_ceil(before.cwnd);
            b1 = (b1.max(before.cwnd) + before.mss.div_ceil(2)).max(west);
            b2 = west;
            if before.cwnd < after.cwnd {
                grown += 1;
                assert!(
                    after.cwnd <= before.cwnd + before.mss || after.cwnd <= b2,
                    "{before:?} -> {after:?} {b2}"
                );
                assert!(after.cwnd <= b1, "{before:?} -> {after:?} {b1}");
            }
        }
        if after.cwnd < before.cwnd {
            (b1, b2) = (0, 0);
        }
    }
    assert!(grown > 0, "no avoidance growth");
}

/// A new incarnation starts with no persist probe position (`probe_at`,
/// the octet at SND.UNA a persist probe carried): a position left on the row
/// would make a timeout of the new connection's data at that sequence
/// number count as a persist probe timeout, which RFC 9293 section 3.8.6.1
/// does not treat as loss.
#[test]
fn accept_clears_the_persist_probe_position() {
    let mut a = made(65536, 1000);
    let mut b = made(65536, 900_000);
    b.listen(0, 80, Bound::Any).unwrap();
    b.rows[0].incarnation.retrans.probe_at = 5000;
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
    settle(&mut a, &mut b, 1);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    assert_eq!(b.rows[0].incarnation.retrans.probe_at, u64::MAX);
}
