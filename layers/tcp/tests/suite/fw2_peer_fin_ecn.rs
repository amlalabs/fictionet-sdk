//! Witnesses for the `ecn_sync` proof inside `peerFin_finWait2_procRowOk`: a bare in-order
//! peer FIN on FIN-WAIT-2 (SND.UNA = SND.MAX, our FIN acknowledged) moves the row to
//! TIME-WAIT. The ACK check takes no SACK entry and the FIN starts no duplicate ACK, so the
//! ECN state is `handle_ece`'s: with ECN-Echo and no reduction in this window
//! (SND.UNA >= reduced_until, data end > reduced_until) it cuts once, owes CWR and sets
//! `reduced_until` to the data end (RFC 3168 section 6.1.2); without ECN-Echo it keeps the
//! debt and the marker. TIME-WAIT turns the retransmission timer off (FAR).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::Opens;
use fictionet_layer_tcp::{
    ACK, Arenas, Config, Conn, ECE, Ecn, Ends, FAR, FIN, Memory, NO_RESET, Owed, RESETS, Run, SYN,
    State, Syns, Tcp, layout, runs_for, wire,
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
const AB: Network = Network::V4 {
    source: A,
    destination: B,
};
const BA: Network = Network::V4 {
    source: B,
    destination: A,
};
const PEER_ISS: u64 = 5_000_000;

fn host(bytes: usize, seed: u32) -> Host {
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

/// A segment from B to A with no options and no text.
fn from_b(a: &mut Host, seq: u64, ack: u64, flags: u8, now: u64) {
    let mut out = vec![0u8; 256];
    let seg = Outgoing {
        source_port: 20000,
        destination_port: 10000,
        sequence: wire(seq),
        acknowledgment: wire(ack),
        flags,
        window: u16::MAX,
        urgent: 0,
        options: Summary::absent(),
    };
    let n = segment::header_len(&BA, &seg, 0, 0).expect("header");
    assert!(segment::write(&BA, &seg, &[], n, &mut out[..n]));
    a.take(&BA, &out[..n], Syns::Taken, now);
}

/// ECN agreed, four octets sent and acknowledged without ECN-Echo, CLOSE, our FIN
/// acknowledged: FIN-WAIT-2 with SND.UNA = SND.MAX and no reduction yet.
fn fin_wait_2() -> (Host, u64) {
    let mut a = host(1 << 16, 11);
    let mut out = vec![0u8; 70000];
    a.connect(
        0,
        Ends {
            network: AB,
            local_port: 10000,
            remote_port: 20000,
        },
        1,
    )
    .unwrap();
    a.rows[0].set_timestamps(false);
    a.rows[0].set_ecn(true);
    crate::common::pull(&mut a, &mut out, 1).expect("SYN");
    let iss = a.rows[0].incarnation.send.iss;
    from_b(&mut a, PEER_ISS, iss + 1, SYN | ACK | ECE, 2);
    while crate::common::pull(&mut a, &mut out, 2).is_some() {}
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(a.rows[0].incarnation.agreed.ecn, Ecn::On);
    crate::common::row_send(&mut a, 0, b"data").expect("queued data");
    crate::common::pull(&mut a, &mut out, 3).expect("data");
    from_b(&mut a, PEER_ISS + 1, iss + 5, ACK, 4);
    a.rows[0].close().expect("CLOSE");
    while crate::common::pull(&mut a, &mut out, 5).is_some() {}
    assert_eq!(a.rows[0].incarnation.state, State::FinWait1);
    assert_eq!(a.rows[0].incarnation.send.max, iss + 6);
    from_b(&mut a, PEER_ISS + 1, iss + 6, ACK, 6);
    let row = &a.rows[0].incarnation;
    assert_eq!(row.state, State::FinWait2);
    assert_eq!(row.send.una, row.send.max);
    assert!(!row.ecn.cwr_owed);
    assert!(
        row.ecn.reduced_until < iss + 5,
        "no reduction in this window"
    );
    (a, iss)
}

#[test]
fn fin_wait_2_peer_fin_with_ece_cuts_once_and_enters_time_wait() {
    let (mut a, iss) = fin_wait_2();
    let before = a.rows[0].incarnation.congestion;
    let hold_before = a.rows[0].incarnation.ecn.timer_hold;
    from_b(&mut a, PEER_ISS + 1, iss + 6, FIN | ACK | ECE, 7);
    let row = &a.rows[0].incarnation;
    assert_eq!(row.state, State::TimeWait);
    assert!(row.ecn.cwr_owed, "CWR owed after the cut");
    assert_eq!(row.ecn.reduced_until, iss + 5, "marker at the data end");
    assert!(row.ecn.reduced_until <= row.send.max);
    assert!(
        (row.congestion.cwnd, row.congestion.ssthresh) != (before.cwnd, before.ssthresh)
            || row.ecn.timer_hold != hold_before,
        "the cut is a reduction"
    );
    assert!(!hold_before || row.ecn.timer_hold, "the hold is kept");
    assert_eq!(
        row.timers.retransmit, FAR,
        "TIME-WAIT: retransmission timer off"
    );
    assert_eq!(row.send.una, iss + 6);
}

#[test]
fn fin_wait_2_peer_fin_without_ece_keeps_the_ecn_state() {
    let (mut a, iss) = fin_wait_2();
    let ecn_before = a.rows[0].incarnation.ecn;
    let cong_before = a.rows[0].incarnation.congestion;
    from_b(&mut a, PEER_ISS + 1, iss + 6, FIN | ACK, 7);
    let row = &a.rows[0].incarnation;
    assert_eq!(row.state, State::TimeWait);
    assert_eq!(row.ecn.cwr_owed, ecn_before.cwr_owed);
    assert_eq!(row.ecn.reduced_until, ecn_before.reduced_until);
    assert_eq!(row.ecn.timer_hold, ecn_before.timer_hold);
    assert_eq!(row.congestion.cwnd, cong_before.cwnd);
    assert_eq!(row.congestion.ssthresh, cong_before.ssthresh);
    assert_eq!(row.timers.retransmit, FAR);
}

/// An old ACK (SEG.ACK < SND.UNA) on the peer FIN: the same ECN step.
#[test]
fn fin_wait_2_peer_fin_old_ack_with_ece_cuts_once() {
    let (mut a, iss) = fin_wait_2();
    from_b(&mut a, PEER_ISS + 1, iss + 5, FIN | ACK | ECE, 7);
    let row = &a.rows[0].incarnation;
    assert_eq!(row.state, State::TimeWait);
    assert!(row.ecn.cwr_owed);
    assert_eq!(row.ecn.reduced_until, iss + 5);
}
