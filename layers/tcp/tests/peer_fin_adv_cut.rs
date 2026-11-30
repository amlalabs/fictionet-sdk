//! Witnesses for `Fld.cong_sync` on an advancing peer FIN with the ECN-Echo cut
//! (`cong_sync_snoc_cwndReduced`, `peerFin_est_bare_adv_cong_sync_any` widened to CLOSE-WAIT
//! and FIN-WAIT-1): the ACK check takes no SACK entry, `handle_ece` cuts once (RFC 3168
//! section 6.1.2), so the record's log ends in the congestion record of the row's values and
//! `cwndReduced`. The row is not in fast recovery, counts no duplicate ACK and owes CWR; the
//! FIN tail keeps the congestion state the ACK check left. One test per state the leaves name:
//! ESTABLISHED (to CLOSE-WAIT), the CLOSE-WAIT duplicate FIN, FIN-WAIT-1 (to CLOSING, and to
//! TIME-WAIT when the ACK covers our FIN).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_layer_tcp::{
    ACK, Arenas, Config, Conn, ECE, Ecn, Ends, FIN, Memory, NO_RESET, Owed, RESETS, Recovery, Run,
    SYN, State, Syns, Tcp, layout, runs_for, wire,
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
const PEER: u64 = 5_000_000;

fn host() -> Host {
    let bytes = 1 << 16;
    let config = Config {
        connections: 1,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs: runs_for(bytes),
        resets: RESETS,
        early_runs: fictionet_layer_tcp::EARLY_RUNS,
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
    key[..4].copy_from_slice(&17u32.to_le_bytes());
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

fn drain(a: &mut Host, now: u64) {
    let mut out = vec![0u8; 70000];
    while a.pull(&mut out, now).is_some() {}
}

/// ESTABLISHED with ECN agreed and `octets` of our data sent, none acknowledged.
fn established(octets: usize) -> (Host, u64) {
    let mut a = host();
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
    drain(&mut a, 1);
    let iss = a.rows[0].incarnation.send.iss;
    from_b(&mut a, PEER, iss + 1, SYN | ACK | ECE, 2);
    drain(&mut a, 2);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(a.rows[0].incarnation.agreed.ecn, Ecn::On);
    if octets > 0 {
        a.rows[0].send(&vec![7u8; octets]).expect("queued");
        drain(&mut a, 3);
        assert_eq!(a.rows[0].incarnation.send.max, iss + 1 + octets as u64);
    }
    (a, iss)
}

/// CLOSE-WAIT (the peer's FIN taken) with `octets` of our data outstanding.
fn close_wait(octets: usize) -> (Host, u64) {
    let (mut a, iss) = established(0);
    from_b(&mut a, PEER + 1, iss + 1, FIN | ACK, 3);
    drain(&mut a, 3);
    assert_eq!(a.rows[0].incarnation.state, State::CloseWait);
    a.rows[0].send(&vec![7u8; octets]).expect("queued");
    drain(&mut a, 4);
    (a, iss)
}

/// FIN-WAIT-1 past our SYN: `octets` of data and our FIN outstanding.
fn fin_wait_1(octets: usize) -> (Host, u64) {
    let (mut a, iss) = established(octets);
    a.rows[0].close().expect("CLOSE");
    drain(&mut a, 4);
    let row = &a.rows[0].incarnation;
    assert_eq!(row.state, State::FinWait1);
    assert_eq!(row.send.max, iss + 2 + octets as u64);
    (a, iss)
}

/// The facts the cut arm reads: no fast recovery, no duplicate ACK, the cut taken (ssthresh
/// lowered, or the timer hold set) and CWR owed, the SMSS kept.
fn assert_cut(a: &Host, before: &fictionet_layer_tcp::Congestion) {
    let row = &a.rows[0].incarnation;
    assert_ne!(row.congestion.recovery, Recovery::Fast);
    assert_eq!(row.congestion.duplicate_acks, 0);
    assert_eq!(row.congestion.mss, before.mss);
    assert!(row.ecn.cwr_owed, "CWR owed after the cut");
    assert!(row.congestion.ssthresh < before.ssthresh || row.ecn.timer_hold);
}

#[test]
fn established_bare_fin_advancing_with_ece_cut_enters_close_wait() {
    let (mut a, iss) = established(100);
    let before = a.rows[0].incarnation.congestion;
    from_b(&mut a, PEER + 1, iss + 51, FIN | ACK | ECE, 5);
    assert_eq!(a.rows[0].incarnation.state, State::CloseWait);
    assert_eq!(a.rows[0].incarnation.send.una, iss + 51);
    assert_cut(&a, &before);
}

#[test]
fn close_wait_dup_fin_advancing_with_ece_cut() {
    let (mut a, iss) = close_wait(100);
    let before = a.rows[0].incarnation.congestion;
    from_b(&mut a, PEER + 2, iss + 51, FIN | ACK | ECE, 5);
    assert_eq!(a.rows[0].incarnation.state, State::CloseWait);
    assert_eq!(a.rows[0].incarnation.send.una, iss + 51);
    assert_cut(&a, &before);
}

#[test]
fn fin_wait_1_bare_fin_advancing_with_ece_cut_enters_closing() {
    let (mut a, iss) = fin_wait_1(100);
    let before = a.rows[0].incarnation.congestion;
    from_b(&mut a, PEER + 1, iss + 51, FIN | ACK | ECE, 5);
    assert_eq!(a.rows[0].incarnation.state, State::Closing);
    assert_eq!(a.rows[0].incarnation.send.una, iss + 51);
    assert_cut(&a, &before);
}

/// The ACK of our data and FIN with ECN-Echo: TIME-WAIT, no recovery, no duplicate counted.
#[test]
fn fin_wait_1_bare_fin_acking_our_fin_with_ece_enters_time_wait() {
    let (mut a, iss) = fin_wait_1(100);
    let before = a.rows[0].incarnation.congestion;
    from_b(&mut a, PEER + 1, iss + 102, FIN | ACK | ECE, 5);
    let row = &a.rows[0].incarnation;
    assert_eq!(row.state, State::TimeWait);
    assert_ne!(row.congestion.recovery, Recovery::Fast);
    assert_eq!(row.congestion.duplicate_acks, 0);
    assert_eq!(row.congestion.mss, before.mss);
}
