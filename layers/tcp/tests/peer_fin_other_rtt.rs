//! Witnesses for `other_fin`'s `RtoEst c' inc'` (the general peer-FIN receive: text with the
//! FIN, or a FIN held beyond RCV.NXT): the receive tail keeps the RTT state the ACK check left
//! (`c'.rtt = c2.rtt`). Each test runs two identical hosts to the same arrival time; one takes
//! a bare ACK with the same SEG.ACK (the ACK check alone, nothing for the tail to change), the
//! other the text and FIN; the estimator (smoothed RTT and RTO) must agree. Cases: ESTABLISHED
//! and FIN-WAIT-1 past our SYN with an advancing ACK that takes a sample, FIN-WAIT-2 (nothing
//! new acknowledged), a FIN held beyond RCV.NXT, and FIN-WAIT-1 with our SYN unacknowledged
//! (the ACK of our SYN ends the handshake's RTT state, RFC 6298 section 5.7).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_interface_streams::tcp::{TcpBound, TcpHostAnswer, TcpHostCall, TcpName};
use fictionet_layer_tcp::{
    ACK, Arenas, Config, Conn, ECE, Ecn, Ends, FIN, Memory, NO_RESET, Owed, RESETS, Run, SYN,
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
fn from_b(a: &mut Host, seq: u64, ack: u64, flags: u8, text: &[u8], now: u64) {
    let mut out = vec![0u8; 2048];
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
    let n = segment::header_len(&BA, &seg, 0, text.len()).expect("header");
    out[n..n + text.len()].copy_from_slice(text);
    assert!(segment::write(
        &BA,
        &seg,
        &[],
        n,
        &mut out[..n + text.len()]
    ));
    a.take(&BA, &out[..n + text.len()], Syns::Taken, now);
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
    from_b(&mut a, PEER, iss + 1, SYN | ACK | ECE, &[], 2);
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

/// FIN-WAIT-2: our data and FIN acknowledged, nothing outstanding.
fn fin_wait_2() -> (Host, u64) {
    let (mut a, iss) = fin_wait_1(100);
    from_b(&mut a, PEER + 1, iss + 102, ACK, &[], 5);
    drain(&mut a, 5);
    assert_eq!(a.rows[0].incarnation.state, State::FinWait2);
    (a, iss)
}

fn same_rtt(a: &Host, b: &Host) {
    let (x, y) = (&a.rows[0].incarnation, &b.rows[0].incarnation);
    assert_eq!(x.rtt.smoothed_rtt(), y.rtt.smoothed_rtt());
    assert_eq!(x.rtt.rto(), y.rtt.rto());
}

#[test]
fn established_text_and_fin_keep_the_ack_checks_rtt() {
    let (mut a, iss) = established(100);
    let (mut b, _) = established(100);
    from_b(&mut a, PEER + 1, iss + 101, ACK, &[], 40);
    from_b(&mut b, PEER + 1, iss + 101, FIN | ACK, b"text", 40);
    assert_eq!(b.rows[0].incarnation.state, State::CloseWait);
    assert_eq!(
        b.rows[0].incarnation.recv.next,
        a.rows[0].incarnation.recv.next + 5,
        "text and FIN taken"
    );
    assert!(
        a.rows[0].incarnation.rtt.smoothed_rtt().is_some(),
        "a sample"
    );
    same_rtt(&a, &b);
}

#[test]
fn fin_wait_1_text_and_fin_keep_the_ack_checks_rtt() {
    let (mut a, iss) = fin_wait_1(100);
    let (mut b, _) = fin_wait_1(100);
    from_b(&mut a, PEER + 1, iss + 101, ACK, &[], 40);
    from_b(&mut b, PEER + 1, iss + 101, FIN | ACK, b"text", 40);
    assert_eq!(b.rows[0].incarnation.state, State::Closing);
    same_rtt(&a, &b);
}

#[test]
fn fin_wait_2_text_and_fin_keep_the_rtt() {
    let (mut a, iss) = fin_wait_2();
    let (mut b, _) = fin_wait_2();
    from_b(&mut a, PEER + 1, iss + 102, ACK, &[], 40);
    from_b(&mut b, PEER + 1, iss + 102, FIN | ACK, b"text", 40);
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
    same_rtt(&a, &b);
}

#[test]
fn held_fin_beyond_rcv_nxt_keeps_the_ack_checks_rtt() {
    let (mut a, iss) = established(100);
    let (mut b, _) = established(100);
    from_b(&mut a, PEER + 1, iss + 101, ACK, &[], 40);
    from_b(&mut b, PEER + 3, iss + 101, FIN | ACK, b"te", 40);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    assert_eq!(
        b.rows[0].incarnation.recv.next, a.rows[0].incarnation.recv.next,
        "text and FIN held beyond RCV.NXT"
    );
    assert!(b.rows[0].early.len > 0, "the text is on the board");
    same_rtt(&a, &b);
}

/// Passive OPEN, the peer's SYN, CLOSE in SYN-RECEIVED: FIN-WAIT-1 at SND.UNA = ISS.
fn fin_wait_1_at_iss() -> (Host, u64) {
    let mut a = host();
    let mut out = [0u8; 0];
    let name = match a.host_call(
        0,
        TcpHostCall::OpenPassive {
            row: 0,
            local_port: 10000,
            bound: TcpBound::Any,
        },
        &[],
        &mut out,
    ) {
        TcpHostAnswer::Named(n) => n,
        other => panic!("passive OPEN answered {other:?}"),
    };
    from_b(&mut a, PEER, 0, SYN, &[], 1);
    drain(&mut a, 1);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    let answer = a.host_call(
        2,
        TcpHostCall::Close {
            name: TcpName {
                row: name.row,
                generation: name.generation,
            },
        },
        &[],
        &mut out,
    );
    assert!(matches!(answer, TcpHostAnswer::Taken), "{answer:?}");
    drain(&mut a, 2);
    let row = &a.rows[0].incarnation;
    assert_eq!(row.state, State::FinWait1);
    assert_eq!(row.send.una, row.send.iss);
    let iss = row.send.iss;
    (a, iss)
}

#[test]
fn fin_wait_1_at_iss_text_and_fin_keep_the_ack_checks_rtt() {
    let (mut a, iss) = fin_wait_1_at_iss();
    let (mut b, _) = fin_wait_1_at_iss();
    from_b(&mut a, PEER + 1, iss + 1, ACK, &[], 40);
    from_b(&mut b, PEER + 1, iss + 1, FIN | ACK, b"text", 40);
    assert_eq!(b.rows[0].incarnation.state, State::Closing);
    same_rtt(&a, &b);
}
