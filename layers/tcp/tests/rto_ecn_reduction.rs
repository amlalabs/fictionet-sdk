//! RFC 3168 section 6.1.2: the sender reacts to congestion at most once
//! per window of data, and a retransmission timeout counts as that
//! reaction. A SYN that times out in SYN-SENT is such a reduction even
//! though ECN is not agreed yet; when a crossing ECN-setup SYN then turns
//! ECN on, an ECN-Echo on the ACK of our SYN,ACK falls in the same window
//! and must not cut the congestion window a second time.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_layer_tcp::{
    ACK, Arenas, CWR, Config, Conn, ECE, Ecn, Ends, Memory, NO_RESET, Owed, RESETS, Run, SYN,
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

fn host(bytes: usize, seed: u32) -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs: runs_for(bytes),
        resets: RESETS,
    };
    let need = layout(&config);
    let rows = (0..need.rows)
        .map(|_| {
            Conn::closed(
                vec![0; need.receive_bytes],
                vec![0; need.send_bytes],
                vec![Run::EMPTY; need.runs],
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
fn from_b(a: &mut Host, out: &mut [u8], seq: u64, ack: u64, flags: u8, now: u64) {
    let seg = Outgoing {
        source_port: 20000,
        destination_port: 10000,
        sequence: wire(seq),
        acknowledgment: wire(ack),
        flags,
        window: 65535,
        urgent: 0,
        options: Summary::absent(),
    };
    let n = segment::header_len(&BA, &seg, 0, 0).expect("header");
    assert!(segment::write(&BA, &seg, &[], n, &mut out[..n]));
    a.take(&BA, &out[..n], Syns::Taken, now);
}

/// The posted run: active OPEN with ECN; every SYN of A is lost; the SYN
/// times out in SYN-SENT; B's ECN-setup SYN crosses; A sends its SYN,ACK;
/// B's ACK of it carries ECN-Echo.
#[test]
fn ece_after_syn_timeout_in_the_same_window_does_not_cut_again() {
    let mut a = host(1 << 16, 7);
    let mut out = vec![0u8; 70000];
    let ends = Ends {
        network: AB,
        local_port: 10000,
        remote_port: 20000,
    };
    let mut now = 1;
    a.connect(0, ends, now).unwrap();
    a.rows[0].set_timestamps(false);
    a.rows[0].set_ecn(true);
    while a.pull(&mut out, now).is_some() {}
    assert_eq!(a.rows[0].incarnation.state, State::SynSent);
    let iss = a.rows[0].incarnation.send.iss;

    // The SYN times out: a retransmission timeout in SYN-SENT.
    now = a.rows[0].incarnation.timers.retransmit;
    a.tick(now);
    while a.pull(&mut out, now).is_some() {}
    assert_eq!(a.rows[0].incarnation.state, State::SynSent);
    assert_eq!(a.rows[0].incarnation.agreed.ecn, Ecn::Off);

    // B's ECN-setup SYN crosses (RFC 3168 section 6.1.1).
    let peer_iss = 5_000_000;
    now += 1;
    from_b(&mut a, &mut out, peer_iss, 0, SYN | ECE | CWR, now);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(a.rows[0].incarnation.agreed.ecn, Ecn::On);
    while a.pull(&mut out, now).is_some() {}
    let before = a.rows[0].incarnation.congestion;

    // B's ACK of the SYN,ACK, with ECN-Echo.
    now += 1;
    from_b(&mut a, &mut out, peer_iss + 1, iss + 1, ACK | ECE, now);
    let row = &a.rows[0];
    assert_eq!(row.incarnation.state, State::Established);
    assert!(
        !row.incarnation.ecn.cwr_owed,
        "the timeout already reduced this window: no CWR is owed"
    );
    assert_eq!(row.incarnation.congestion.ssthresh, before.ssthresh);
    assert_eq!(row.incarnation.congestion.cwnd, before.cwnd);
}
