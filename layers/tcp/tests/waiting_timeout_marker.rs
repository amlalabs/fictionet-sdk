//! RFC 3168 section 6.1.2 and the reduction marker on the waiting-first
//! timeout (`backoff_waiting_first`, output.rs). A retransmission timeout
//! while the first SYN or SYN,ACK still waits for the link (SND.MAX = ISS)
//! is logged as `.timerExpired`, so the endpoint log's last reduction is at
//! stream offset 0 and the window counts as reduced until new data is sent.
//! The row writes no marker there: `reduced_until` keeps its value from
//! `EcnState::OFF` (0), below ISS. These runs show the state, with ECN
//! agreed, and the ECN-Echo that follows.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::layer::Layer;
use fictionet_layer_tcp::{
    ACK, Arenas, Bound, CWR, Config, Conn, ECE, Ecn, Ends, FAR, FirstHandoff, Memory, NO_RESET,
    Owed, RESETS, Run, SYN, State, Syns, Tcp, layout, runs_for, wire,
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

/// A segment from B (port 20000) to A (port 10000) with no options and no text.
fn from_b(a: &mut Host, out: &mut [u8], seq: u64, ack: u64, flags: u8, now: u64) {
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

/// The first segment is offered and the link defers it; then its
/// retransmission timer expires while SND.MAX = SND.UNA = ISS.
fn defer_first_and_expire(a: &mut Host, now: u64) -> u64 {
    a.prepare(now).expect("first segment offered");
    a.deferred(now);
    let row = &a.rows[0].incarnation;
    assert_eq!(row.retrans.first_handoff, FirstHandoff::Deferred);
    assert_eq!(row.send.max, row.send.iss);
    assert_eq!(row.send.una, row.send.iss);
    let expiry = row.timers.retransmit;
    assert_ne!(expiry, FAR);
    a.tick(expiry);
    expiry
}

/// Passive open: an ECN-setup SYN turns ECN on in SYN-RECEIVED; the SYN,ACK
/// waits for the link and its timer expires. The log has `.timerExpired`
/// with nothing sent (`lastReductionOffset = some 0`, `sentNew = 0`, so
/// `reducedThisWindow = true`), and the marker covers nothing:
/// SND.UNA = ISS > 0 = reduced_until and data end = ISS > reduced_until.
/// The ECN-Echo on the ACK of the SYN,ACK then cuts the window.
#[test]
fn passive_waiting_syn_ack_timeout_leaves_the_marker_below_iss() {
    let mut a = host(1 << 16, 11);
    let mut out = vec![0u8; 70000];
    a.listen(0, 10000, Bound::Any).unwrap();
    a.rows[0].set_timestamps(false);
    a.rows[0].set_ecn(true);
    let peer_iss = 5_000_000;
    let mut now = 10;
    from_b(&mut a, &mut out, peer_iss, 0, SYN | ECE | CWR, now);
    let row = &a.rows[0].incarnation;
    assert_eq!(row.state, State::SynReceived);
    assert_eq!(row.agreed.ecn, Ecn::On);

    now = defer_first_and_expire(&mut a, now + 1);
    let row = &a.rows[0].incarnation;
    // The ISS is seated when the SYN,ACK is built.
    let iss = row.send.iss;
    assert!(iss > 0);
    assert_eq!(row.state, State::SynReceived);
    assert_eq!(row.agreed.ecn, Ecn::On);
    assert_eq!(row.send.max, iss);
    assert_eq!(row.send.una, iss);
    assert_eq!(
        row.ecn.reduced_until, 0,
        "the waiting timeout writes no marker"
    );
    // The marker does not cover the window the log calls reduced.
    assert!(!(row.send.una < row.ecn.reduced_until));
    assert!(!(row.send.max <= row.ecn.reduced_until));

    // The SYN,ACK goes out; B's ACK of it carries ECN-Echo.
    a.unblocked();
    while a.pull(&mut out, now).is_some() {}
    assert_eq!(a.rows[0].incarnation.send.max, iss + 1);
    assert!(!a.rows[0].incarnation.ecn.cwr_owed);
    now += 1;
    from_b(&mut a, &mut out, peer_iss + 1, iss + 1, ACK | ECE, now);
    let row = &a.rows[0].incarnation;
    assert_eq!(row.state, State::Established);
    assert!(
        row.ecn.cwr_owed,
        "the echo cuts although the log's window is still reduced"
    );
    assert_eq!(row.ecn.reduced_until, iss + 1);
}

/// Active open: the SYN waits for the link and its timer expires in
/// SYN-SENT (ECN not yet agreed, marker stays 0). The ECN-setup SYN,ACK then
/// turns ECN on with nothing new sent, so the log's window is still reduced
/// while the marker covers nothing; an ECN-Echo before any data cuts.
#[test]
fn active_waiting_syn_timeout_then_ecn_setup_syn_ack_leaves_the_marker_below_iss() {
    let mut a = host(1 << 16, 12);
    let mut out = vec![0u8; 70000];
    let ends = Ends {
        network: AB,
        local_port: 10000,
        remote_port: 20000,
    };
    let mut now = 10;
    a.connect(0, ends, now).unwrap();
    a.rows[0].set_timestamps(false);
    a.rows[0].set_ecn(true);

    now = defer_first_and_expire(&mut a, now + 1);
    let row = &a.rows[0].incarnation;
    // The ISS is seated when the SYN is built.
    let iss = row.send.iss;
    assert!(iss > 0);
    assert_eq!(row.state, State::SynSent);
    assert_eq!(row.agreed.ecn, Ecn::Off);
    assert_eq!(row.send.max, iss);
    assert_eq!(
        row.ecn.reduced_until, 0,
        "the waiting timeout writes no marker"
    );

    a.unblocked();
    while a.pull(&mut out, now).is_some() {}
    assert_eq!(a.rows[0].incarnation.send.max, iss + 1);
    let peer_iss = 5_000_000;
    now += 1;
    from_b(&mut a, &mut out, peer_iss, iss + 1, SYN | ACK | ECE, now);
    while a.pull(&mut out, now).is_some() {}
    let row = &a.rows[0].incarnation;
    assert_eq!(row.state, State::Established);
    assert_eq!(row.agreed.ecn, Ecn::On);
    assert_eq!(row.send.una, iss + 1);
    assert_eq!(row.send.max, iss + 1);
    assert_eq!(row.ecn.reduced_until, 0);
    assert!(!row.ecn.cwr_owed);

    // An ECN-Echo before any data is sent.
    now += 1;
    from_b(&mut a, &mut out, peer_iss + 1, iss + 1, ACK | ECE, now);
    let row = &a.rows[0].incarnation;
    assert!(
        row.ecn.cwr_owed,
        "the echo cuts although the log's window is still reduced"
    );
    assert_eq!(row.ecn.reduced_until, iss + 1);
}
