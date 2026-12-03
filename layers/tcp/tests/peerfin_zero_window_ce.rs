//! Witness that `PeerFinGoLeafResidual.other_fin` is false as typed: it pins the decision's
//! CE flag to `arv.ce && ecnOn c` for every verdict. Under the zero-window allowance
//! (RFC 9293 section 3.10.7.4, first check: RCV.WND = 0, an ACK at RCV.NXT) a CE-marked
//! FIN|ACK is `.outsideWindow` and goes on to the text stage, where the FIN is not taken.
//! The native run ignores the CE mark outside the window (RFC 3168 section 6.1.5,
//! `aogw_ce_untaken`), so ECN-Echo stays off. With `ceHonored = true` the spec's `eceOn`
//! turns on, and `RowMatchesInc.ecn_sync` (`eceOn <-> ece_owed`) fails for the row after.
//! The control: the same CE-marked FIN|ACK with an open window is taken and owes ECN-Echo.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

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
const PEER_ISS: u64 = 5_000_000;
const BYTES: usize = 4096;

fn host(seed: u32) -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: BYTES,
        send_bytes: BYTES,
        runs: runs_for(BYTES),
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

/// A segment from B to A with no options, carrying `text`, IP CE mark `ce`.
fn from_b(a: &mut Host, seq: u64, ack: u64, flags: u8, text: &[u8], ce: bool, now: u64) {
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
    let mut buf = vec![0u8; n + text.len()];
    buf[n..].copy_from_slice(text);
    assert!(segment::write(&BA, &seg, &[], n, &mut buf));
    a.take_with_ce(&BA, &buf, Syns::Taken, ce, now);
}

/// ECN agreed, ESTABLISHED, nothing outstanding; returns the host, our ISS and RCV.NXT
/// (lifted).
fn established() -> (Host, u64, u64) {
    let mut a = host(7);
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
    a.pull(&mut out, 1).expect("SYN");
    let iss = a.rows[0].incarnation.send.iss;
    from_b(&mut a, PEER_ISS, iss + 1, SYN | ACK | ECE, &[], false, 2);
    while a.pull(&mut out, 2).is_some() {}
    let row = &a.rows[0].incarnation;
    assert_eq!(row.state, State::Established);
    assert_eq!(row.agreed.ecn, Ecn::On);
    assert!(!row.ecn.ece_owed);
    let next = row.recv.next;
    (a, iss, next)
}

#[test]
fn zero_window_ce_fin_keeps_ecn_echo_off() {
    let (mut a, iss, mut next) = established();
    let mut out = vec![0u8; 70000];
    let mut now = 3;
    // Fill the receive window in order; the application reads nothing.
    while a.rows[0].receive_window() > 0 {
        let take = a.rows[0].receive_window().min(500) as usize;
        let text = vec![0x55u8; take];
        from_b(&mut a, next, iss + 1, ACK, &text, false, now);
        while a.pull(&mut out, now).is_some() {}
        assert_eq!(a.rows[0].incarnation.recv.next, next + take as u64);
        next += take as u64;
        now += 1;
    }
    assert_eq!(a.rows[0].receive_window(), 0);
    assert!(!a.rows[0].incarnation.ecn.ece_owed);
    // A CE-marked FIN|ACK at RCV.NXT: the zero-window allowance takes its ACK, not its FIN.
    from_b(&mut a, next, iss + 1, FIN | ACK, &[], true, now);
    let row = &a.rows[0].incarnation;
    assert_eq!(row.state, State::Established, "the FIN is not taken");
    assert!(!row.recv.fin);
    assert_eq!(row.recv.next, next);
    assert!(row.ack_owed, "the FIN at the receive edge owes an ACK");
    assert!(
        !row.ecn.ece_owed,
        "the CE mark outside the window is ignored: ECN-Echo stays off"
    );
}

#[test]
fn open_window_ce_fin_owes_ecn_echo() {
    let (mut a, iss, next) = established();
    assert!(a.rows[0].receive_window() > 0);
    from_b(&mut a, next, iss + 1, FIN | ACK, &[], true, 3);
    let row = &a.rows[0].incarnation;
    assert_eq!(row.state, State::CloseWait, "the FIN is taken");
    assert!(row.ecn.ece_owed, "the CE mark in the window is honored");
}
