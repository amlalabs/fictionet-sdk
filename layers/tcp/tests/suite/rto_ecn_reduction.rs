//! RFC 3168 section 6.1.2: the sender reacts to congestion at most once
//! per window of data, and a retransmission timeout counts as that
//! reaction. A SYN that times out in SYN-SENT is such a reduction even
//! though ECN is not agreed yet; when a crossing ECN-setup SYN then turns
//! ECN on, an ECN-Echo on the ACK of our SYN,ACK falls in the same window
//! and must not cut the congestion window a second time.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::FireTimers;
use crate::common::Opens;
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
fn from_b(a: &mut Host, out: &mut [u8], seq: u64, ack: u64, flags: u8, window: u16, now: u64) {
    let seg = Outgoing {
        source_port: 20000,
        destination_port: 10000,
        sequence: wire(seq),
        acknowledgment: wire(ack),
        flags,
        window,
        urgent: 0,
        options: Summary::absent(),
    };
    let n = segment::header_len(&BA, &seg, 0, 0).expect("header");
    assert!(segment::write(&BA, &seg, &[], n, &mut out[..n]));
    a.take(&BA, &out[..n], Syns::Taken, now);
}

/// Active OPEN with ECN; every SYN of A is lost; the SYN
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
    while crate::common::pull(&mut a, &mut out, now).is_some() {}
    assert_eq!(a.rows[0].incarnation.state, State::SynSent);
    let iss = a.rows[0].incarnation.send.iss;

    // The SYN times out: a retransmission timeout in SYN-SENT.
    now = a.rows[0].incarnation.timers.retransmit;
    a.fire_timers(now);
    while crate::common::pull(&mut a, &mut out, now).is_some() {}
    assert_eq!(a.rows[0].incarnation.state, State::SynSent);
    assert_eq!(a.rows[0].incarnation.agreed.ecn, Ecn::Off);

    // B's ECN-setup SYN crosses (RFC 3168 section 6.1.1).
    let peer_iss = 5_000_000;
    now += 1;
    from_b(
        &mut a,
        &mut out,
        peer_iss,
        0,
        SYN | ECE | CWR,
        u16::MAX,
        now,
    );
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(a.rows[0].incarnation.agreed.ecn, Ecn::On);
    while crate::common::pull(&mut a, &mut out, now).is_some() {}
    let before = a.rows[0].incarnation.congestion;

    // B's ACK of the SYN,ACK, with ECN-Echo.
    now += 1;
    from_b(
        &mut a,
        &mut out,
        peer_iss + 1,
        iss + 1,
        ACK | ECE,
        u16::MAX,
        now,
    );
    let row = &a.rows[0];
    assert_eq!(row.incarnation.state, State::Established);
    assert!(
        !row.incarnation.ecn.cwr_owed,
        "the timeout already reduced this window: no CWR is owed"
    );
    assert_eq!(row.incarnation.congestion.ssthresh, before.ssthresh);
    assert_eq!(row.incarnation.congestion.cwnd, before.cwnd);
}

#[test]
fn ece_after_zero_window_timeout_does_not_cut_again() {
    let mut a = host(1 << 16, 8);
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
    let peer_iss = 5_000_000;
    from_b(
        &mut a,
        &mut out,
        peer_iss,
        iss + 1,
        SYN | ACK | ECE,
        u16::MAX,
        2,
    );
    while crate::common::pull(&mut a, &mut out, 2).is_some() {}
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(a.rows[0].incarnation.agreed.ecn, Ecn::On);

    crate::common::row_send(&mut a, 0, b"data").expect("queued data");
    crate::common::pull(&mut a, &mut out, 3).expect("data");
    let ack = iss + 2;
    from_b(&mut a, &mut out, peer_iss + 1, ack, ACK, 0, 4);
    let before = &a.rows[0].incarnation;
    assert_eq!(before.send.window, 0);
    assert_eq!(before.send.una, ack);
    assert!(before.send.una < before.send.max);
    let max = before.send.max;
    let due = before.timers.retransmit;
    assert!(due < u64::MAX);
    let _ = crate::common::pull(&mut a, &mut out, due);
    let timed = &a.rows[0].incarnation;
    assert_eq!(timed.congestion.recover, max - 1);
    let before = timed.congestion;

    from_b(
        &mut a,
        &mut out,
        peer_iss + 1,
        ack,
        ACK | ECE,
        u16::MAX,
        due + 1,
    );
    let after = &a.rows[0].incarnation;
    assert_eq!(after.send.window, u64::from(u16::MAX));
    assert_eq!(after.congestion.cwnd, before.cwnd);
    assert_eq!(after.congestion.ssthresh, before.ssthresh);
    // RFC 3168 section 6.1.2: the timeout reduced the window, so CWR is owed
    // until the first new data after it; none has been sent yet.
    assert!(after.ecn.cwr_owed);
}

fn check_fin_only_ece(first_ack_flags: u8) {
    let mut a = host(1 << 16, 9);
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
    let peer_iss = 5_000_000;
    from_b(
        &mut a,
        &mut out,
        peer_iss,
        iss + 1,
        SYN | ACK | ECE,
        u16::MAX,
        2,
    );
    while crate::common::pull(&mut a, &mut out, 2).is_some() {}
    assert_eq!(a.rows[0].incarnation.agreed.ecn, Ecn::On);
    crate::common::row_send(&mut a, 0, b"data").unwrap();
    crate::common::pull(&mut a, &mut out, 3).expect("data");
    let data_end = a.rows[0].incarnation.send.max;
    from_b(
        &mut a,
        &mut out,
        peer_iss + 1,
        data_end,
        first_ack_flags,
        u16::MAX,
        4,
    );
    let first = &a.rows[0].incarnation;
    if first_ack_flags & ECE == 0 {
        assert!(first.ecn.reduced_until < data_end);
    } else {
        assert_eq!(first.ecn.reduced_until, data_end);
    }
    assert_eq!(first.send.una, data_end);
    a.rows[0].close().unwrap();
    let (len, net) = crate::common::pull(&mut a, &mut out, 5).expect("FIN");
    let fin = segment::decode(&net, &out[..len]).unwrap();
    assert_ne!(fin.fields.flags & fictionet_layer_tcp::FIN, 0);
    assert_eq!(len, usize::from(fin.fields.data_offset) * 4);
    assert_eq!(a.rows[0].incarnation.send.max, data_end + 1);
    from_b(
        &mut a,
        &mut out,
        peer_iss + 1,
        data_end,
        ACK | ECE,
        u16::MAX,
        6,
    );
    assert_eq!(a.rows[0].incarnation.ecn.reduced_until, data_end);
}

#[test]
fn ece_after_fin_only_does_not_cut_the_previous_data_window() {
    check_fin_only_ece(ACK | ECE);
}

#[test]
fn first_ece_after_sending_fin_records_the_data_end() {
    check_fin_only_ece(ACK);
}
