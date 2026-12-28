//! An ACK that advances SND.UNA without passing the SND.WL1/SND.WL2 update
//! test (RFC 9293 section 3.10.7.4) closes the window the sender may use while
//! SND.WND keeps its old value. Text before the edge that ACK offers goes at
//! once, and carries neither ECT nor CWR: "the TCP data sender MUST NOT set
//! either an ECT codepoint or the CWR bit on window probe packets" (RFC 3168
//! section 6.1.6). The CWR stays owed until the first new data sent into an
//! open window.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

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

/// A segment from B to A with no options, carrying `text`.
#[allow(clippy::too_many_arguments)]
fn from_b(
    a: &mut Host,
    out: &mut [u8],
    seq: u64,
    ack: u64,
    flags: u8,
    window: u16,
    text: &[u8],
    now: u64,
) {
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

/// The octets of the first window: three segments of the default 536-octet MSS (no MSS option).
const W: u16 = 3 * 536;

/// A full window of new data with ECT; the peer's segment ahead of RCV.NXT is adopted (SND.WL1
/// moves past RCV.NXT); the peer's older data then acknowledges everything with ECN-Echo and
/// offers `W`, but SEG.SEQ < SND.WL1, so SND.WND stays and none of the last window taken
/// is left; the ECN-Echo reduces the congestion window and owes a CWR. Answers the host, SND.UNA
/// and RCV.NXT of the peer's data.
fn after_older_ack() -> (Host, u64) {
    let mut a = host(1 << 16, 21);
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
    let peer_iss: u64 = 5_000_000;
    from_b(
        &mut a,
        &mut out,
        peer_iss,
        iss + 1,
        SYN | ACK | ECE,
        W,
        &[],
        2,
    );
    while crate::common::pull(&mut a, &mut out, 2).is_some() {}
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(a.rows[0].incarnation.agreed.ecn, Ecn::On);

    // 1. A full window of new data, with ECT.
    let data = vec![b'd'; usize::from(W)];
    assert_eq!(
        crate::common::row_send(&mut a, 0, &data).unwrap(),
        data.len()
    );
    let una = a.rows[0].incarnation.send.una;
    assert_eq!(
        a.rows[0].tx_tos(una, 1, ACK) & 3,
        2,
        "new data goes with ECT(0)"
    );
    while crate::common::pull(&mut a, &mut out, 3).is_some() {}
    let max = a.rows[0].incarnation.send.max;
    assert_eq!(max, iss + 1 + u64::from(W));

    // 2. The peer's segment at RCV.NXT + 100 is adopted: SND.WL1 moves to it.
    let q = peer_iss + 1;
    from_b(&mut a, &mut out, q + 100, iss + 1, ACK, W, &[b'p'; 10], 4);
    while crate::common::pull(&mut a, &mut out, 4).is_some() {}
    assert_eq!(a.rows[0].incarnation.send.window, u64::from(W));

    // 3. The peer's data at RCV.NXT acknowledges SND.MAX with ECN-Echo.
    // SEG.SEQ < SND.WL1: no window update, the ACK takes W octets off the
    // usable window.
    from_b(&mut a, &mut out, q, max, ACK | ECE, W, &[b'o'; 10], 5);
    {
        let row = &a.rows[0].incarnation;
        assert_eq!(row.send.una, max);
        assert_eq!(row.send.window, 0, "the usable window is closed");
        assert!(row.ecn.cwr_owed, "the ECN-Echo reduced the window");
    }
    while crate::common::pull(&mut a, &mut out, 5).is_some() {}
    (a, max)
}

/// The older segment offers a window ahead of what it acknowledges: new text goes at once by
/// SND.WND (RFC 9293 section 3.10.7.4), still with neither ECT nor CWR.
#[test]
fn text_before_the_edge_an_older_ack_offers_goes_at_once() {
    let (mut a, max) = after_older_ack();
    let mut out = vec![0u8; 70000];
    crate::common::row_send(&mut a, 0, b"more").unwrap();
    assert_eq!(a.rows[0].tx_tos(max, 4, ACK) & 3, 0, "no ECT");
    let (len, net) = crate::common::pull(&mut a, &mut out, 6).expect("the text");
    let sent = segment::decode(&net, &out[..len]).unwrap();
    assert_eq!(len - usize::from(sent.fields.data_offset) * 4, 4);
    assert_eq!(u64::from(sent.fields.sequence), max & 0xffff_ffff);
    assert_eq!(sent.fields.flags & CWR, 0, "no CWR");
}
