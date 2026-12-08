//! The send window's right edge is the one the peer offered (RFC 9293
//! section 3.8.6: the window "indicates the range of sequence numbers the
//! sender of the window (the data receiver) is currently prepared to
//! accept"), also when an ACK advances SND.UNA on a segment too old to
//! update the window (section 3.10.7.4, fifth check).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::Opens;
use fictionet_layer_tcp::{
    ACK, Arenas, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, Run, State, Syns, Tcp, layout,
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
const UP: Network = Network::V4 {
    source: A,
    destination: B,
};
const DOWN: Network = Network::V4 {
    source: B,
    destination: A,
};

fn made() -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: 8192,
        send_bytes: 8192,
        runs: 8,
        early_runs: 8,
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
    Tcp::new(
        &config,
        Arenas {
            rows,
            owed: vec![NO_RESET; need.owed],
        },
        [7; 32],
    )
    .expect("the arenas fit the layout")
}

/// A segment from the peer, with no options.
fn from_peer(seq: u32, ack: u32, flags: u8, window: u16, payload: &[u8]) -> Vec<u8> {
    let out = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window,
        urgent: 0,
        options: Summary::absent(),
    };
    let hlen = segment::header_len(&DOWN, &out, 0, payload.len()).expect("header fits");
    let mut buf = vec![0u8; hlen + payload.len()];
    buf[hlen..].copy_from_slice(payload);
    assert!(segment::write(&DOWN, &out, &[], hlen, &mut buf));
    buf
}

/// Every segment the host sends now: (sequence, text length).
fn drain(a: &mut Host, now: u64) -> Vec<(u32, u32)> {
    let mut out = vec![0u8; 1600];
    let mut sent = Vec::new();
    while let Some((n, _)) = crate::common::pull(a, &mut out, now) {
        let d = segment::decode(&UP, &out[..n]).expect("decodes");
        let text = n - 4 * usize::from(d.fields.data_offset);
        sent.push((d.fields.sequence, text as u32));
    }
    sent
}

/// The peer's retransmission of text it sent before carries a new ACK and
/// a window of zero. Its sequence number is below SND.WL1 (a pure ACK
/// further on came first), so the window is not updated from it, yet
/// SND.UNA moves. The right edge the peer offered stays where it was:
/// nothing may go past it.
#[test]
fn una_advanced_by_an_old_segment_keeps_the_offered_edge() {
    let mut a = made();
    let ends = Ends {
        network: UP,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
    let mut out = vec![0u8; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 1).unwrap();
    let syn = segment::decode(&UP, &out[..n]).unwrap();
    let iss = syn.fields.sequence;
    let peer_isn: u32 = 1000;
    // SYN,ACK with no options: send MSS 536, no window scaling.
    let syn_ack = from_peer(peer_isn, iss.wrapping_add(1), 0x12, 1072, &[]);
    let _ = a.take(&DOWN, &syn_ack, Syns::Taken, 1);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    let _ = drain(&mut a, 1);

    // Two segments fill the window of 1072: the edge is ISS + 1 + 1072.
    crate::common::row_send(&mut a, 0, &[9; 4000]).unwrap();
    let sent = drain(&mut a, 2);
    let edge = iss.wrapping_add(1 + 1072);
    for (seq, len) in &sent {
        assert!(seq.wrapping_add(*len).wrapping_sub(iss) <= edge.wrapping_sub(iss));
    }
    assert_eq!(
        sent.iter().map(|(_, l)| *l).sum::<u32>(),
        1072,
        "the window is filled"
    );

    // The peer's text at 1001..1011 is lost on the way. A pure ACK at
    // 1011 (ahead of RCV.NXT, in the window) acknowledges 536 octets and
    // offers 536: the edge stays ISS + 1 + 1072. It updates the window:
    // SND.WL1 = 1011.
    let pure = from_peer(peer_isn + 11, iss.wrapping_add(1 + 536), ACK, 536, &[]);
    let _ = a.take(&DOWN, &pure, Syns::Taken, 3);
    let sent = drain(&mut a, 3);
    assert!(
        sent.iter().all(|(_, l)| *l == 0),
        "no room past the edge: {sent:?}"
    );

    // The peer sends its text at 1001 again, now acknowledging all 1072
    // octets, with a window of zero: it offers the same edge. SEG.SEQ 1001
    // is below SND.WL1 1011, so the window is not taken from it.
    let again = from_peer(peer_isn + 1, edge, ACK, 0, &[5; 10]);
    let _ = a.take(&DOWN, &again, Syns::Taken, 4);
    assert_eq!(a.rows[0].incarnation.send.una as u32, edge);
    let sent = drain(&mut a, 4);
    for (seq, len) in &sent {
        let end = seq.wrapping_add(*len);
        assert!(
            end.wrapping_sub(iss) <= edge.wrapping_sub(iss),
            "data {seq}..{end} past the right edge {edge} the peer offered"
        );
    }
}

/// As above on the header-predicted path: a pure ACK at RCV.NXT, below
/// SND.WL1 (a pure ACK further on came first, its text lost), moves
/// SND.UNA. The window is not taken from it, so nothing may go past the
/// larger of the two edges the peer offered.
#[test]
fn una_advanced_by_a_predicted_old_ack_keeps_the_offered_edge() {
    let mut a = made();
    let ends = Ends {
        network: UP,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
    let mut out = vec![0u8; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 1).unwrap();
    let iss = segment::decode(&UP, &out[..n]).unwrap().fields.sequence;
    let peer_isn: u32 = 1000;
    let syn_ack = from_peer(peer_isn, iss.wrapping_add(1), 0x12, 1072, &[]);
    let _ = a.take(&DOWN, &syn_ack, Syns::Taken, 1);
    let _ = drain(&mut a, 1);
    crate::common::row_send(&mut a, 0, &[9; 4000]).unwrap();
    let _ = drain(&mut a, 2);
    let edge = iss.wrapping_add(1 + 1072);

    // Text 1001..1021 is lost; a pure ACK at 1021 sets SND.WL1 = 1021.
    let ahead = from_peer(peer_isn + 21, iss.wrapping_add(1 + 536), ACK, 536, &[]);
    let _ = a.take(&DOWN, &ahead, Syns::Taken, 3);
    let _ = drain(&mut a, 3);

    // A pure ACK at RCV.NXT = 1001 acknowledges everything and offers 10
    // octets past it.
    let offered = edge.wrapping_add(10);
    let old = from_peer(peer_isn + 1, edge, ACK, 10, &[]);
    let _ = a.take(&DOWN, &old, Syns::Taken, 4);
    assert_eq!(a.rows[0].incarnation.send.una as u32, edge);
    let sent = drain(&mut a, 4);
    for (seq, len) in &sent {
        let end = seq.wrapping_add(*len);
        assert!(
            end.wrapping_sub(iss) <= offered.wrapping_sub(iss),
            "data {seq}..{end} past the right edge {offered} the peer offered"
        );
    }
}
