//! Bounds a peer's segments must not get past, with Linux's choices where
//! the RFC leaves room. Each test failed before the change that bounds what
//! it names.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::Opens;
use fictionet_layer_tcp::{
    Arenas, Bound, Config, Conn, EARLY_RUNS, Memory, NO_RESET, Owed, RESETS, Run, State, Syns, Tcp,
    layout, runs_for,
};
use fictionet_proto_tcp::segment::{self, Decoded, Network, Outgoing, Summary};

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

fn made(connections: usize, bytes: usize, seed: u32) -> Host {
    let config = Config {
        connections,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs: runs_for(bytes),
        early_runs: EARLY_RUNS,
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

/// This host, B.
const B: u32 = 0x0a00_0002;
/// The peer.
const X: u32 = 0x0a00_0063;

const F_SYN: u8 = 0x02;
const F_ACK: u8 = 0x10;

const fn to_b(source: u32) -> Network {
    Network::V4 {
        source,
        destination: B,
    }
}

const fn seg(sport: u16, dport: u16, seq: u32, ack: u32, flags: u8, options: Summary) -> Outgoing {
    Outgoing {
        source_port: sport,
        destination_port: dport,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window: 65535,
        urgent: 0,
        options,
    }
}

fn bytes_of(net: &Network, out: &Outgoing, payload: &[u8]) -> Vec<u8> {
    let header = segment::encode(net, out, payload).expect("fits");
    let mut v = header.bytes[..header.len as usize].to_vec();
    v.extend_from_slice(payload);
    v
}

/// Every segment B sends at `now`, with its text length.
fn drain(h: &mut Host, now: u64) -> Vec<(Decoded, usize)> {
    let mut out = vec![0u8; 70000];
    let mut got = Vec::new();
    while let Some((n, net)) = crate::common::pull(h, &mut out, now) {
        let d = segment::decode(&net, &out[..n]).expect("own segment decodes");
        let text = n - (d.fields.data_offset as usize) * 4;
        got.push((d, text));
        assert!(got.len() < 100_000, "B never stops sending");
    }
    got
}

/// B listening on port 80; X opens a connection to it from port 4000 with
/// `options` on its SYN. Answers B, X's next sequence number and B's.
fn established(options: Summary) -> (Host, u32, u32) {
    let mut b = made(1, 65536, 9);
    b.listen(0, 80, Bound::Any).unwrap();
    let syn = bytes_of(&to_b(X), &seg(4000, 80, 1000, 0, F_SYN, options), &[]);
    let _ = b.take(&to_b(X), &syn, Syns::Taken, 0);
    let got = drain(&mut b, 0);
    assert_eq!(got.len(), 1);
    let iss = got[0].0.fields.sequence;
    let ack = bytes_of(
        &to_b(X),
        &seg(
            4000,
            80,
            1001,
            iss.wrapping_add(1),
            F_ACK,
            Summary::absent(),
        ),
        &[],
    );
    let _ = b.take(&to_b(X), &ack, Syns::Taken, 1);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    let _ = drain(&mut b, 1);
    (b, 1001, iss.wrapping_add(1))
}

/// Out-of-window replies and challenge ACKs share a clock. A challenge
/// attempt also updates that clock if the count limit declines the reply.
#[test]
fn unacceptable_and_challenge_acks_share_pacing() {
    let (mut b, xnext, bnext) = established(Summary::absent());
    b.rows[0].set_challenge_ack_limit(1);
    let out_of_window = bytes_of(
        &to_b(X),
        &seg(
            4000,
            80,
            xnext.wrapping_add(0x4000_0000),
            bnext,
            F_ACK,
            Summary::absent(),
        ),
        &[],
    );
    let challenge = bytes_of(
        &to_b(X),
        &seg(4000, 80, xnext.wrapping_add(1), 0, 0x04, Summary::absent()),
        &[],
    );
    for (now, bytes, expected) in [
        (10, &out_of_window, 1),
        (509, &challenge, 0),
        (510, &challenge, 1),
        (1009, &out_of_window, 0),
        (1010, &challenge, 0),
        (1509, &out_of_window, 0),
        (1510, &challenge, 1),
    ] {
        let _ = b.take(&to_b(X), bytes, Syns::Taken, now);
        assert_eq!(drain(&mut b, now).len(), expected, "at {now} ms");
    }
    assert_eq!(b.rows[0].incarnation.state, State::Established);
}

/// The peer's first SYN arriving again on an ESTABLISHED connection draws at
/// most one ACK a pace of 500 ms, however many copies come (RFC 9293
/// 3.10.7.4, RFC 5961 4.2 and 7; Linux `syn_challenge` through
/// `__tcp_oow_rate_limited`). Each answer can draw the SYN again.
#[test]
fn an_old_syn_again_in_established_is_answered_at_most_once_per_pace() {
    let (mut b, xnext, bnext) = established(Summary::absent());
    let syn = bytes_of(
        &to_b(X),
        &seg(4000, 80, xnext.wrapping_sub(1), 0, F_SYN, Summary::absent()),
        &[],
    );
    for (from, copies) in [(1000, 5), (1500, 5)] {
        let mut answers = 0;
        for ms in from..from + copies {
            let _ = b.take(&to_b(X), &syn, Syns::Taken, ms);
            answers += drain(&mut b, ms).len();
        }
        assert_eq!(answers, 1, "{copies} copies from {from} ms");
    }
    // The connection is still open: the peer's next octets are acknowledged.
    let data = bytes_of(
        &to_b(X),
        &seg(4000, 80, xnext, bnext, F_ACK, Summary::absent()),
        b"next",
    );
    let _ = b.take(&to_b(X), &data, Syns::Taken, 3000);
    let sent = drain(&mut b, 4000);
    assert_eq!(sent.len(), 1);
    assert_eq!(sent[0].0.fields.acknowledgment, xnext.wrapping_add(4));
}

/// The ACK range's low edge is capped at what was ever acknowledged, as
/// Linux's `tcp_ack` (`min(max_window, bytes_acked)`): on a fresh connection
/// a segment whose ACK lies 30000 octets before anything this end sent is
/// dropped with its text, where RFC 5961 section 5.2's SND.UNA - MAX.SND.WND
/// alone took it.
#[test]
fn ack_of_octets_never_sent_is_dropped() {
    let (mut b, xnext, bnext) = established(Summary::absent());
    let s = bytes_of(
        &to_b(X),
        &seg(
            4000,
            80,
            xnext,
            bnext.wrapping_sub(30_000),
            F_ACK,
            Summary::absent(),
        ),
        b"injected",
    );
    let _ = b.take(&to_b(X), &s, Syns::Taken, 5);
    assert_eq!(b.rows[0].recv_buffer.len, 0, "the text was taken");
    // An ACK of what was acknowledged is still taken, with its text.
    let s = bytes_of(
        &to_b(X),
        &seg(4000, 80, xnext, bnext, F_ACK, Summary::absent()),
        b"taken",
    );
    let _ = b.take(&to_b(X), &s, Syns::Taken, 6);
    assert_eq!(b.rows[0].recv_buffer.len, 5);
}

/// Once text was acknowledged the low edge is SND.UNA less the octets
/// acknowledged (when that is within MAX.SND.WND): an ACK of the first
/// octet after the SYN is old but in range, and its text is taken; one
/// below it is not.
#[test]
fn ack_window_low_edge_is_the_first_octet_sent() {
    let (mut b, xnext, bnext) = established(Summary::absent());
    crate::common::row_send(&mut b, 0, &[7u8; 100]).unwrap();
    let _ = drain(&mut b, 2);
    let a = bytes_of(
        &to_b(X),
        &seg(
            4000,
            80,
            xnext,
            bnext.wrapping_add(100),
            F_ACK,
            Summary::absent(),
        ),
        &[],
    );
    let _ = b.take(&to_b(X), &a, Syns::Taken, 3);
    let below = bytes_of(
        &to_b(X),
        &seg(
            4000,
            80,
            xnext,
            bnext.wrapping_sub(1),
            F_ACK,
            Summary::absent(),
        ),
        b"no",
    );
    let _ = b.take(&to_b(X), &below, Syns::Taken, 4);
    assert_eq!(b.rows[0].recv_buffer.len, 0);
    let edge = bytes_of(
        &to_b(X),
        &seg(4000, 80, xnext, bnext, F_ACK, Summary::absent()),
        b"yes",
    );
    let _ = b.take(&to_b(X), &edge, Syns::Taken, 5);
    assert_eq!(b.rows[0].recv_buffer.len, 3);
}
