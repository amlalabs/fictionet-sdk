//! A SYN-SENT row's own reply reset held by the layer below, and the
//! segments the row sends after it (RFC 9293 sections 3.10.7.3 and
//! 3.10.7.4). Two runs of a simultaneous open, every step through the
//! host's entry points so the clause checker can replay them:
//!
//! - the reset a SYN-SENT row owes an unacceptable ACK is deferred
//!   (`Sending::Later`), the peer's SYN crosses at the same clock, and the
//!   row's SYN,ACK goes before that reset;
//! - after the crossing the peer sends its SYN again (outside the window)
//!   before the SYN,ACK goes: the row owes the SYN,ACK and an ACK, and sends
//!   the SYN,ACK alone.
//!
//! Each test asserts what the native host sends, in order, and the row
//! fields the `owed_sync` clause reads.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Address;
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall};
use fictionet_layer_tcp::{
    Arenas, Arrived, Config, Conn, Memory, NO_RESET, Owed, Prepared, RESETS, Run, State, Syns, Tcp,
    layout, runs_for, wire,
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

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;
const B_TO_A: Network = Network::V4 {
    source: B,
    destination: A,
};

const F_SYN: u8 = 0x02;
const F_RST: u8 = 0x04;
const F_ACK: u8 = 0x10;

const IRS: u32 = 5000;

fn made() -> Host {
    let bytes = 65536;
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
    let arenas = Arenas {
        rows,
        owed: vec![NO_RESET; need.owed],
    };
    let mut key = [0; 32];
    key[..4].copy_from_slice(&7u32.to_le_bytes());
    Tcp::new(&config, arenas, key).expect("the arenas fit the layout")
}

fn from_b(seq: u32, ack: u32, flags: u8) -> Vec<u8> {
    let out = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window: 65535,
        urgent: 0,
        options: Summary::absent(),
    };
    let header = segment::encode(&B_TO_A, &out, &[]).expect("fits");
    header.bytes[..header.len as usize].to_vec()
}

/// What the host sent: flags, sequence and acknowledgment numbers.
fn sent(net: &Network, bytes: &[u8]) -> (u8, u32, u32) {
    let d: Decoded = segment::decode(net, bytes).expect("own segment decodes");
    (
        d.fields.flags & (F_SYN | F_RST | F_ACK),
        d.fields.sequence,
        d.fields.acknowledgment,
    )
}

/// Pulls every segment the host owes at `now`, in the order it sends them.
fn drain(h: &mut Host, now: u64) -> Vec<(u8, u32, u32)> {
    let mut got = Vec::new();
    let mut out = [0u8; 1600];
    while let Some((n, net)) = crate::common::pull(h, &mut out, now) {
        got.push(sent(&net, &out[..n]));
        assert!(got.len() < 16);
    }
    got
}

/// A, active from 10.0.0.1:10000 to 10.0.0.2:80 at t=0, its SYN sent.
/// Answers A and its ISS.
fn syn_sent() -> (Host, u32) {
    let mut a = made();
    let call = TcpHostCall::OpenActive {
        row: 0,
        local_address: Address::V4(A.to_be_bytes()),
        local_port: 10000,
        remote_address: Address::V4(B.to_be_bytes()),
        remote_port: 80,
    };
    let answer = a.host_call(0, call);
    assert!(matches!(answer, TcpHostAnswer::Named(_)), "{answer:?}");
    let got = drain(&mut a, 0);
    assert_eq!(got.len(), 1);
    assert_eq!(got[0].0, F_SYN);
    (a, got[0].1)
}

/// Run 1. RFC 9293 section 3.10.7.3: an ACK of ISS in SYN-SENT is
/// answered with <SEQ=SEG.ACK><CTL=RST>, which the host queues with its
/// resets. The layer below defers that reset; the peer's SYN crosses at the
/// same clock and the row goes to SYN-RECEIVED owing its SYN,ACK. The next
/// segments the host sends: the SYN,ACK first, then, once the time moves on,
/// the deferred reset.
#[test]
fn syn_sent_reply_reset_deferred_then_crossing_syn_ack_goes_first() {
    let (mut a, iss) = syn_sent();
    let ack_iss = from_b(IRS, iss, F_ACK);
    assert_eq!(a.take(&B_TO_A, &ack_iss, Syns::Taken, 1), Arrived::Row(0));
    let row = &a.rows[0].incarnation;
    assert_eq!(row.state, State::SynSent);
    assert_eq!(a.owed_len, 1, "the reply reset is in the host's queue");
    // The host chooses that reset and the layer below answers Later.
    assert!(crate::common::prepare(&mut a, 1).is_some());
    assert!(matches!(a.prepared, Prepared::Reset));
    a.deferred_chosen(1);
    assert_eq!(a.owed_len, 1);
    // The peer's SYN crosses at the same clock.
    let syn = from_b(IRS, 0, F_SYN);
    assert_eq!(a.take(&B_TO_A, &syn, Syns::Taken, 1), Arrived::Row(0));
    let row = &a.rows[0].incarnation;
    assert_eq!(row.state, State::SynReceived);
    assert!(row.ack_owed);
    assert_eq!(row.send.next, row.send.iss);
    assert_eq!(wire(row.send.max), iss.wrapping_add(1));
    // The host chooses again at the same clock: the row's SYN,ACK, ahead of
    // the deferred reset.
    let (len, net) = crate::common::prepare(&mut a, 1).expect("a segment is owed");
    assert!(matches!(a.prepared, Prepared::Row(0)));
    let mut out = vec![0u8; len];
    a.write_chosen(1, &mut out);
    assert_eq!(sent(&net, &out), (F_SYN | F_ACK, iss, IRS.wrapping_add(1)));
    let row = &a.rows[0].incarnation;
    assert!(!row.ack_owed, "the SYN,ACK cleared ack_owed");
    assert_eq!(wire(row.send.next), iss.wrapping_add(1));
    assert_eq!(a.owed_len, 1, "the reset is still queued");
    // The reset waits out the time the layer below deferred it at.
    assert!(drain(&mut a, 1).is_empty());
    // Then, at the next time, the reset: <SEQ=ISS><CTL=RST>.
    let rest = drain(&mut a, 2);
    assert_eq!(rest, vec![(F_RST, iss, 0)]);
    assert_eq!(a.owed_len, 0);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
}

/// Run 2. RFC 9293 section 3.10.7.4, first check: after the crossing the
/// peer's SYN arrives again (SEG.SEQ = IRS, before RCV.NXT), an unacceptable
/// segment answered with <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>. The SYN,ACK
/// has not gone yet. The host then sends the SYN,ACK alone, and owes nothing
/// after it.
#[test]
fn crossing_then_resent_syn_sends_the_syn_ack_alone() {
    let (mut a, iss) = syn_sent();
    let syn = from_b(IRS, 0, F_SYN);
    assert_eq!(a.take(&B_TO_A, &syn, Syns::Taken, 1), Arrived::Row(0));
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(a.take(&B_TO_A, &syn, Syns::Taken, 1), Arrived::Row(0));
    let row = &a.rows[0].incarnation;
    assert_eq!(row.state, State::SynReceived);
    assert!(row.ack_owed);
    assert_eq!(a.owed_len, 0);
    let got = drain(&mut a, 1);
    assert_eq!(got, vec![(F_SYN | F_ACK, iss, IRS.wrapping_add(1))]);
    let row = &a.rows[0].incarnation;
    assert!(!row.ack_owed);
    assert_eq!(row.state, State::SynReceived);
    // The peer acknowledges the SYN,ACK: ESTABLISHED, nothing more sent.
    let ack = from_b(IRS.wrapping_add(1), iss.wrapping_add(1), F_ACK);
    assert_eq!(a.take(&B_TO_A, &ack, Syns::Taken, 2), Arrived::Row(0));
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(drain(&mut a, 2), vec![]);
}
