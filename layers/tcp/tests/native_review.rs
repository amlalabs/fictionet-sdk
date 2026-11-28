//! Native review (2026-11-28): robustness checks of the TCP layer against a
//! hostile or broken peer. Each test states the property it checks; a
//! failing test is a finding recorded in plans/native-review-20261128.md.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_layer_tcp::{
    Arenas, Bound, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, Run, State, Syns, Tcp,
    layout, runs_for,
};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary, Timestamps};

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
    let arenas = Arenas {
        rows,
        owed: vec![NO_RESET; need.owed],
    };
    let mut key = [0; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(&config, arenas, key).expect("the arenas fit the layout")
}

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;
const A_TO_B: Network = Network::V4 {
    source: A,
    destination: B,
};
const B_TO_A: Network = Network::V4 {
    source: B,
    destination: A,
};

fn settle(a: &mut Host, b: &mut Host, now: u64) -> usize {
    let mut out = vec![0u8; 70000];
    let mut count = 0;
    loop {
        let mut moved = false;
        while let Some(w) = a.pull(&mut out, now) {
            let _ = b.take(&A_TO_B, &out[..w.0], Syns::Taken, now);
            moved = true;
            count += 1;
        }
        while let Some(w) = b.pull(&mut out, now) {
            let _ = a.take(&B_TO_A, &out[..w.0], Syns::Taken, now);
            moved = true;
            count += 1;
        }
        if !moved || count > 10_000 {
            return count;
        }
    }
}

/// A (active, port 10000) and B (passive, port 80), established at `now`,
/// both offering Timestamps when `stamps`.
fn pair_at(stamps: bool, now: u64) -> (Host, Host) {
    let mut a = made(1, 65536, 1000);
    let mut b = made(1, 65536, 900_000);
    b.listen(0, 80, Bound::Any).unwrap();
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, now).unwrap();
    a.rows[0].set_timestamps(stamps);
    b.rows[0].set_timestamps(stamps);
    settle(&mut a, &mut b, now);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    assert_eq!(
        a.rows[0].incarnation.agreed.stamps == fictionet_layer_tcp::Stamps::On,
        stamps
    );
    (a, b)
}

fn seg_bytes(net: &Network, out: &Outgoing, payload: &[u8]) -> Vec<u8> {
    let header = segment::encode(net, out, payload).expect("fits");
    let mut v = header.bytes[..header.len as usize].to_vec();
    v.extend_from_slice(payload);
    v
}

fn stamps(value: u32, echo: u32) -> Summary {
    let mut s = Summary::absent();
    s.timestamps = Some(Timestamps { value, echo });
    s
}

fn drain(b: &mut Host, now: u64) -> Vec<segment::Decoded> {
    let mut out = vec![0u8; 70000];
    let mut got = Vec::new();
    while let Some((n, net)) = b.pull(&mut out, now) {
        got.push(segment::decode(&net, &out[..n]).expect("B's own segment decodes"));
    }
    got
}

const F_SYN: u8 = 0x02;
const F_ACK: u8 = 0x10;

/// A, active from port 10000 to B:80 with Timestamps on, has sent its SYN
/// at `now`: answers A, the SYN's sequence number and its TSval.
fn active_with_stamps(now: u64) -> (Host, u32, u32) {
    let mut a = made(1, 65536, 7);
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, now).unwrap();
    a.rows[0].set_timestamps(true);
    let got = drain(&mut a, now);
    assert_eq!(got.len(), 1);
    assert_eq!(got[0].fields.flags & (F_SYN | F_ACK), F_SYN);
    let ts = got[0]
        .options
        .timestamps
        .expect("the SYN offers Timestamps");
    (a, got[0].fields.sequence, ts.value)
}

fn from_b(seq: u32, ack: u32, flags: u8, options: Summary) -> Outgoing {
    Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window: 65535,
        urgent: 0,
        options,
    }
}

/// A SYN,ACK whose TSecr is not a TSval this end sent (RFC 7323 section
/// 4.1: TSecr echoes a TSval "sent by the remote TCP"; only values from the
/// SYN's TSval up to now were sent). Linux checks it in SYN-SENT
/// (tcp_rcv_synsent_state_process: TSecr outside [retrans_stamp, now] is
/// "PAWSActiveRejected", answered with a reset) because a sample from it is
/// meaningless. Here the connection opens and the echo, 2^30 ms in the
/// past, becomes an RTT sample: the RTO starts at its 60 s ceiling.
#[test]
fn a_syn_ack_echoing_an_unsent_timestamp_does_not_open_the_connection() {
    let now = 5_000;
    let (mut a, iss, tsval) = active_with_stamps(now);
    let echo = tsval.wrapping_sub(1 << 30);
    let syn_ack = seg_bytes(
        &B_TO_A,
        &from_b(
            77_000,
            iss.wrapping_add(1),
            F_SYN | F_ACK,
            stamps(900, echo),
        ),
        &[],
    );
    let _ = a.take(&B_TO_A, &syn_ack, Syns::Taken, now + 20);
    let state = a.rows[0].incarnation.state;
    let rto = a.rows[0].rto_ms();
    assert_ne!(
        state,
        State::Established,
        "the SYN,ACK echoing TSecr {echo:#x} (SYN's TSval {tsval:#x}) opened the \
         connection; RTO now {rto} ms"
    );
}

/// An ACK of new, never retransmitted data whose TSecr is far older than
/// the data (a broken middlebox or peer that rewrites TSecr). Linux
/// prefers the RTT its own clock measured for data sent once over TSecr
/// (tcp_ack_update_rtt: "broken middle-boxes or peers may set TS-ECR to
/// arbitrary values"), and ignores a TSecr of 0. Here the TSecr sample
/// alone drives the estimator, and one such ACK sets the RTO to 60 s:
/// the first loss after it stalls the connection for a minute.
#[test]
fn an_ack_with_a_stale_echo_does_not_inflate_the_rto() {
    let (mut a, b) = pair_at(true, 1_000);
    let before = a.rows[0].rto_ms();
    let _ = a.rows[0].send(b"hello");
    let sent = drain(&mut a, 1_010);
    let data = sent
        .iter()
        .find(|d| d.fields.flags & F_ACK != 0)
        .expect("A sent the text");
    let tsval = data.options.timestamps.expect("stamps on").value;
    let b_tsval = b.rows[0].tx_tsval();
    let ack = seg_bytes(
        &B_TO_A,
        &from_b(
            data.fields.acknowledgment,
            data.fields.sequence.wrapping_add(5),
            F_ACK,
            stamps(b_tsval, tsval.wrapping_sub(1 << 30)),
        ),
        &[],
    );
    let _ = a.take(&B_TO_A, &ack, Syns::Taken, 1_030);
    let after = a.rows[0].rto_ms();
    assert!(
        after < 60_000,
        "a 20 ms exchange with a stale TSecr left the RTO at {after} ms (was {before} ms)"
    );
}

fn from_a(seq: u32, ack: u32, flags: u8, options: Summary) -> Outgoing {
    Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window: 65535,
        urgent: 0,
        options,
    }
}

/// A SYN that also carries FIN, to a listener. No real client sends one:
/// it is a scanner's and filter-evasion probe. Linux drops it in LISTEN
/// (tcp_rcv_state_process, TCP_LISTEN: "if (th->fin) ... goto discard"),
/// as do the BSDs. Here the listener takes it as a SYN, leaves LISTEN for
/// SYN-RECEIVED and answers with a SYN,ACK.
#[test]
fn a_syn_with_fin_to_a_listener_is_dropped() {
    const F_FIN: u8 = 0x01;
    let mut b = made(1, 65536, 9);
    b.listen(0, 80, Bound::Any).unwrap();
    let probe = seg_bytes(
        &A_TO_B,
        &from_a(5_000, 0, F_SYN | F_FIN, Summary::absent()),
        &[],
    );
    let _ = b.take(&A_TO_B, &probe, Syns::Taken, 100);
    let sent = drain(&mut b, 100);
    let state = b.rows[0].incarnation.state;
    assert!(
        state == State::Listen && sent.is_empty(),
        "SYN,FIN to a listener: state {state:?}, {} segment(s) sent, flags {:?}",
        sent.len(),
        sent.iter().map(|d| d.fields.flags).collect::<Vec<_>>()
    );
}
