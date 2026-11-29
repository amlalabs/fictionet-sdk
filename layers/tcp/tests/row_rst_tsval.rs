//! The TSval of a reset a connection row sends.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_layer_tcp::{
    Arenas, Arrived, Bound, Config, Conn, Memory, NO_RESET, Owed, RESETS, Run, State, Syns, Tcp,
    layout, runs_for,
};
use fictionet_proto_tcp::segment::{self, Decoded, Network, Outgoing, Summary, Timestamps};

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Listeners = [fictionet_layer_tcp::Listener; fictionet_layer_tcp::LISTENERS];
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

fn made(bytes: usize) -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs: runs_for(bytes),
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
    let arenas = Arenas {
        rows,
        owed: vec![NO_RESET; need.owed],
    };
    let mut key = [0; 32];
    key[..4].copy_from_slice(&9u32.to_le_bytes());
    Tcp::new(&config, arenas, key).expect("the arenas fit the layout")
}

const A_TO_B: Network = Network::V4 {
    source: 0x0a00_0001,
    destination: 0x0a00_0002,
};

const F_RST: u8 = 0x04;
const F_SYN: u8 = 0x02;
const F_ACK: u8 = 0x10;

fn from_a(seq: u32, ack: u32, flags: u8, options: Summary) -> Vec<u8> {
    let out = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window: 65535,
        urgent: 0,
        options,
    };
    let header = segment::encode(&A_TO_B, &out, &[]).expect("fits");
    header.bytes[..header.len as usize].to_vec()
}

fn drain(h: &mut Host, now: u64) -> Vec<Decoded> {
    let mut out = vec![0u8; 70000];
    let mut got = Vec::new();
    while let Some((n, net)) = h.pull(&mut out, now) {
        got.push(segment::decode(&net, &out[..n]).expect("own segment decodes"));
        if got.len() > 64 {
            break;
        }
    }
    got
}

fn stamps(value: u32, echo: u32) -> Summary {
    Summary {
        timestamps: Some(Timestamps { value, echo }),
        ..Summary::absent()
    }
}

/// RFC 7323 section 5.4: TSval is the timestamp clock. A passive row in
/// SYN-RECEIVED with Timestamps agreed gets an ACK of ISS, which is not
/// acceptable (RFC 9293 section 3.10.7.4: "<SEQ=SEG.ACK><CTL=RST>"); the
/// reset carries the row's clock one millisecond after its SYN,ACK, not 0.
#[test]
fn syn_received_reset_carries_the_timestamp_clock() {
    let mut b = made(65536);
    b.listen(0, 80, Bound::Any).unwrap();
    b.rows[0].set_timestamps(true);
    let irs = 7000;
    let syn = from_a(irs, 0, F_SYN, stamps(100, 0));
    assert_eq!(b.take(&A_TO_B, &syn, Syns::Taken, 0), Arrived::Row(0));
    let got = drain(&mut b, 0);
    let syn_ack = got
        .iter()
        .find(|d| d.fields.flags & (F_SYN | F_ACK) == F_SYN | F_ACK)
        .expect("a SYN,ACK answers the SYN");
    let iss = syn_ack.fields.sequence;
    let clock = syn_ack.options.timestamps.expect("Timestamps agreed").value;
    let ack = from_a(irs.wrapping_add(1), iss, F_ACK, stamps(101, clock));
    assert_eq!(b.take(&A_TO_B, &ack, Syns::Taken, 1), Arrived::Row(0));
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    let got = drain(&mut b, 1);
    let rst = got
        .iter()
        .find(|d| d.fields.flags & F_RST != 0)
        .expect("the ACK of ISS is answered by a reset");
    assert_eq!(rst.fields.sequence, iss);
    let ts = rst
        .options
        .timestamps
        .expect("the reset carries Timestamps");
    assert_eq!(
        ts.value,
        clock.wrapping_add(1),
        "TSval is the timestamp clock"
    );
    assert_eq!(ts.echo, 101);
}
