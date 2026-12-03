//! Witness for `TcpLayerTopEmitSendHSackFill.sackBlocks_of_ctx` (SackOptionOk,
//! RFC 2018 sections 4 and 8): after an out-of-order FIN is kept, a later
//! out-of-order data segment wholly past that FIN is the newest segment
//! received (`sackTrigger`, taken: in window, verdict accept, action process),
//! but the ACK it draws reports only the old run in its first SACK block.
#![allow(missing_docs, clippy::pedantic, clippy::nursery, dead_code, unused_imports)]

use fictionet_layer_tcp::{
    Arenas, Arrived, Bound, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, Run, State, Syns,
    Tcp, layout, runs_for, wire,
};
use fictionet_proto_tcp::segment::{
    self, Network, Outgoing, Permitted, SackBlock, Summary, Timestamps,
};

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

fn outgoing(seq: u32, ack: u32, flags: u8, window: u16, options: Summary) -> Outgoing {
    Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window,
        urgent: 0,
        options,
    }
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

const F_FIN: u8 = 0x01;
#[allow(dead_code)]
const F_SYN: u8 = 0x02;
const F_RST: u8 = 0x04;
const F_PSH: u8 = 0x08;
const F_ACK: u8 = 0x10;


#[test]
fn sack_first_block_misses_newest_segment_past_kept_fin() {
    let (mut a, mut b) = pair_at(false, 1);
    assert_eq!(b.rows[0].incarnation.agreed.sack, fictionet_layer_tcp::Sack::On);
    let _ = a;
    let now = 1u64;
    let rn = wire(b.rows[0].incarnation.recv.next);
    let sn = wire(b.rows[0].incarnation.send.next);
    // 1. Five octets at RCV.NXT+10 with FIN: held, FIN kept at RCV.NXT+15.
    let s1 = seg_bytes(&A_TO_B, &outgoing(rn.wrapping_add(10), sn, F_ACK | F_FIN, 65535, Summary::absent()), &[1u8; 5]);
    let _ = b.take(&A_TO_B, &s1, Syns::Taken, now);
    let first = drain(&mut b, now);
    for d in &first {
        println!("after 1: seq={} ack={} flags={:#x} sack={:?}", d.fields.sequence, d.fields.acknowledgment, d.fields.flags, &d.options.sack[..d.options.sack_len as usize]);
    }
    println!("early_fin-next={} early_last={} early.len={}",
        b.rows[0].incarnation.recv_cold.early_fin.wrapping_sub(b.rows[0].incarnation.recv.next),
        b.rows[0].incarnation.recv_cold.early_last, b.rows[0].early.len);
    // 2. Five octets at RCV.NXT+20, inside the window, past the kept FIN.
    let s2 = seg_bytes(&A_TO_B, &outgoing(rn.wrapping_add(20), sn, F_ACK, 65535, Summary::absent()), &[2u8; 5]);
    let _ = b.take(&A_TO_B, &s2, Syns::Taken, now);
    println!("window edge-next={}", b.rows[0].incarnation.recv.edge - b.rows[0].incarnation.recv.next);
    let second = drain(&mut b, now);
    assert!(!second.is_empty(), "segment 2 draws an ACK");
    for d in &second {
        let blocks = &d.options.sack[..d.options.sack_len as usize];
        println!("after 2: seq={} ack={} flags={:#x} sack={:?}", d.fields.sequence, d.fields.acknowledgment, d.fields.flags, blocks);
        assert_eq!(d.fields.acknowledgment, rn);
        let first = blocks[0];
        let off_l = first.left.wrapping_sub(rn);
        let off_r = first.right.wrapping_sub(rn);
        println!("first block, offsets from RCV.NXT: [{off_l}, {off_r})");
        // SackOptionOk's first-block rule for the trigger (segment 2, not
        // advancing the ACK) needs RCV.NXT+20 in the first block.
        assert!(!(off_l <= 20 && 20 < off_r), "first block covers the newest segment");
    }
}
