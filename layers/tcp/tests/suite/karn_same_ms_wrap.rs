//! Karn's marker and 2^32 octets at one clock value.
#![allow(missing_docs, clippy::pedantic, clippy::nursery, dead_code)]

use crate::common::Opens;
use fictionet_layer_tcp::{
    Arenas, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, Run, State, Syns, Tcp, layout,
    runs_for,
};
use fictionet_proto_tcp::segment::Network;

/// A host's arenas in vectors, sized once when it is made.
struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

/// A host of `connections` rows of `receive_bytes` and `send_bytes`, its
/// run tables as large as its buffers can need, its arenas made as `layout`
/// says.
fn made(connections: usize, receive_bytes: usize, send_bytes: usize, seed: u32) -> Host {
    let runs = runs_for(receive_bytes.max(send_bytes));
    made_with_runs(connections, receive_bytes, send_bytes, runs, seed)
}

/// A host of `connections` rows of `receive_bytes` and `send_bytes`, each
/// run table of `runs` places, its arenas made as `layout` says.
fn made_with_runs(
    connections: usize,
    receive_bytes: usize,
    send_bytes: usize,
    runs: usize,
    seed: u32,
) -> Host {
    let config = Config {
        connections,
        receive_bytes,
        send_bytes,
        runs,
        early_runs: runs,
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
    Tcp::new(&config, arenas, key_of(seed)).expect("the arenas fit the layout")
}

/// The ISN key of a host seeded with `seed`.
fn key_of(seed: u32) -> [u8; 32] {
    let mut key = [0; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    key
}

fn host(rows: usize, seed: u32) -> Host {
    made(rows, 4096, 4096, seed)
}

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;

/// Moves every segment each host owes to the other until both are quiet.
/// Answers how many segments went.
fn settle(a: &mut Host, b: &mut Host, now: u64) -> usize {
    let mut out = vec![0u8; 1600];
    let mut count = 0;
    loop {
        let mut moved = false;
        while let Some(w) = crate::common::pull(a, &mut out, now) {
            let net = Network::V4 {
                source: A,
                destination: B,
            };
            assert_eq!(w.1, net);
            let _ = b.take(
                &Network::V4 {
                    source: A,
                    destination: B,
                },
                &out[..w.0],
                Syns::Taken,
                now,
            );
            moved = true;
            count += 1;
        }
        while let Some(w) = crate::common::pull(b, &mut out, now) {
            assert_eq!(
                w.1,
                Network::V4 {
                    source: B,
                    destination: A
                }
            );
            let _ = a.take(
                &Network::V4 {
                    source: B,
                    destination: A,
                },
                &out[..w.0],
                Syns::Taken,
                now,
            );
            moved = true;
            count += 1;
        }
        if !moved {
            return count;
        }
    }
}

fn open_pair() -> (Host, Host) {
    let mut a = host(1, 1000);
    let mut b = host(1, 900_000);
    b.rows[0]
        .open_passive(80, fictionet_layer_tcp::Bound::Any, 1)
        .unwrap();
    let ends = Ends {
        network: Network::V4 {
            source: A,
            destination: B,
        },
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
    assert_eq!(settle(&mut a, &mut b, 1), 3);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    (a, b)
}

/// Karn's marker matches a timed send by its clock (ms) and its last octet mod 2^32. At one
/// clock value the sender can move more than 2^32 octets (every ACK at the same `now`): then
/// an earlier send at that clock occupies the 32-bit position of the timed segment's last
/// octet, so `KarnAfter` (TcpLayerTopRowRecovery) reads it as the timed send.
#[test]
fn karn_timed_position_repeats_within_one_millisecond() {
    let mut a = made(1, 1 << 20, 1 << 20, 1000);
    let mut b = made(1, 1 << 20, 1 << 20, 900_000);
    b.rows[0]
        .open_passive(80, fictionet_layer_tcp::Bound::Any, 1)
        .unwrap();
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A,
                destination: B,
            },
            local_port: 10000,
            remote_port: 80,
        },
        1,
    )
    .unwrap();
    settle(&mut a, &mut b, 1);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    let t = 2;
    let m0 = a.rows[0].incarnation.send.max;
    let chunk = vec![7u8; 1 << 20];
    while a.rows[0].incarnation.send.max < m0 + (1u64 << 32) {
        let _ = crate::common::row_send(&mut a, 0, &chunk).unwrap();
        settle(&mut a, &mut b, t);
        let (x, y) = b.rows[0].readable();
        let k = x.len() + y.len();
        b.rows[0].consume(k);
        settle(&mut a, &mut b, t);
    }
    assert_eq!(
        a.rows[0].incarnation.send.una,
        a.rows[0].incarnation.send.max
    );
    assert!(!a.rows[0].incarnation.karn.active);
    crate::common::row_send(&mut a, 0, &[1; 100]).unwrap();
    let mut out = [0u8; 1600];
    crate::common::pull(&mut a, &mut out, t).unwrap();
    let r = &a.rows[0].incarnation;
    assert!(r.karn.active);
    assert_eq!(r.karn.sent_at, t);
    assert!(r.send.una < r.karn.seq);
    // The octet 2^32 below the timed one went at the same clock, after m0.
    assert!(r.karn.seq - 1 - (1u64 << 32) >= m0);
    println!(
        "m0 {m0} karn.seq {} sent_at {} una {} max {}",
        r.karn.seq, r.karn.sent_at, r.send.una, r.send.max
    );
}
