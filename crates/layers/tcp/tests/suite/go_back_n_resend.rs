//! Two hosts joined back to back: the handshake, text both ways, its
//! acknowledgments, and the close.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::FireTimers;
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
    let mut a = made(1, 8192, 8192, 1000);
    let mut b = made(1, 8192, 8192, 900_000);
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

fn seq_of(out: &[u8]) -> u32 {
    u32::from_be_bytes([out[4], out[5], out[6], out[7]])
}

fn deliver(to: &mut Host, from_a: bool, seg: &[u8], now: u64) {
    let net = if from_a {
        Network::V4 {
            source: A,
            destination: B,
        }
    } else {
        Network::V4 {
            source: B,
            destination: A,
        }
    };
    let _ = to.take(&net, seg, Syns::Taken, now);
}

/// RetransmitTimingOk (hstream_obl.retxTim_new) against go-back-N after a
/// timeout: segment 1 at t=10, segment 2 at t=900, both lost; the RTO
/// resends segment 1; its ACK moves SND.UNA to segment 2 while SND.NXT is
/// below SND.MAX, and segment 2 goes again at once, well before its own
/// last send plus RTO, with no loss episode, no PMTU drop and no SYN.
#[test]
fn go_back_n_resends_a_later_segment_before_its_own_rto() {
    let (mut a, mut b) = open_pair();
    a.rows[0].set_nagle(false);
    let mut out = vec![0u8; 1600];
    crate::common::row_send(&mut a, 0, &[1; 1460]).unwrap();
    let w1 = crate::common::pull(&mut a, &mut out, 10).expect("segment 1");
    let s1 = seq_of(&out[..w1.0]);
    crate::common::row_send(&mut a, 0, &[2; 1460]).unwrap();
    let w2 = crate::common::pull(&mut a, &mut out, 900).expect("segment 2");
    let s2 = seq_of(&out[..w2.0]);
    assert_eq!(s2, s1.wrapping_add(1460));
    let rto = a.rows[0].incarnation.timers.retransmit;
    eprintln!("seg1 {s1} at 10, seg2 {s2} at 900, retransmit deadline {rto}");
    a.fire_timers(rto);
    let r = crate::common::pull(&mut a, &mut out, rto).expect("timeout resend");
    let resent = out[..r.0].to_vec();
    eprintln!(
        "timeout resend seq {} len {} at {rto}",
        seq_of(&resent),
        r.0
    );
    assert_eq!(seq_of(&resent), s1);
    deliver(&mut b, true, &resent, rto);
    // The peer's ACK of segment 1 (immediately or at its delayed-ACK time).
    let mut t = rto;
    let ack = loop {
        if let Some(w) = crate::common::pull(&mut b, &mut out, t) {
            break out[..w.0].to_vec();
        }
        t += 10;
        b.fire_timers(t);
        assert!(t < rto + 1000, "no ACK from the peer");
    };
    deliver(&mut a, false, &ack, t);
    eprintln!(
        "ACK at {t}: SND.UNA {} SND.NXT {} SND.MAX {}",
        a.rows[0].incarnation.send.una,
        a.rows[0].incarnation.send.next,
        a.rows[0].incarnation.send.max
    );
    let g = crate::common::pull(&mut a, &mut out, t).expect("go-back-N resend of segment 2");
    let again = seq_of(&out[..g.0]);
    eprintln!(
        "resend seq {again} at {t}; segment 2 last sent at 900, RTO then {}",
        rto - 10
    );
    assert_eq!(again, s2);
    assert!(
        t < 900 + 1000,
        "resent before its last send plus the minimum RTO"
    );
}
