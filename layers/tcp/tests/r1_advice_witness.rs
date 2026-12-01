//! R1 (RFC 9293 section 3.8.3 (b)): once R1 is reached for SND.UNA, negative advice
//! goes to IP before each later transmission of it. The row log records advice only
//! at an expiry, so SND.UNA must not go again before the next expiry.
#![allow(
    missing_docs,
    clippy::pedantic,
    clippy::nursery,
    clippy::too_many_arguments
)]

use fictionet_core::layer::Layer;
use fictionet_layer_tcp::{
    ACK, Arenas, Bound, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, Run, State, Syns, Tcp,
    layout, wire,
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

const A_IP: u32 = 0x0a00_0001;
const B_IP: u32 = 0x0a00_0002;

fn make_host(rows: usize, resets: usize, seed: u32) -> Host {
    let config = Config {
        connections: rows,
        receive_bytes: 1024,
        send_bytes: 1024,
        runs: 8,
        resets,
    };
    let need = layout(&config);
    let rows_vec = (0..need.rows)
        .map(|_| {
            Conn::closed(
                vec![0; need.receive_bytes],
                vec![0; need.send_bytes],
                vec![Run::EMPTY; need.runs],
                vec![Run::EMPTY; need.runs],
            )
        })
        .collect();
    let mut key = [0u8; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(
        &config,
        Arenas {
            rows: rows_vec,
            owed: vec![NO_RESET; need.owed],
        },
        key,
    )
    .expect("arenas fit layout")
}

fn settle(a: &mut Host, b: &mut Host, now: u64) {
    let mut out = vec![0u8; 1600];
    loop {
        let mut moved = false;
        while let Some(w) = a.pull(&mut out, now) {
            let _ = b.take(&w.1, &out[..w.0], Syns::Taken, now);
            moved = true;
        }
        while let Some(w) = b.pull(&mut out, now) {
            let _ = a.take(&w.1, &out[..w.0], Syns::Taken, now);
            moved = true;
        }
        if !moved {
            break;
        }
    }
}

fn build_seg(
    net: &Network,
    src_port: u16,
    dst_port: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    window: u16,
    payload: &[u8],
) -> Vec<u8> {
    let out = Outgoing {
        source_port: src_port,
        destination_port: dst_port,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window,
        urgent: 0,
        options: Summary::absent(),
    };
    let hlen = segment::header_len(net, &out, 0, payload.len()).expect("header fits");
    let mut buf = vec![0u8; hlen + payload.len()];
    buf[hlen..].copy_from_slice(payload);
    assert!(segment::write(net, &out, &[], hlen, &mut buf));
    buf
}

fn establish_pair(a: &mut Host, b: &mut Host, row: usize, a_port: u16, b_port: u16, now: u64) {
    b.listen(row, b_port, Bound::Any).expect("listen");
    a.connect(
        row,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: a_port,
            remote_port: b_port,
        },
        now,
    )
    .expect("connect");
    settle(a, b, now);
    assert_eq!(a.rows[row].incarnation.state, State::Established);
    assert_eq!(b.rows[row].incarnation.state, State::Established);
}


fn seq_of(out: &[u8]) -> u32 {
    let ihl = usize::from(out[0] & 0x0f) * 4;
    u32::from_be_bytes([out[ihl + 4], out[ihl + 5], out[ihl + 6], out[ihl + 7]])
}

/// Three timeouts while the link holds the first segment reach R1 (the count
/// survives the first wire send). Three duplicate ACKs after that send must not
/// send SND.UNA again before an expiry logs negative advice after that send.
#[test]
fn r1_reached_while_held_then_duplicate_acks() {
    let mut a = make_host(1, RESETS, 61);
    let mut b = make_host(1, RESETS, 62);
    establish_pair(&mut a, &mut b, 0, 19031, 80, 100);
    // SND.UNA past the initial `recover` so fast retransmit is possible.
    let _ = a.rows[0].send(b"x").expect("warmup send");
    settle(&mut a, &mut b, 105);

    let _ = a.rows[0].send(b"hello world").expect("send");
    a.prepare(110).expect("first segment offered");
    a.deferred(110);
    let una = a.rows[0].incarnation.send.una;
    assert_eq!(a.rows[0].incarnation.send.max, una);
    for k in 1..=fictionet_layer_tcp::R1_RETRANSMISSIONS {
        let at = a.rows[0].incarnation.timers.retransmit;
        a.prepare(at).expect("held segment offered again");
        a.deferred(at);
        assert_eq!(a.rows[0].incarnation.retrans.retransmissions, k);
        assert_eq!(a.rows[0].incarnation.send.max, una);
    }
    assert!(a.take_negative_advice().is_some(), "advice at R1");
    a.unblocked();
    let mut buf = [0u8; 256];
    let t = a.rows[0].now;
    let (n, _) = a.pull(&mut buf, t).expect("first wire send");
    assert_eq!(seq_of(&buf[..n]), wire(una));
    assert_eq!(a.rows[0].incarnation.send.max, una + 11);
    assert_eq!(
        a.rows[0].incarnation.retrans.retransmissions,
        fictionet_layer_tcp::R1_RETRANSMISSIONS
    );
    let expiry = a.rows[0].incarnation.timers.retransmit;

    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let wnd_raw =
        (a.rows[0].incarnation.send.window >> a.rows[0].incarnation.agreed.send_shift) as u16;
    let dup_ack = build_seg(
        &peer_net,
        80,
        19031,
        wire(a.rows[0].incarnation.recv.next),
        wire(una),
        ACK,
        wnd_raw,
        &[],
    );
    for d in 1..=3 {
        let _ = a.take(&peer_net, &dup_ack, Syns::Taken, t + d);
    }
    assert!(t + 3 < expiry, "no expiry between the wire send and the duplicates");
    assert_eq!(a.rows[0].incarnation.send.una, una);
    while let Some((n, _)) = a.pull(&mut buf, t + 3) {
        assert_ne!(
            seq_of(&buf[..n]),
            wire(una),
            "SND.UNA sent again at R1 with no negative advice since its last send"
        );
    }
}
