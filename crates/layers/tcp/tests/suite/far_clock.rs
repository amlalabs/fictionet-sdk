//! A call at `now = u64::MAX` (`FAR`, the never-deadline) runs at
//! `FAR - 1`: no time the host records reads as a disarmed deadline. Before
//! the guard, a zero-window probe sent at clock `FAR` recorded
//! `probe_since = FAR`, which reads as "no probe running".
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::Opens;
use fictionet_layer_tcp::{
    ACK, Arenas, Bound, Config, Conn, Ends, FAR, Memory, NO_RESET, Owed, RESETS, Run, State, Syns,
    Tcp, layout, wire,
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

fn make_host(seed: u32) -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: 1024,
        send_bytes: 1024,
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
    .expect("arenas fit layout")
}

fn settle(a: &mut Host, b: &mut Host, now: u64) {
    let mut out = vec![0u8; 1600];
    loop {
        let mut moved = false;
        while let Some(w) = crate::common::pull(a, &mut out, now) {
            let _ = b.take(&w.1, &out[..w.0], Syns::Taken, now);
            moved = true;
        }
        while let Some(w) = crate::common::pull(b, &mut out, now) {
            let _ = a.take(&w.1, &out[..w.0], Syns::Taken, now);
            moved = true;
        }
        if !moved {
            break;
        }
    }
}

fn establish(seed: u32) -> Host {
    let mut a = make_host(seed);
    let mut b = make_host(seed + 1);
    b.listen(0, 80, Bound::Any).expect("listen");
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 19018,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    settle(&mut a, &mut b, 100);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    a
}

/// The peer acknowledges up to `upto` and closes its window.
fn zero_window_ack(a: &mut Host, upto: u64, now: u64) {
    peer_says(a, 0, upto, 0, &[], now);
}

/// The peer sends `text`, `ahead` octets past its next one, acknowledges up
/// to `upto` and offers `window`.
fn peer_says(a: &mut Host, ahead: u64, upto: u64, window: u16, text: &[u8], now: u64) {
    let net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let out = Outgoing {
        source_port: 80,
        destination_port: 19018,
        sequence: wire(a.rows[0].incarnation.recv.next + ahead),
        acknowledgment: wire(upto),
        flags: ACK,
        window,
        urgent: 0,
        options: Summary::absent(),
    };
    let len = segment::header_len(&net, &out, 0, text.len()).expect("header fits");
    let mut seg = vec![0u8; len];
    seg.extend(text);
    assert!(segment::write(&net, &out, &[], len, &mut seg));
    let _ = a.take(&net, &seg, Syns::Taken, now);
}

/// Data outstanding, a zero-window ACK of part of it, then a send at `FAR`.
#[test]
fn probe_over_outstanding_data_at_far() {
    let mut a = establish(72);
    let _ = crate::common::row_send(&mut a, 0, b"abcdefgh").expect("send");
    let mut buf = [0u8; 256];
    let _ = crate::common::pull(&mut a, &mut buf, 110).expect("data");
    let una = a.rows[0].incarnation.send.una;
    zero_window_ack(&mut a, una + 4, 120);
    assert_eq!(a.rows[0].incarnation.retrans.probe_since, FAR);
    assert!(
        crate::common::pull(&mut a, &mut buf, FAR).is_some(),
        "the probe went at FAR"
    );
    assert_eq!(a.rows[0].now, FAR - 1);
    assert_eq!(a.rows[0].incarnation.retrans.probe_since, FAR - 1);
}

/// Nothing outstanding, a zero window, data queued: the probe goes at `FAR`.
#[test]
fn fresh_probe_at_far() {
    let mut a = establish(74);
    let _ = crate::common::row_send(&mut a, 0, b"data").expect("send");
    let mut buf = [0u8; 256];
    let _ = crate::common::pull(&mut a, &mut buf, 110).expect("data");
    let max = a.rows[0].incarnation.send.max;
    zero_window_ack(&mut a, max, 120);
    let _ = crate::common::row_send(&mut a, 0, b"more").expect("send");
    // A pull with nothing to send arms the persist timer.
    assert!(crate::common::pull(&mut a, &mut buf, 130).is_none());
    assert_ne!(a.rows[0].incarnation.timers.persist, FAR, "persist armed");
    assert!(
        crate::common::pull(&mut a, &mut buf, FAR).is_some(),
        "the probe went at FAR"
    );
    assert_eq!(a.rows[0].now, FAR - 1);
    assert_eq!(a.rows[0].incarnation.retrans.probe_since, FAR - 1);
}

/// A probe goes so late that the clock has no time for the next one. The text
/// that then goes in its place ends the probes, as at any other time.
#[test]
fn text_after_the_last_probe_of_the_clock_ends_the_probes() {
    let mut a = establish(78);
    let mut buf = [0u8; 256];
    let start = FAR - 1500;
    let _ = crate::common::row_send(&mut a, 0, &[7; 100]).expect("send");
    let _ = crate::common::pull(&mut a, &mut buf, start).expect("data");
    let una = a.rows[0].incarnation.send.max;
    // The older segment acknowledges what the window of the newer one holds:
    // SND.WND stays, and the window that is left is closed.
    peer_says(&mut a, 10, una - 100, 100, &[1], start);
    peer_says(&mut a, 0, una, 100, &[1], start);
    let _ = crate::common::row_send(&mut a, 0, &[8; 900]).expect("send");
    while crate::common::pull(&mut a, &mut buf, start).is_some() {}
    let _ = crate::common::pull(&mut a, &mut buf, start + 1000).expect("the probe");
    let row = &mut a.rows[0].incarnation;
    assert_eq!((row.send.window, row.send.max), (0, una));
    assert_eq!((row.retrans.probe_ms, row.timers.persist), (1000, FAR));
    a.rows[0].limit_segment(crate::icmp::Limit::Segment(100), 0, 0);
    let _ = crate::common::pull(&mut a, &mut buf, start + 1100).expect("text");
    let row = &a.rows[0].incarnation;
    // 100 octets less the TCP header and Timestamps.
    assert_eq!((row.send.window, row.send.max), (0, una + 68));
    assert_eq!(row.retrans.probe_ms, 0);
}

/// An arrival at `FAR` steps the connection's clock to `FAR - 1`.
#[test]
fn take_at_far() {
    let mut a = establish(76);
    let max = a.rows[0].incarnation.send.max;
    zero_window_ack(&mut a, max, FAR);
    assert_eq!(a.rows[0].now, FAR - 1);
}
