//! Two hosts joined back to back: the handshake, text both ways, its
//! acknowledgments, and the close.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_layer_tcp::{Arrived, Conn, Ends, State, Tcp};
use fictionet_proto_tcp::segment::Network;

type Host = Tcp<Vec<u8>, Vec<Conn<Vec<u8>>>>;

fn host(rows: usize, seed: u32) -> Host {
    let rows = (0..rows)
        .map(|_| Conn::closed(vec![0; 4096], vec![0; 4096]))
        .collect();
    Tcp::new(rows, seed)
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
        while let Some(w) = a.pull(&mut out, now) {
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
                now,
            );
            moved = true;
            count += 1;
        }
        while let Some(w) = b.pull(&mut out, now) {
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
    b.rows[0].open_passive(80).unwrap();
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
    assert_eq!(a.rows[0].state, State::Established);
    assert_eq!(b.rows[0].state, State::Established);
    (a, b)
}

#[test]
fn handshake_text_and_close() {
    let (mut a, mut b) = open_pair();
    assert_eq!(a.rows[0].send(&[7; 64]).unwrap(), 64);
    assert_eq!(settle(&mut a, &mut b, 2), 2);
    let (x, y) = b.rows[0].readable();
    assert_eq!(x.len() + y.len(), 64);
    b.rows[0].consume(64);
    assert_eq!(a.rows[0].send_queue(), 0);
    a.rows[0].close().unwrap();
    settle(&mut a, &mut b, 3);
    assert_eq!(a.rows[0].state, State::FinWait2);
    assert_eq!(b.rows[0].state, State::CloseWait);
    b.rows[0].close().unwrap();
    settle(&mut a, &mut b, 4);
    assert_eq!(a.rows[0].state, State::TimeWait);
    assert_eq!(b.rows[0].state, State::Closed);
    a.tick(4 + 2 * 60_000);
    assert_eq!(a.rows[0].state, State::Closed);
}

#[test]
fn bulk_both_ways() {
    let (mut a, mut b) = open_pair();
    let mut got = 0;
    for round in 0..200u64 {
        let now = 2 + round;
        let data: Vec<u8> = (0..1000).map(|i| (i as u64 + round) as u8).collect();
        let n = a.rows[0].send(&data).unwrap();
        assert!(n > 0);
        settle(&mut a, &mut b, now);
        let (x, y) = b.rows[0].readable();
        let k = x.len() + y.len();
        got += k;
        b.rows[0].consume(k);
        settle(&mut a, &mut b, now);
    }
    assert_eq!(got, 200 * 1000);
}

#[test]
fn segment_for_no_connection_is_reset() {
    let mut a = host(1, 5);
    let mut b = host(1, 7);
    let ends = Ends {
        network: Network::V4 {
            source: A,
            destination: B,
        },
        local_port: 10000,
        remote_port: 81,
    };
    a.connect(0, ends, 1).unwrap();
    let mut out = vec![0u8; 1600];
    let w = a.pull(&mut out, 1).unwrap();
    assert_eq!(
        b.take(
            &Network::V4 {
                source: A,
                destination: B
            },
            &out[..w.0],
            1
        ),
        Arrived::Closed
    );
    let w = b.pull(&mut out, 1).unwrap();
    a.take(
        &Network::V4 {
            source: B,
            destination: A,
        },
        &out[..w.0],
        1,
    );
    assert_eq!(a.rows[0].state, State::Closed);
}

#[test]
fn lost_segment_is_sent_again() {
    let (mut a, mut b) = open_pair();
    a.rows[0].send(&[1; 100]).unwrap();
    let mut out = vec![0u8; 1600];
    assert!(a.pull(&mut out, 2).is_some());
    let wake = a.earliest();
    assert!(wake > 2 && wake < u64::MAX);
    a.tick(wake);
    settle(&mut a, &mut b, wake);
    let (x, y) = b.rows[0].readable();
    assert_eq!(x.len() + y.len(), 100);
}

#[test]
fn early_text_is_held_until_the_gap_fills() {
    let (mut a, mut b) = open_pair();
    let mut out1 = vec![0u8; 1600];
    let mut out2 = vec![0u8; 1600];
    a.rows[0].set_nagle_off();
    a.rows[0].send(&[1; 100]).unwrap();
    let (n1, _) = a.pull(&mut out1, 2).unwrap();
    a.rows[0].send(&[2; 100]).unwrap();
    let (n2, _) = a.pull(&mut out2, 2).unwrap();
    let up = Network::V4 {
        source: A,
        destination: B,
    };
    b.take(&up, &out2[..n2], 2);
    assert_eq!(b.rows[0].readable().0.len(), 0);
    b.take(&up, &out1[..n1], 2);
    let (x, y) = b.rows[0].readable();
    assert_eq!(x.len() + y.len(), 200);
    assert!(x[..100].iter().all(|&o| o == 1) && x[100..].iter().all(|&o| o == 2));
}

#[test]
fn delayed_ack_waits_for_its_time_or_a_second_segment() {
    let (mut a, mut b) = open_pair();
    b.rows[0].ack_delay_ms = 10;
    a.rows[0].set_nagle_off();
    let up = Network::V4 {
        source: A,
        destination: B,
    };
    let mut out = vec![0u8; 1600];
    a.rows[0].send(&[1; 100]).unwrap();
    let (n, _) = a.pull(&mut out, 2).unwrap();
    b.take(&up, &out[..n], 2);
    assert!(b.pull(&mut out, 2).is_none(), "the ACK waits");
    a.rows[0].send(&[1; 100]).unwrap();
    let (n, _) = a.pull(&mut out, 3).unwrap();
    b.take(&up, &out[..n], 3);
    assert!(
        b.pull(&mut out, 3).is_some(),
        "the second segment is acknowledged at once"
    );
    a.rows[0].send(&[1; 100]).unwrap();
    let (n, _) = a.pull(&mut out, 4).unwrap();
    b.take(&up, &out[..n], 4);
    assert!(b.pull(&mut out, 4).is_none());
    assert!(b.pull(&mut out, 14).is_some(), "the delay ran out");
}

/// RFC 9293 sections 3.7.4 and 3.8.6.2.1: with Nagle on, a write of more
/// than one segment goes as a full segment, and the short rest waits for
/// the acknowledgment of what is outstanding.
#[test]
fn nagle_holds_the_short_rest() {
    let (mut a, mut b) = open_pair();
    let mss = a.rows[0].agreed.send_mss as usize;
    assert_eq!(mss, 1448, "Eff.snd.MSS with Timestamps");
    assert_eq!(a.rows[0].send(&[7; 1460]).unwrap(), 1460);
    let mut out = vec![0u8; 1600];
    let (n, _) = a.pull(&mut out, 2).unwrap();
    assert_eq!(n, 32 + mss, "a full segment");
    assert!(a.pull(&mut out, 2).is_none(), "the rest waits");
    let source = Network::V4 {
        source: A,
        destination: B,
    };
    let _ = b.take(&source, &out[..n], 2);
    let (n, _) = b.pull(&mut out, 2).unwrap();
    let back = Network::V4 {
        source: B,
        destination: A,
    };
    let _ = a.take(&back, &out[..n], 2);
    let (n, _) = a.pull(&mut out, 2).unwrap();
    assert_eq!(n, 32 + 12, "the rest, once the first is acknowledged");
}

/// RFC 9293 section 3.8.6.2.1: text that fits neither a full segment nor
/// the usable window waits with nothing outstanding (sender SWS
/// avoidance); the override timeout, run on the persist timer, sends what
/// the window takes.
#[test]
fn sws_hold_and_override() {
    let (mut a, mut b) = open_pair();
    // b reads nothing: its window closes to 100 octets of its 4096.
    assert_eq!(a.rows[0].send(&[7; 3996]).unwrap(), 3996);
    settle(&mut a, &mut b, 2);
    assert_eq!(a.rows[0].send.window, 100);
    assert_eq!(a.rows[0].send.next, a.rows[0].send.una);
    // 1000 octets: not a full segment's worth in the window, not all of
    // them, not half the largest window offered.
    assert_eq!(a.rows[0].send(&[7; 1000]).unwrap(), 1000);
    let mut out = vec![0u8; 1600];
    assert!(a.pull(&mut out, 3).is_none(), "held");
    let wake = a.earliest();
    assert!(wake > 3 && wake < u64::MAX, "the persist timer runs");
    assert!(a.pull(&mut out, wake - 1).is_none(), "still held");
    let (n, _) = a.pull(&mut out, wake).unwrap();
    assert_eq!(n, 32 + 100, "the override sends what the window takes");
}

/// RFC 9293 section 3.8.6.2.2 (MUST-39): the receiver keeps the right
/// edge RCV.NXT + RCV.WND fixed while it reads small amounts, and moves it
/// only once the room beyond it reaches min(RCV.BUFF / 2, Eff.snd.MSS),
/// then to all the free room, on the next acknowledgment it sends.
#[test]
fn receiver_moves_the_right_edge_in_whole_steps() {
    let (mut a, mut b) = open_pair();
    let first = b.rows[0].recv.edge;
    let step = b.rows[0].update_step();
    assert_eq!(
        step, 1448,
        "Eff.snd.MSS with Timestamps, under half the buffer"
    );
    let mut read = 0u64;
    let mut now = 2;
    while read < step {
        assert_eq!(a.rows[0].send(&[7; 64]).unwrap(), 64);
        settle(&mut a, &mut b, now);
        assert_eq!(
            b.rows[0].recv.edge, first,
            "the edge holds after {read} read"
        );
        b.rows[0].consume(64);
        read += 64;
        now += 1;
    }
    assert_eq!(a.rows[0].send(&[7; 64]).unwrap(), 64);
    settle(&mut a, &mut b, now);
    let next = b.rows[0].recv.next;
    assert_eq!(
        b.rows[0].recv.edge,
        next + b.rows[0].room(),
        "a whole step read: the next acknowledgment moves the edge to all the room"
    );
    assert_eq!(
        a.rows[0].send.una + a.rows[0].send.window,
        b.rows[0].recv.edge
    );
}

/// A window of at most half the buffer may hold the peer back: once a
/// read frees a whole step beyond it, a window update goes at once.
#[test]
fn a_read_reopening_a_small_window_sends_an_update() {
    let (mut a, mut b) = open_pair();
    assert_eq!(a.rows[0].send(&[7; 3000]).unwrap(), 3000);
    settle(&mut a, &mut b, 2);
    assert_eq!(a.rows[0].send.window, 4096 - 3000);
    b.rows[0].consume(3000);
    assert_eq!(settle(&mut a, &mut b, 3), 1, "the window update");
    assert_eq!(a.rows[0].send.window, 4096);
}

/// RFC 9293 section 3.8.6.1: the first zero-window probe goes once the
/// window has been zero for the retransmission timeout (SHLD-29), and the
/// intervals between probes grow exponentially (SHLD-30).
#[test]
fn zero_window_probes_back_off() {
    let (mut a, mut b) = open_pair();
    assert_eq!(a.rows[0].send(&[7; 4096]).unwrap(), 4096);
    settle(&mut a, &mut b, 2);
    assert_eq!(
        a.rows[0].send.window, 0,
        "b read nothing: its window is zero"
    );
    assert_eq!(a.rows[0].send(&[7; 10]).unwrap(), 10);
    let closed_at = 2;
    let rto = a.rows[0].rto_ms();
    let mut probes = Vec::new();
    let mut out = vec![0u8; 1600];
    let mut now = 3;
    while probes.len() < 5 && now < 2_000_000 {
        let wake = a.earliest();
        assert!(
            wake < u64::MAX,
            "a timer runs while text waits: {probes:?} at {now}, {:?}",
            a.rows[0].timers
        );
        now = if wake > now { wake } else { now };
        if let Some((n, net)) = a.pull(&mut out, now) {
            if n > 32 {
                probes.push(now);
            }
            let _ = b.take(&net, &out[..n], now);
            let mut back = vec![0u8; 1600];
            while let Some((m, net2)) = b.pull(&mut back, now) {
                let _ = a.take(&net2, &back[..m], now);
            }
        } else {
            now += 1;
        }
    }
    assert_eq!(probes.len(), 5, "probes go: {probes:?}");
    assert!(
        probes[0] >= closed_at + rto,
        "the first after an RTO: {probes:?}"
    );
    for w in probes.windows(3) {
        assert!(
            w[2] - w[1] >= 2 * (w[1] - w[0]),
            "each interval at least twice the last: {probes:?}"
        );
    }
}
