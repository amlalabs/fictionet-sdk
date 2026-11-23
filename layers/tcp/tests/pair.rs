//! Two hosts joined back to back: the handshake, text both ways, its
//! acknowledgments, and the close.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_layer_tcp::{
    Arenas, Arrived, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, State, Syns, Tcp, layout,
};
use fictionet_proto_tcp::segment::Network;

/// A host's arenas in vectors, sized once when it is made.
struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Rows = Vec<Conn<Vec<u8>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

/// A host of `connections` rows of `receive_bytes` and `send_bytes`, its
/// arenas made as `layout` says.
fn made(connections: usize, receive_bytes: usize, send_bytes: usize, seed: u32) -> Host {
    let config = Config {
        connections,
        receive_bytes,
        send_bytes,
        resets: RESETS,
    };
    let need = layout(&config);
    let rows = (0..need.rows)
        .map(|_| Conn::closed(vec![0; need.receive_bytes], vec![0; need.send_bytes]))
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
                Syns::Taken,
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
        .open_passive(80, fictionet_layer_tcp::Bound::Any)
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
    // TIME-WAIT lasts 2 MSL, the MSL 2 minutes (RFC 9293 3.4.1, 3.10.7.4).
    a.tick(4 + 2 * 120_000 - 1);
    assert_eq!(a.rows[0].state, State::TimeWait);
    a.tick(4 + 2 * 120_000);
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
            Syns::Taken,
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
        Syns::Taken,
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
    b.take(&up, &out2[..n2], Syns::Taken, 2);
    assert_eq!(b.rows[0].readable().0.len(), 0);
    b.take(&up, &out1[..n1], Syns::Taken, 2);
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
    b.take(&up, &out[..n], Syns::Taken, 2);
    assert!(b.pull(&mut out, 2).is_none(), "the ACK waits");
    a.rows[0].send(&[1; 100]).unwrap();
    let (n, _) = a.pull(&mut out, 3).unwrap();
    b.take(&up, &out[..n], Syns::Taken, 3);
    assert!(
        b.pull(&mut out, 3).is_some(),
        "the second segment is acknowledged at once"
    );
    a.rows[0].send(&[1; 100]).unwrap();
    let (n, _) = a.pull(&mut out, 4).unwrap();
    b.take(&up, &out[..n], Syns::Taken, 4);
    assert!(b.pull(&mut out, 4).is_none());
    assert!(b.pull(&mut out, 14).is_some(), "the delay ran out");
}

/// The sequence number of the segment in `out`.
fn seq_of(out: &[u8]) -> u32 {
    u32::from_be_bytes([out[4], out[5], out[6], out[7]])
}

/// RFC 9293 3.4.1 and RFC 6528 3: the ISN is M + F(4-tuple, key), M the
/// 4-microsecond clock when the SYN is sent; it does not depend on what
/// the host did before, and a SYN,ACK's ISN is the passive side's own.
#[test]
fn isn_is_clock_plus_keyed_function() {
    let mut a = host(1, 1000);
    let mut b = host(1, 900_000);
    b.rows[0]
        .open_passive(80, fictionet_layer_tcp::Bound::Any)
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
    let mut out = vec![0u8; 1600];
    let (len, _) = a.pull(&mut out, 7).unwrap();
    assert_eq!(
        seq_of(&out[..len]),
        fictionet_layer_tcp::isn(&a.key, &ends, 7)
    );
    let net = Network::V4 {
        source: A,
        destination: B,
    };
    let _ = b.take(&net, &out[..len], Syns::Taken, 9);
    let (len, _) = b.pull(&mut out, 9).unwrap();
    let back = Ends {
        network: Network::V4 {
            source: B,
            destination: A,
        },
        local_port: 80,
        remote_port: 10000,
    };
    assert_eq!(
        seq_of(&out[..len]),
        fictionet_layer_tcp::isn(&b.key, &back, 9)
    );
    assert_ne!(
        fictionet_layer_tcp::isn(&a.key, &ends, 7),
        fictionet_layer_tcp::isn(&b.key, &ends, 7)
    );
}

/// RFC 7323 2.2: window scaling is in effect only if both sides sent
/// Window Scale. A passive end whose own shift is 0 still answers a SYN
/// that carried the option with Window Scale (shift 0) on its SYN,ACK, so
/// both sides sent it and each scales the windows the other sends by the
/// other's shift: the passive end the peer's, the peer none.
#[test]
fn window_scale_in_effect_only_if_both_sent_it() {
    let mut a: Host = made(1, 1 << 20, 4096, 1000);
    let mut b = host(1, 900_000);
    b.rows[0]
        .open_passive(80, fictionet_layer_tcp::Bound::Any)
        .unwrap();
    let ends = Ends {
        network: Network::V4 {
            source: A,
            destination: B,
        },
        local_port: 10000,
        remote_port: 80,
    };
    let back = Network::V4 {
        source: B,
        destination: A,
    };
    a.connect(0, ends, 1).unwrap();
    let mut out = vec![0u8; 1600];
    let (n, _) = a.pull(&mut out, 1).unwrap();
    let syn = fictionet_proto_tcp::segment::decode(&ends.network, &out[..n]).unwrap();
    let offered = syn.options.window_scale.expect("the SYN offers a shift");
    assert!(offered > 0);
    let _ = b.take(&ends.network, &out[..n], Syns::Taken, 1);
    let (n, _) = b.pull(&mut out, 1).unwrap();
    let syn_ack = fictionet_proto_tcp::segment::decode(&back, &out[..n]).unwrap();
    assert_eq!(syn_ack.options.window_scale, Some(0));
    let _ = a.take(&back, &out[..n], Syns::Taken, 1);
    settle(&mut a, &mut b, 1);
    assert_eq!(b.rows[0].state, State::Established);
    assert_eq!(b.rows[0].agreed.send_shift, offered);
    assert_eq!(b.rows[0].agreed.receive_shift, 0);
    assert_eq!(a.rows[0].agreed.send_shift, 0);
    assert_eq!(a.rows[0].agreed.receive_shift, offered);
    assert!(b.rows[0].send.window > 65_535);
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
    let _ = b.take(&source, &out[..n], Syns::Taken, 2);
    let (n, _) = b.pull(&mut out, 2).unwrap();
    let back = Network::V4 {
        source: B,
        destination: A,
    };
    let _ = a.take(&back, &out[..n], Syns::Taken, 2);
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

/// RFC 9293 3.10.7.4 (fifth check): an ACK up to SND.NXT, the highest
/// position sent, is acceptable, also when a retransmission timeout has
/// moved the point the next segment goes back to SND.UNA.
#[test]
fn ack_after_timeout_covers_what_was_sent() {
    let (mut a, mut b) = open_pair();
    a.rows[0].set_nagle_off();
    let up = Network::V4 {
        source: A,
        destination: B,
    };
    let down = Network::V4 {
        source: B,
        destination: A,
    };
    let mut out = vec![0u8; 1600];
    for _ in 0..3 {
        a.rows[0].send(&[5; 100]).unwrap();
        let (n, _) = a.pull(&mut out, 2).unwrap();
        b.take(&up, &out[..n], Syns::Taken, 2);
    }
    let (n, _) = b.pull(&mut out, 2).unwrap();
    let ack = out[..n].to_vec();
    let wake = a.earliest();
    a.tick(wake);
    a.take(&down, &ack, Syns::Taken, wake);
    assert_eq!(a.rows[0].send_queue(), 0, "all 300 octets acknowledged");
    assert_eq!(a.rows[0].send.una, a.rows[0].send.max);
}

/// Rows take turns: a row with more to send holds up no other row's
/// segments (each row's owed segments go, RFC 9293 3.8.6.3's ACK deadline
/// among them).
#[test]
fn rows_take_turns() {
    let mut a = host(2, 1000);
    let mut b = host(2, 900_000);
    b.rows[0]
        .open_passive(80, fictionet_layer_tcp::Bound::Any)
        .unwrap();
    b.rows[1]
        .open_passive(81, fictionet_layer_tcp::Bound::Any)
        .unwrap();
    for (at, port) in [(0usize, 80u16), (1, 81)] {
        let ends = Ends {
            network: Network::V4 {
                source: A,
                destination: B,
            },
            local_port: 10000 + port,
            remote_port: port,
        };
        a.connect(at, ends, 1).unwrap();
        settle(&mut a, &mut b, 1);
    }
    for at in 0..2 {
        assert_eq!(a.rows[at].state, State::Established);
        a.rows[at].set_nagle_off();
        a.rows[at].send(&[3; 2000]).unwrap();
    }
    let mut out = vec![0u8; 1600];
    let (n, _) = a.pull(&mut out, 2).unwrap();
    let first = u16::from_be_bytes([out[0], out[1]]);
    let (m, _) = a.pull(&mut out, 2).unwrap();
    let second = u16::from_be_bytes([out[0], out[1]]);
    assert!(n > 20 && m > 20);
    assert_ne!(first, second, "the second pull is the other row's");
}

/// RFC 9293 3.10.7.4 (fifth check, TIME-WAIT): the peer's FIN again is
/// acknowledged and restarts the 2 MSL timeout.
#[test]
fn fin_again_restarts_time_wait() {
    let (mut a, mut b) = open_pair();
    let up = Network::V4 {
        source: A,
        destination: B,
    };
    let down = Network::V4 {
        source: B,
        destination: A,
    };
    a.rows[0].close().unwrap();
    settle(&mut a, &mut b, 3);
    b.rows[0].close().unwrap();
    let mut out = vec![0u8; 1600];
    let (n, _) = b.pull(&mut out, 4).unwrap();
    let fin = out[..n].to_vec();
    a.take(&down, &fin, Syns::Taken, 4);
    assert_eq!(a.rows[0].state, State::TimeWait);
    let (m, _) = a.pull(&mut out, 4).unwrap();
    b.take(&up, &out[..m], Syns::Taken, 4);
    let later = 4 + 200_000;
    a.take(&down, &fin, Syns::Taken, later);
    assert!(a.pull(&mut out, later).is_some(), "the FIN is acknowledged");
    a.tick(4 + 2 * 120_000);
    assert_eq!(a.rows[0].state, State::TimeWait, "the timeout restarted");
    a.tick(later + 2 * 120_000);
    assert_eq!(a.rows[0].state, State::Closed);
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
            let _ = b.take(&net, &out[..n], Syns::Taken, now);
            let mut back = vec![0u8; 1600];
            while let Some((m, net2)) = b.pull(&mut back, now) {
                let _ = a.take(&net2, &back[..m], Syns::Taken, now);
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

/// While the host holds as many resets as it can, it takes no segment, so
/// no reset it owes is lost (RFC 9293 section 3.10.7.1): the segment is
/// left as one lost on the wire, and the next pull makes room.
#[test]
fn no_segment_is_taken_while_resets_fill_the_queue() {
    let (mut a, mut b) = open_pair();
    let mut c = host(1, 11);
    let to_closed = Ends {
        network: Network::V4 {
            source: A,
            destination: B,
        },
        local_port: 20000,
        remote_port: 81,
    };
    c.connect(0, to_closed, 2).unwrap();
    let mut syn = vec![0u8; 1600];
    let (n, up) = c.pull(&mut syn, 2).unwrap();
    for _ in 0..RESETS {
        assert_eq!(b.take(&up, &syn[..n], Syns::Taken, 2), Arrived::Closed);
    }
    assert_eq!(b.take(&up, &syn[..n], Syns::Taken, 2), Arrived::Untaken);
    a.rows[0].set_nagle_off();
    a.rows[0].send(&[3; 50]).unwrap();
    let mut text = vec![0u8; 1600];
    let (m, up2) = a.pull(&mut text, 2).unwrap();
    assert_eq!(b.take(&up2, &text[..m], Syns::Taken, 2), Arrived::Untaken);
    assert_eq!(b.rows[0].readable().0.len(), 0, "the row saw nothing");
    let mut out = vec![0u8; 1600];
    assert_eq!(b.pull(&mut out, 2).unwrap().0, 20, "a reset goes");
    assert_eq!(b.take(&up2, &text[..m], Syns::Taken, 2), Arrived::Row(0));
    assert_eq!(b.rows[0].readable().0.len(), 50);
}

/// A SYN IP's facts have TCP ignore is dropped before any row sees it, with
/// no reply (MUST-57, MUST-63); the same SYN taken opens the row in LISTEN.
#[test]
fn syn_ignored_by_the_address_rules_changes_nothing() {
    let mut a = host(1, 1000);
    let mut b = host(1, 900_000);
    b.rows[0]
        .open_passive(80, fictionet_layer_tcp::Bound::Any)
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
    let mut syn = vec![0u8; 1600];
    let (n, up) = a.pull(&mut syn, 1).unwrap();
    assert_eq!(b.take(&up, &syn[..n], Syns::Ignored, 1), Arrived::Ignored);
    assert_eq!(b.rows[0].state, State::Listen);
    let mut out = vec![0u8; 1600];
    assert!(b.pull(&mut out, 1).is_none(), "no reply");
    assert_eq!(b.take(&up, &syn[..n], Syns::Taken, 1), Arrived::Row(0));
    assert_eq!(b.rows[0].state, State::SynReceived);
}

/// The facts that have TCP ignore a SYN: IP's verdicts (a directed
/// broadcast destination, a frame not sent to this host alone, a directed
/// broadcast or anycast source), and a group address at either end.
#[test]
fn syns_follow_ip_facts() {
    use fictionet_interface_datagrams::{Datagram, LinkCast, Specific};
    use fictionet_layer_tcp::{ACK, SYN, syn_ignored, syns_of};
    let mut header = [0u8; 20];
    header[0] = 0x45;
    let datagram = |packet| Datagram {
        packet,
        start: 20,
        end: 20,
        specific: Specific::Destination,
        link: LinkCast::Unicast,
        reply_allowed: true,
        directed_broadcast: false,
        source_directed_broadcast: false,
        from_outside: true,
        source_anycast: false,
    };
    let d = datagram(&header[..]);
    assert_eq!(syns_of(&d), Syns::Taken);
    let mut bcast = datagram(&header[..]);
    bcast.directed_broadcast = true;
    assert_eq!(syns_of(&bcast), Syns::Ignored);
    let mut frame = datagram(&header[..]);
    frame.link = LinkCast::Broadcast;
    assert_eq!(syns_of(&frame), Syns::Ignored);
    let mut source = datagram(&header[..]);
    source.source_directed_broadcast = true;
    assert_eq!(syns_of(&source), Syns::Ignored);
    let mut anycast = datagram(&header[..]);
    anycast.source_anycast = true;
    assert_eq!(syns_of(&anycast), Syns::Ignored);
    let unicast = Network::V4 {
        source: A,
        destination: B,
    };
    let to_group = Network::V4 {
        source: A,
        destination: 0xe000_0001,
    };
    let to_all = Network::V4 {
        source: A,
        destination: u32::MAX,
    };
    let from_group = Network::V6 {
        source: 0xff02 << 112,
        destination: 1,
    };
    assert!(!syn_ignored(SYN, Syns::Taken, &unicast));
    assert!(syn_ignored(SYN, Syns::Ignored, &unicast));
    assert!(syn_ignored(SYN, Syns::Taken, &to_group));
    assert!(syn_ignored(SYN | ACK, Syns::Taken, &to_all));
    assert!(syn_ignored(SYN, Syns::Taken, &from_group));
    assert!(!syn_ignored(ACK, Syns::Ignored, &to_group), "only a SYN");
}

/// The API entry point: calls on a name; a name from before an OPEN of the
/// row names no connection (MUST-41); refusals carry RFC 9293 3.10's
/// errors, "error: insufficient resources" among them.
#[test]
fn calls_on_names() {
    use fictionet_interface_streams::{Call, Called};
    use fictionet_layer_tcp::{Bound, CallError};
    let mut a = host(1, 1000);
    let mut b = host(1, 900_000);
    let listened = b.listen(0, 80, Bound::Any).unwrap();
    let ends = Ends {
        network: Network::V4 {
            source: A,
            destination: B,
        },
        local_port: 10000,
        remote_port: 80,
    };
    let name = a.connect(0, ends, 1).unwrap();
    assert_eq!(settle(&mut a, &mut b, 1), 3);
    let room = a.rows[0].send.buffer.room();
    assert!(matches!(
        a.call(
            2,
            &name,
            &Call::Send {
                count: room as u64 + 1,
                params: ()
            }
        ),
        Called::Refused(CallError::InsufficientResources)
    ));
    assert!(matches!(
        a.call(
            2,
            &name,
            &Call::Send {
                count: 10,
                params: ()
            }
        ),
        Called::Taken
    ));
    settle(&mut a, &mut b, 2);
    assert_eq!(b.rows[0].receive_queue(), 10);
    assert!(matches!(
        b.call(3, &listened, &Call::Receive { count: 10 }),
        Called::Taken
    ));
    assert_eq!(b.rows[0].receive_queue(), 0);
    assert!(matches!(a.call(3, &name, &Call::Close), Called::Taken));
    assert!(matches!(
        a.call(3, &name, &Call::Close),
        Called::Refused(CallError::ConnectionClosing)
    ));
    assert!(matches!(a.call(3, &name, &Call::Abort), Called::Taken));
    let again = a.connect(0, ends, 4).unwrap();
    assert_ne!(again, name);
    assert!(matches!(
        a.call(4, &name, &Call::Close),
        Called::Gone(CallError::ConnectionDoesNotExist)
    ));
    assert!(matches!(
        a.connect(1, ends, 4),
        Err(CallError::InsufficientResources)
    ));
}

/// The host takes its arenas once and refuses any smaller than the layout
/// of its configuration: too few rows, too few places for resets, or a row
/// whose buffers are short.
#[test]
fn arenas_smaller_than_the_layout_are_refused() {
    let config = Config {
        connections: 2,
        receive_bytes: 1024,
        send_bytes: 512,
        resets: 3,
    };
    let need = layout(&config);
    assert_eq!(need.rows, 2);
    assert_eq!(need.owed, 3);
    assert_eq!(need.buffer_bytes, 2 * (1024 + 512));
    let rows = |n: usize, rx: usize, tx: usize| -> Vec<Conn<Vec<u8>>> {
        (0..n)
            .map(|_| Conn::closed(vec![0; rx], vec![0; tx]))
            .collect()
    };
    let make = |rows: Vec<Conn<Vec<u8>>>, owed: usize| {
        Tcp::<Heap>::new(
            &config,
            Arenas {
                rows,
                owed: vec![NO_RESET; owed],
            },
            key_of(1),
        )
        .is_some()
    };
    assert!(make(rows(2, 1024, 512), 3));
    assert!(!make(rows(1, 1024, 512), 3));
    assert!(!make(rows(2, 1024, 512), 2));
    assert!(!make(rows(2, 1023, 512), 3));
    assert!(!make(rows(2, 1024, 511), 3));
    let none = Config {
        resets: 0,
        ..config
    };
    let empty = Tcp::<Heap>::new(
        &none,
        Arenas {
            rows: rows(2, 1024, 512),
            owed: Vec::new(),
        },
        key_of(1),
    );
    assert!(
        empty.is_none(),
        "a host with no place for a reset is refused"
    );
}

/// The ring of resets owed holds as many as its arena has places, and while
/// it is full the host takes no segment: of three segments for no
/// connection on a host whose owed arena has two places, two owe resets,
/// the third is left untaken, and two resets go.
#[test]
fn resets_owed_fill_the_owed_arena() {
    let config = Config {
        connections: 1,
        receive_bytes: 4096,
        send_bytes: 4096,
        resets: 2,
    };
    let arenas = Arenas {
        rows: vec![Conn::closed(vec![0; 4096], vec![0; 4096])],
        owed: vec![NO_RESET; 2],
    };
    let mut small: Host = Tcp::new(&config, arenas, key_of(7)).expect("fits");
    let net = Network::V4 {
        source: B,
        destination: A,
    };
    let mut out = vec![0u8; 1600];
    for port in 0..3u16 {
        let ends = Ends {
            network: Network::V4 {
                source: B,
                destination: A,
            },
            local_port: 2000 + port,
            remote_port: 80,
        };
        let mut peer = host(1, 8 + u32::from(port));
        peer.connect(0, ends, 0).unwrap();
        let (len, _) = peer.pull(&mut out, 0).expect("a SYN");
        let want = if port < 2 {
            Arrived::Closed
        } else {
            Arrived::Untaken
        };
        assert_eq!(small.take(&net, &out[..len], Syns::Taken, 0), want);
    }
    let mut sent = 0;
    while small.pull(&mut out, 0).is_some() {
        sent += 1;
    }
    assert_eq!(sent, 2);
}

/// RFC 9293 section 3.9.2.2: an ICMP Protocol or Port Unreachable (type 3,
/// codes 2 and 3) is a hard error and aborts a connection in SYN-SENT; RFC
/// 9293 names no `ICMPv6` hard error, so an `ICMPv6` Destination Unreachable
/// (type 1, code 4) leaves the connection opening, kept as a soft error.
#[test]
fn only_rfc_9293_hard_errors_abort() {
    use fictionet_interface_datagrams::IcmpMessage;
    use fictionet_layer_tcp::Effect;
    let ends = Ends {
        network: Network::V4 {
            source: A,
            destination: B,
        },
        local_port: 10000,
        remote_port: 81,
    };
    let opening = || {
        let mut a = host(1, 5);
        a.connect(0, ends, 1).unwrap();
        let mut out = vec![0u8; 1600];
        let (n, _) = a.pull(&mut out, 1).unwrap();
        let seq = seq_of(&out[..n]);
        (a, seq)
    };
    let (mut a, seq) = opening();
    let v6_port = IcmpMessage {
        kind: 1,
        code: 4,
        rest: [0; 4],
    };
    assert_eq!(a.rows[0].icmp_error(v6_port, true, seq), Effect::Kept);
    assert_eq!(a.rows[0].state, State::SynSent);
    assert_eq!(a.rows[0].soft_error, Some(v6_port));
    let (mut a, seq) = opening();
    let v4_port = IcmpMessage {
        kind: 3,
        code: 3,
        rest: [0; 4],
    };
    assert_eq!(a.rows[0].icmp_error(v4_port, false, seq), Effect::Abort);
}

/// A corrupted established data segment or pure ACK taking the speculative
/// fused RX path is dropped with zero observable state change, and a valid
/// retransmission is received cleanly with exact bytes.
#[test]
fn speculative_fused_rx_drops_corrupted_checksum_cleanly() {
    let (mut a, mut b) = open_pair();
    let payload = b"speculative-rx-check-payload-0123456789abcdef";
    assert_eq!(a.rows[0].send(payload).unwrap(), payload.len());
    let mut out = vec![0u8; 1600];
    let (len, net) = a.pull(&mut out, 10).expect("data segment");

    let recv_next_before = b.rows[0].recv.next;
    let recv_len_before = b.rows[0].recv.buffer.len;
    let ts_before = b.rows[0].ts_recent;
    let ack_owed_before = b.rows[0].ack_owed;

    let mut bad = out[..len].to_vec();
    bad[len - 1] ^= 0x80;
    assert!(matches!(
        b.take(&net, &bad, Syns::Taken, 10),
        Arrived::Dropped
    ));
    assert_eq!(b.rows[0].recv.next, recv_next_before);
    assert_eq!(b.rows[0].recv.buffer.len, recv_len_before);
    assert_eq!(b.rows[0].ts_recent, ts_before);
    assert_eq!(b.rows[0].ack_owed, ack_owed_before);

    // Delivering the uncorrupted segment overwrites the speculative free tail
    // and commits exact payload bytes.
    assert!(matches!(
        b.take(&net, &out[..len], Syns::Taken, 10),
        Arrived::Row(0)
    ));
    assert_eq!(b.rows[0].recv.buffer.len, payload.len());
    let mut got = vec![0u8; payload.len()];
    b.rows[0].recv.buffer.read_at(0, &mut got);
    b.rows[0].consume(payload.len());
    assert_eq!(&got, payload);

    // Pure ACK with corrupted checksum is also dropped cleanly.
    let (ack_len, ack_net) = b.pull(&mut out, 10).expect("pure ACK");
    let una_before = a.rows[0].send.una;
    let mut bad_ack = out[..ack_len].to_vec();
    bad_ack[17] ^= 1;
    assert!(matches!(
        a.take(&ack_net, &bad_ack, Syns::Taken, 10),
        Arrived::Dropped
    ));
    assert_eq!(a.rows[0].send.una, una_before);
    assert!(matches!(
        a.take(&ack_net, &out[..ack_len], Syns::Taken, 10),
        Arrived::Row(0)
    ));
    assert_eq!(a.rows[0].send.una, una_before + payload.len() as u64);
}
