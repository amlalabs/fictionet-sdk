//! Two hosts joined back to back: the handshake, text both ways, its
//! acknowledgments, and the close.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::FireTimers;
use crate::common::Opens;
use crate::common::row_send_written;
use crate::common::row_set;
use fictionet_layer_tcp::{
    Arenas, Arrived, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, Run, State, Syns, Tcp,
    layout, runs_for,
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

#[test]
fn odd_receive_buffer_waits_for_half_to_open_its_window() {
    let mut a = host(1, 1000);
    let mut b = made(1, 1025, 4096, 900_000);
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
    assert_eq!(settle(&mut a, &mut b, 1), 3);
    assert_eq!(b.rows[0].recv_buffer.capacity(), 1025);
    assert!(b.rows[0].incarnation.agreed.send_mss >= 513);
    assert_eq!(
        crate::common::row_send(&mut a, 0, &[7; 1025]).unwrap(),
        1025
    );
    settle(&mut a, &mut b, 2);
    assert_eq!(a.rows[0].incarnation.send.window, 0);

    b.rows[0].consume(512);
    settle(&mut a, &mut b, 3);
    assert_eq!(a.rows[0].incarnation.send.window, 0);

    b.rows[0].consume(1);
    settle(&mut a, &mut b, 4);
    assert_eq!(a.rows[0].incarnation.send.window, 513);
}

#[test]
fn handshake_text_and_close() {
    let (mut a, mut b) = open_pair();
    assert_eq!(crate::common::row_send(&mut a, 0, &[7; 64]).unwrap(), 64);
    assert_eq!(settle(&mut a, &mut b, 2), 2);
    let (x, y) = b.rows[0].readable();
    assert_eq!(x.len() + y.len(), 64);
    b.rows[0].consume(64);
    assert_eq!(a.rows[0].send_buffer.len, 0);
    a.rows[0].close().unwrap();
    settle(&mut a, &mut b, 3);
    assert_eq!(a.rows[0].incarnation.state, State::FinWait2);
    assert_eq!(b.rows[0].incarnation.state, State::CloseWait);
    b.rows[0].close().unwrap();
    settle(&mut a, &mut b, 4);
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    assert_eq!(b.rows[0].incarnation.state, State::Closed);
    // TIME-WAIT lasts 2 MSL, the MSL 2 minutes (RFC 9293 3.4.1, 3.10.7.4).
    a.fire_timers(4 + 2 * 120_000 - 1);
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    a.fire_timers(4 + 2 * 120_000);
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
}

#[test]
fn old_router_zero_mtu_reduces_the_send_size() {
    use fictionet_interface_datagrams::IcmpMessage;
    let (mut a, _) = open_pair();
    let before = a.rows[0].incarnation.agreed.send_mss;
    crate::common::row_send(&mut a, 0, &[1; 1000]).unwrap();
    let mut out = [0; 1600];
    crate::common::pull(&mut a, &mut out, 10).unwrap();
    let seq = fictionet_layer_tcp::wire(a.rows[0].incarnation.send.una);
    a.rows[0].icmp_error_with_quote(
        IcmpMessage {
            kind: 3,
            code: 4,
            rest: [0; 4],
        },
        false,
        seq,
        1040,
        20,
    );
    assert!(
        a.rows[0].incarnation.agreed.send_mss < before,
        "old router notification left send MSS unchanged at {before}"
    );
}

#[test]
fn timeout_after_path_mtu_reduction_uses_current_segment_size() {
    use fictionet_interface_datagrams::IcmpMessage;
    let (mut a, _) = open_pair();
    crate::common::row_send(&mut a, 0, &[1; 1000]).unwrap();
    let mut out = [0; 1600];
    crate::common::pull(&mut a, &mut out, 10).unwrap();
    let seq = fictionet_layer_tcp::wire(a.rows[0].incarnation.send.una);
    crate::common::icmp_error(
        &mut a,
        0,
        IcmpMessage {
            kind: 3,
            code: 4,
            rest: [0, 0, 2, 40],
        },
        seq,
    );
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 512);
    let deadline = a.rows[0].incarnation.timers.retransmit;
    a.fire_timers(deadline);
    assert!(
        a.rows[0].incarnation.congestion.cwnd <= a.rows[0].incarnation.agreed.send_mss,
        "cwnd {} exceeds current SMSS {}; congestion SMSS {}",
        a.rows[0].incarnation.congestion.cwnd,
        a.rows[0].incarnation.agreed.send_mss,
        a.rows[0].incarnation.congestion.mss
    );
}

#[test]
fn disabling_nagle_releases_already_buffered_small_send() {
    let (mut a, _) = open_pair();
    let mut out = [0; 1600];
    crate::common::row_send(&mut a, 0, &[1; 1000]).unwrap();
    crate::common::pull(&mut a, &mut out, 10).unwrap();
    crate::common::row_send(&mut a, 0, &[2; 10]).unwrap();
    assert!(crate::common::pull(&mut a, &mut out, 11).is_none());
    assert!(!a.rows[0].owes);
    a.rows[0].set_nagle(false);
    assert!(
        crate::common::pull(&mut a, &mut out, 12).is_some(),
        "Nagle disabled with SND.NXT {} SND.WND {} but owes {} and wake {}",
        a.rows[0].incarnation.send.next,
        a.rows[0].incarnation.send.window,
        a.rows[0].owes,
        a.rows[0].incarnation.timers.wake
    );
}

#[test]
fn sack_only_ack_respects_reduced_path_payload_limit() {
    use fictionet_interface_datagrams::IcmpMessage;
    use fictionet_proto_tcp::segment::{self, Outgoing, Summary};
    let (mut a, _) = open_pair();
    let mut out = [0; 1600];
    crate::common::row_send(&mut a, 0, &[1; 1000]).unwrap();
    crate::common::pull(&mut a, &mut out, 10).unwrap();
    let seq = fictionet_layer_tcp::wire(a.rows[0].incarnation.send.una);
    crate::common::icmp_error(
        &mut a,
        0,
        IcmpMessage {
            kind: 3,
            code: 4,
            rest: [0, 0, 0, 68],
        },
        seq,
    );
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 512);
    let net = Network::V4 {
        source: B,
        destination: A,
    };
    let recv_next = fictionet_layer_tcp::wire(a.rows[0].incarnation.recv.next);
    for offset in [100, 200, 300, 400] {
        let header = Outgoing {
            source_port: 80,
            destination_port: 10000,
            sequence: recv_next + offset,
            acknowledgment: seq,
            flags: fictionet_layer_tcp::ACK,
            window: 4096,
            urgent: 0,
            options: Summary::absent(),
        };
        let mut packet = [0; 21];
        packet[20] = 9;
        assert!(segment::write(&net, &header, &[], 20, &mut packet));
        a.take(&net, &packet, Syns::Taken, 11);
    }
    assert_eq!(a.rows[0].early.len, 4);
    let (len, _) = crate::common::pull(&mut a, &mut out, 12).unwrap();
    assert!(
        len <= 532,
        "SACK-only ACK length {len} exceeds IPv4 path payload limit 532 at the floor"
    );
}

#[test]
fn bulk_both_ways() {
    let (mut a, mut b) = open_pair();
    let mut got = 0;
    for round in 0..200u64 {
        let now = 2 + round;
        let data: Vec<u8> = (0..1000).map(|i| (i as u64 + round) as u8).collect();
        let n = crate::common::row_send(&mut a, 0, &data).unwrap();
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
    let w = crate::common::pull(&mut a, &mut out, 1).unwrap();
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
    let w = crate::common::pull(&mut b, &mut out, 1).unwrap();
    a.take(
        &Network::V4 {
            source: B,
            destination: A,
        },
        &out[..w.0],
        Syns::Taken,
        1,
    );
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
}

#[test]
fn lost_segment_is_sent_again() {
    let (mut a, mut b) = open_pair();
    crate::common::row_send(&mut a, 0, &[1; 100]).unwrap();
    let mut out = vec![0u8; 1600];
    assert!(crate::common::pull(&mut a, &mut out, 2).is_some());
    let wake = a.earliest();
    assert!(wake > 2 && wake < u64::MAX);
    a.fire_timers(wake);
    settle(&mut a, &mut b, wake);
    let (x, y) = b.rows[0].readable();
    assert_eq!(x.len() + y.len(), 100);
}

#[test]
fn early_text_is_held_until_the_gap_fills() {
    let (mut a, mut b) = open_pair();
    let mut out1 = vec![0u8; 1600];
    let mut out2 = vec![0u8; 1600];
    row_set(
        &mut a,
        0,
        fictionet_interface_streams::tcp::TcpSetting::Nagle(false),
    );
    crate::common::row_send(&mut a, 0, &[1; 100]).unwrap();
    let (n1, _) = crate::common::pull(&mut a, &mut out1, 2).unwrap();
    crate::common::row_send(&mut a, 0, &[2; 100]).unwrap();
    let (n2, _) = crate::common::pull(&mut a, &mut out2, 2).unwrap();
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
    b.rows[0].settings.ack_delay_ms = 10;
    row_set(
        &mut a,
        0,
        fictionet_interface_streams::tcp::TcpSetting::Nagle(false),
    );
    let up = Network::V4 {
        source: A,
        destination: B,
    };
    let mut out = vec![0u8; 1600];
    crate::common::row_send(&mut a, 0, &[1; 100]).unwrap();
    let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
    b.take(&up, &out[..n], Syns::Taken, 2);
    assert!(
        crate::common::pull(&mut b, &mut out, 2).is_none(),
        "the ACK waits"
    );
    crate::common::row_send(&mut a, 0, &[1; 100]).unwrap();
    let (n, _) = crate::common::pull(&mut a, &mut out, 3).unwrap();
    b.take(&up, &out[..n], Syns::Taken, 3);
    assert!(
        crate::common::pull(&mut b, &mut out, 3).is_some(),
        "the second segment is acknowledged at once"
    );
    crate::common::row_send(&mut a, 0, &[1; 100]).unwrap();
    let (n, _) = crate::common::pull(&mut a, &mut out, 4).unwrap();
    b.take(&up, &out[..n], Syns::Taken, 4);
    assert!(crate::common::pull(&mut b, &mut out, 4).is_none());
    assert!(
        crate::common::pull(&mut b, &mut out, 14).is_some(),
        "the delay ran out"
    );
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
    let mut out = vec![0u8; 1600];
    let (len, _) = crate::common::pull(&mut a, &mut out, 7).unwrap();
    assert_eq!(
        seq_of(&out[..len]),
        fictionet_layer_tcp::isn(&a.key, &ends, 7_000)
    );
    let net = Network::V4 {
        source: A,
        destination: B,
    };
    let _ = b.take(&net, &out[..len], Syns::Taken, 9);
    let (len, _) = crate::common::pull(&mut b, &mut out, 9).unwrap();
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
        fictionet_layer_tcp::isn(&b.key, &back, 9_000)
    );
    assert_ne!(
        fictionet_layer_tcp::isn(&a.key, &ends, 7_000),
        fictionet_layer_tcp::isn(&b.key, &ends, 7_000)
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
    let back = Network::V4 {
        source: B,
        destination: A,
    };
    a.connect(0, ends, 1).unwrap();
    let mut out = vec![0u8; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 1).unwrap();
    let syn = fictionet_proto_tcp::segment::decode(&ends.network, &out[..n]).unwrap();
    let offered = syn.options.window_scale.expect("the SYN offers a shift");
    assert!(offered > 0);
    let _ = b.take(&ends.network, &out[..n], Syns::Taken, 1);
    let (n, _) = crate::common::pull(&mut b, &mut out, 1).unwrap();
    let syn_ack = fictionet_proto_tcp::segment::decode(&back, &out[..n]).unwrap();
    assert_eq!(syn_ack.options.window_scale, Some(0));
    let _ = a.take(&back, &out[..n], Syns::Taken, 1);
    settle(&mut a, &mut b, 1);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    assert_eq!(b.rows[0].incarnation.agreed.send_shift, offered);
    assert_eq!(b.rows[0].incarnation.agreed.receive_shift, 0);
    assert_eq!(a.rows[0].incarnation.agreed.send_shift, 0);
    assert_eq!(a.rows[0].incarnation.agreed.receive_shift, offered);
    assert!(b.rows[0].incarnation.send.window > 65_535);
}

/// RFC 9293 sections 3.7.4 and 3.8.6.2.1: with Nagle on, a write of more
/// than one segment goes as a full segment, and the short rest waits for
/// the acknowledgment of what is outstanding.
#[test]
fn nagle_holds_the_short_rest() {
    let (mut a, mut b) = open_pair();
    let mss = a.rows[0].incarnation.agreed.send_mss as usize;
    assert_eq!(mss, 1460, "Eff.snd.MSS without Timestamps (default)");
    assert_eq!(
        crate::common::row_send(&mut a, 0, &[7; 1472]).unwrap(),
        1472
    );
    let mut out = vec![0u8; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
    assert_eq!(n, 20 + mss, "a full segment");
    assert!(
        crate::common::pull(&mut a, &mut out, 2).is_none(),
        "the rest waits"
    );
    let source = Network::V4 {
        source: A,
        destination: B,
    };
    let _ = b.take(&source, &out[..n], Syns::Taken, 2);
    let (n, _) = crate::common::pull(&mut b, &mut out, 2).unwrap();
    let back = Network::V4 {
        source: B,
        destination: A,
    };
    let _ = a.take(&back, &out[..n], Syns::Taken, 2);
    let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
    assert_eq!(n, 20 + 12, "the rest, once the first is acknowledged");
}

/// RFC 9293 section 3.8.6.2.1: text that fits neither a full segment nor
/// the usable window waits with nothing outstanding (sender SWS
/// avoidance); the override timeout, run on the persist timer, sends what
/// the window takes.
#[test]
fn sws_hold_and_override() {
    let (mut a, mut b) = open_pair();
    // b reads nothing: its window closes to 100 octets of its 4096.
    assert_eq!(
        crate::common::row_send(&mut a, 0, &[7; 3996]).unwrap(),
        3996
    );
    settle(&mut a, &mut b, 2);
    assert_eq!(a.rows[0].incarnation.send.window, 100);
    assert_eq!(
        a.rows[0].incarnation.send.next,
        a.rows[0].incarnation.send.una
    );
    // 1000 octets: not a full segment's worth in the window, not all of
    // them, not half the largest window offered.
    assert_eq!(
        crate::common::row_send(&mut a, 0, &[7; 1000]).unwrap(),
        1000
    );
    let mut out = vec![0u8; 1600];
    assert!(crate::common::pull(&mut a, &mut out, 3).is_none(), "held");
    let wake = a.earliest();
    assert!(wake > 3 && wake < u64::MAX, "the persist timer runs");
    assert!(
        crate::common::pull(&mut a, &mut out, wake - 1).is_none(),
        "still held"
    );
    let (n, _) = crate::common::pull(&mut a, &mut out, wake).unwrap();
    assert_eq!(n, 20 + 100, "the override sends what the window takes");
}

/// RFC 9293 3.10.7.4 (fifth check): an ACK up to SND.NXT, the highest
/// position sent, is acceptable, also when a retransmission timeout has
/// moved the point the next segment goes back to SND.UNA.
#[test]
fn ack_after_timeout_covers_what_was_sent() {
    let (mut a, mut b) = open_pair();
    row_set(
        &mut a,
        0,
        fictionet_interface_streams::tcp::TcpSetting::Nagle(false),
    );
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
        crate::common::row_send(&mut a, 0, &[5; 100]).unwrap();
        let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
        b.take(&up, &out[..n], Syns::Taken, 2);
    }
    let (n, _) = crate::common::pull(&mut b, &mut out, 2).unwrap();
    let ack = out[..n].to_vec();
    let wake = a.earliest();
    a.fire_timers(wake);
    a.take(&down, &ack, Syns::Taken, wake);
    assert_eq!(a.rows[0].send_buffer.len, 0, "all 300 octets acknowledged");
    assert_eq!(
        a.rows[0].incarnation.send.una,
        a.rows[0].incarnation.send.max
    );
}

/// Rows take turns: a row with more to send holds up no other row's
/// segments (each row's owed segments go, RFC 9293 3.8.6.3's ACK deadline
/// among them).
#[test]
fn rows_take_turns() {
    let mut a = host(2, 1000);
    let mut b = host(2, 900_000);
    b.rows[0]
        .open_passive(80, fictionet_layer_tcp::Bound::Any, 1)
        .unwrap();
    b.rows[1]
        .open_passive(81, fictionet_layer_tcp::Bound::Any, 1)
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
        assert_eq!(a.rows[at].incarnation.state, State::Established);
        row_set(
            &mut a,
            at,
            fictionet_interface_streams::tcp::TcpSetting::Nagle(false),
        );
        crate::common::row_send(&mut a, at, &[3; 2000]).unwrap();
    }
    let mut out = vec![0u8; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
    let first = u16::from_be_bytes([out[0], out[1]]);
    let (m, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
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
    let (n, _) = crate::common::pull(&mut b, &mut out, 4).unwrap();
    let fin = out[..n].to_vec();
    a.take(&down, &fin, Syns::Taken, 4);
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    let (m, _) = crate::common::pull(&mut a, &mut out, 4).unwrap();
    b.take(&up, &out[..m], Syns::Taken, 4);
    let later = 4 + 200_000;
    a.take(&down, &fin, Syns::Taken, later);
    assert!(
        crate::common::pull(&mut a, &mut out, later).is_some(),
        "the FIN is acknowledged"
    );
    a.fire_timers(4 + 2 * 120_000);
    assert_eq!(
        a.rows[0].incarnation.state,
        State::TimeWait,
        "the timeout restarted"
    );
    a.fire_timers(later + 2 * 120_000);
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
}

/// RFC 9293 section 3.8.6.2.2 (MUST-39): the receiver keeps the right
/// edge RCV.NXT + RCV.WND fixed while it reads small amounts, and moves it
/// only once the room beyond it reaches min(RCV.BUFF / 2, Eff.snd.MSS),
/// then to all the free room, on the next acknowledgment it sends.
#[test]
fn receiver_moves_the_right_edge_in_whole_steps() {
    let (mut a, mut b) = open_pair();
    let first = b.rows[0].incarnation.recv.edge;
    let step = b.rows[0].update_step();
    assert_eq!(
        step, 1460,
        "Eff.snd.MSS without Timestamps (default), under half the buffer"
    );
    let mut read = 0u64;
    let mut now = 2;
    while read < step {
        assert_eq!(crate::common::row_send(&mut a, 0, &[7; 64]).unwrap(), 64);
        settle(&mut a, &mut b, now);
        assert_eq!(
            b.rows[0].incarnation.recv.edge, first,
            "the edge holds after {read} read"
        );
        b.rows[0].consume(64);
        read += 64;
        now += 1;
    }
    assert_eq!(crate::common::row_send(&mut a, 0, &[7; 64]).unwrap(), 64);
    settle(&mut a, &mut b, now);
    let next = b.rows[0].incarnation.recv.next;
    assert_eq!(
        b.rows[0].incarnation.recv.edge,
        next + b.rows[0].room(),
        "a whole step read: the next acknowledgment moves the edge to all the room"
    );
    assert_eq!(
        a.rows[0].incarnation.send.una + a.rows[0].incarnation.send.window,
        b.rows[0].incarnation.recv.edge
    );
}

/// A window of at most half the buffer may hold the peer back: once a
/// read frees a whole step beyond it, a window update goes at once.
#[test]
fn a_read_reopening_a_small_window_sends_an_update() {
    let (mut a, mut b) = open_pair();
    assert_eq!(
        crate::common::row_send(&mut a, 0, &[7; 3000]).unwrap(),
        3000
    );
    settle(&mut a, &mut b, 2);
    assert_eq!(a.rows[0].incarnation.send.window, 4096 - 3000);
    b.rows[0].consume(3000);
    assert_eq!(settle(&mut a, &mut b, 3), 1, "the window update");
    assert_eq!(a.rows[0].incarnation.send.window, 4096);
}

/// RFC 9293 section 3.8.6.1: the first zero-window probe goes once the
/// window has been zero for the retransmission timeout (SHLD-29), and the
/// intervals between probes grow exponentially (SHLD-30).
#[test]
fn zero_window_probes_back_off() {
    let (mut a, mut b) = open_pair();
    assert_eq!(
        crate::common::row_send(&mut a, 0, &[7; 4096]).unwrap(),
        4096
    );
    settle(&mut a, &mut b, 2);
    assert_eq!(
        a.rows[0].incarnation.send.window, 0,
        "b read nothing: its window is zero"
    );
    assert_eq!(crate::common::row_send(&mut a, 0, &[7; 10]).unwrap(), 10);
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
            a.rows[0].incarnation.timers
        );
        now = if wake > now { wake } else { now };
        if let Some((n, net)) = crate::common::pull(&mut a, &mut out, now) {
            if n > 20 {
                probes.push(now);
            }
            let _ = b.take(&net, &out[..n], Syns::Taken, now);
            let mut back = vec![0u8; 1600];
            while let Some((m, net2)) = crate::common::pull(&mut b, &mut back, now) {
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

/// While the host holds as many closed-port resets as it can, unmatched
/// closed-port segments are left untaken so no owed reset is lost (RFC 9293
/// section 3.10.7.1), while data for an open established connection is STILL
/// taken immediately without backpressure from the closed-port reset ring.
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
    let (n, up) = crate::common::pull(&mut c, &mut syn, 2).unwrap();
    for _ in 0..RESETS {
        assert_eq!(b.take(&up, &syn[..n], Syns::Taken, 2), Arrived::Closed);
    }
    assert_eq!(b.take(&up, &syn[..n], Syns::Taken, 2), Arrived::Untaken);
    row_set(
        &mut a,
        0,
        fictionet_interface_streams::tcp::TcpSetting::Nagle(false),
    );
    crate::common::row_send(&mut a, 0, &[3; 50]).unwrap();
    let mut text = vec![0u8; 1600];
    let (m, up2) = crate::common::pull(&mut a, &mut text, 2).unwrap();
    assert_eq!(b.take(&up2, &text[..m], Syns::Taken, 2), Arrived::Row(0));
    assert_eq!(
        b.rows[0].readable().0.len(),
        50,
        "open row takes data even while closed-port RST ring is full"
    );
    let mut out = vec![0u8; 1600];
    assert_eq!(
        crate::common::pull(&mut b, &mut out, 2).unwrap().0,
        20,
        "a reset goes"
    );
    assert_eq!(b.take(&up, &syn[..n], Syns::Taken, 2), Arrived::Closed);
}

/// A SYN IP's facts have TCP ignore is dropped before any row sees it, with
/// no reply (MUST-57, MUST-63); the same SYN taken opens the row in LISTEN.
#[test]
fn syn_ignored_by_the_address_rules_changes_nothing() {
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
    let mut syn = vec![0u8; 1600];
    let (n, up) = crate::common::pull(&mut a, &mut syn, 1).unwrap();
    assert_eq!(b.take(&up, &syn[..n], Syns::Ignored, 1), Arrived::Ignored);
    assert_eq!(b.rows[0].incarnation.state, State::Listen);
    let mut out = vec![0u8; 1600];
    assert!(
        crate::common::pull(&mut b, &mut out, 1).is_none(),
        "no reply"
    );
    assert_eq!(b.take(&up, &syn[..n], Syns::Taken, 1), Arrived::Row(0));
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
}

/// The facts that have TCP ignore a SYN: IP's verdicts (a directed
/// broadcast destination, a frame not sent to this host alone, a directed
/// broadcast or anycast source), and a group address at either end.
#[test]
fn syns_follow_ip_facts() {
    use fictionet_interface_datagrams::{Datagram, Specific};
    use fictionet_interface_packets::LinkCast;
    use fictionet_layer_tcp::{ACK, SYN, syn_ignored, syns_of};
    let mut header = [0u8; 20];
    header[0] = 0x45;
    let datagram = |packet| Datagram {
        endpoints: crate::common::endpoints(&header),
        traffic_class: 0,
        delivery: fictionet_interface_datagrams::DatagramDelivery::Unicast,
        source_class: fictionet_interface_datagrams::DatagramSource::Unspecified,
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
    assert_eq!(syns_of(d), Syns::Taken);
    let mut bcast = datagram(&header[..]);
    bcast.directed_broadcast = true;
    bcast.delivery = bcast.endpoints.delivery(bcast.link, true);
    assert_eq!(syns_of(bcast), Syns::Ignored);
    let mut frame = datagram(&header[..]);
    frame.link = LinkCast::Broadcast;
    frame.delivery = frame.endpoints.delivery(frame.link, false);
    assert_eq!(syns_of(frame), Syns::Ignored);
    let mut source = datagram(&header[..]);
    source.source_directed_broadcast = true;
    source.source_class = source.endpoints.source_class(true, false);
    assert_eq!(syns_of(source), Syns::Ignored);
    let mut anycast = datagram(&header[..]);
    anycast.source_anycast = true;
    anycast.source_class = anycast.endpoints.source_class(false, true);
    assert_eq!(syns_of(anycast), Syns::Ignored);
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

#[test]
fn a_tcp_datagram_to_a_group_has_no_reply() {
    use fictionet_core::layer::Takes;
    use fictionet_interface_datagrams::{Datagram, Specific, Up, Upward};
    use fictionet_interface_packets::LinkCast;
    use fictionet_layer_tcp::{ACK, Bound};
    use fictionet_proto_tcp::segment::{self, Outgoing, Summary};

    let segment = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: 123,
        acknowledgment: 321,
        flags: ACK,
        window: 4096,
        urgent: 0,
        options: Summary::absent(),
    };
    let v4 = |destination| Network::V4 {
        source: A,
        destination,
    };
    let v6 = |destination| Network::V6 {
        source: 0xfe80 << 112 | 1,
        destination,
    };
    let unicast6 = 0xfe80 << 112 | 2;
    for (network, directed_broadcast, link, unicast) in [
        (v4(u32::MAX), false, LinkCast::Unicast, false),
        (v4(0x0a00_00ff), true, LinkCast::Unicast, false),
        (v4(0xe000_0001), false, LinkCast::Unicast, false),
        (v6(0xff02 << 112 | 1), false, LinkCast::Unicast, false),
        (v4(B), false, LinkCast::Broadcast, false),
        (v6(unicast6), false, LinkCast::Multicast, false),
        (v4(B), false, LinkCast::Unicast, true),
        (v6(unicast6), false, LinkCast::Unicast, true),
    ] {
        let mut bytes = [0; 60];
        let start = match network {
            Network::V4 {
                source,
                destination,
            } => {
                bytes[0] = 0x45;
                bytes[12..16].copy_from_slice(&source.to_be_bytes());
                bytes[16..20].copy_from_slice(&destination.to_be_bytes());
                20
            }
            Network::V6 {
                source,
                destination,
            } => {
                bytes[0] = 0x60;
                bytes[8..24].copy_from_slice(&source.to_be_bytes());
                bytes[24..40].copy_from_slice(&destination.to_be_bytes());
                40
            }
        };
        let end = start + 20;
        assert!(segment::write(
            &network,
            &segment,
            &[],
            20,
            &mut bytes[start..end]
        ));
        let endpoints = crate::common::endpoints(&bytes);
        let datagram = Datagram {
            endpoints,
            traffic_class: 0,
            delivery: endpoints.delivery(link, directed_broadcast),
            source_class: endpoints.source_class(false, false),
            packet: &bytes[..end],
            start: start as u32,
            end: end as u32,
            specific: Specific::Destination,
            link,
            reply_allowed: unicast,
            directed_broadcast,
            source_directed_broadcast: false,
            from_outside: true,
            source_anycast: false,
        };
        for listen in [false, true] {
            let mut receiver = host(1, 1000);
            if listen {
                receiver.listen(0, 80, Bound::Any).unwrap();
            }
            let _ = receiver.arrive(
                1,
                Up::Upward(Upward::Transport {
                    protocol: 6,
                    d: datagram,
                }),
            );
            let mut reply = [0; 64];
            assert_eq!(
                crate::common::pull(&mut receiver, &mut reply, 1).is_some(),
                unicast,
                "network {network:?}, link {link:?}, listening {listen}"
            );
        }
    }
}

/// RFC 1122 4.2.3.14 ("Silently discard seg to bcast/mcast addr"): a
/// segment addressed to a broadcast or multicast address gets no reply even
/// when the carrier classed its delivery as unicast.
#[test]
fn a_group_destination_has_no_reply_whatever_the_delivery_class() {
    use fictionet_core::layer::Takes;
    use fictionet_interface_datagrams::{Datagram, DatagramDelivery, Specific, Up, Upward};
    use fictionet_interface_packets::LinkCast;
    use fictionet_layer_tcp::{ACK, Bound};
    use fictionet_proto_tcp::segment::{self, Outgoing, Summary};

    let segment = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: 123,
        acknowledgment: 321,
        flags: ACK,
        window: 4096,
        urgent: 0,
        options: Summary::absent(),
    };
    for network in [
        Network::V4 {
            source: A,
            destination: u32::MAX,
        },
        Network::V4 {
            source: A,
            destination: 0xe000_0001,
        },
        Network::V6 {
            source: 0xfe80 << 112 | 1,
            destination: 0xff02 << 112 | 1,
        },
    ] {
        let mut bytes = [0; 60];
        let start = match network {
            Network::V4 {
                source,
                destination,
            } => {
                bytes[0] = 0x45;
                bytes[12..16].copy_from_slice(&source.to_be_bytes());
                bytes[16..20].copy_from_slice(&destination.to_be_bytes());
                20
            }
            Network::V6 {
                source,
                destination,
            } => {
                bytes[0] = 0x60;
                bytes[8..24].copy_from_slice(&source.to_be_bytes());
                bytes[24..40].copy_from_slice(&destination.to_be_bytes());
                40
            }
        };
        let end = start + 20;
        assert!(segment::write(
            &network,
            &segment,
            &[],
            20,
            &mut bytes[start..end]
        ));
        let endpoints = crate::common::endpoints(&bytes);
        let datagram = Datagram {
            endpoints,
            traffic_class: 0,
            delivery: DatagramDelivery::Unicast,
            source_class: endpoints.source_class(false, false),
            packet: &bytes[..end],
            start: start as u32,
            end: end as u32,
            specific: Specific::Destination,
            link: LinkCast::Unicast,
            reply_allowed: true,
            directed_broadcast: false,
            source_directed_broadcast: false,
            from_outside: true,
            source_anycast: false,
        };
        for listen in [false, true] {
            let mut receiver = host(1, 1000);
            if listen {
                receiver.listen(0, 80, Bound::Any).unwrap();
            }
            let _ = receiver.arrive(
                1,
                Up::Upward(Upward::Transport {
                    protocol: 6,
                    d: datagram,
                }),
            );
            let mut reply = [0; 64];
            assert!(
                crate::common::pull(&mut receiver, &mut reply, 1).is_none(),
                "network {network:?}, listening {listen}"
            );
        }
    }
}

/// The API entry point: calls on a name; a name from before an OPEN of the
/// row names no connection (MUST-41); refusals carry RFC 9293 3.10's
/// errors, "error: insufficient resources" among them.
#[test]
fn calls_on_names() {
    use fictionet_interface_streams::tcp::{TcpError, TcpHostAnswer, TcpHostCall};
    use fictionet_layer_tcp::Bound;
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
    let room = a.rows[0].send_buffer.room();
    let send = |count| TcpHostCall::SendWritten {
        name,
        count,
        urgent: false,
    };
    assert_eq!(
        a.host_call(2, send(room + 1)),
        TcpHostAnswer::Refused(TcpError::InsufficientResources)
    );
    assert_eq!(a.host_call(2, send(10)), TcpHostAnswer::Taken);
    settle(&mut a, &mut b, 2);
    assert_eq!(b.rows[0].recv_buffer.len, 10);
    assert_eq!(
        b.host_call(
            3,
            TcpHostCall::ReceiveRead {
                name: listened,
                count: 10
            }
        ),
        TcpHostAnswer::Received(10)
    );
    assert_eq!(b.rows[0].recv_buffer.len, 0);
    let close = TcpHostCall::Close { name };
    assert_eq!(a.host_call(3, close), TcpHostAnswer::Taken);
    assert_eq!(
        a.host_call(3, close),
        TcpHostAnswer::Refused(TcpError::ConnectionClosing)
    );
    assert_eq!(
        a.host_call(3, TcpHostCall::Abort { name }),
        TcpHostAnswer::Taken
    );
    let again = a.connect(0, ends, 4).unwrap();
    assert_ne!(again, name);
    assert_eq!(
        a.host_call(4, close),
        TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist)
    );
    assert_eq!(a.connect(1, ends, 4), Err(TcpError::InsufficientResources));
}

/// The host takes its arenas once and refuses any smaller than the layout
/// of its configuration: too few rows, too few places for resets, or a row
/// whose buffers or run tables are short.
#[test]
fn arenas_smaller_than_the_layout_are_refused() {
    let config = Config {
        connections: 2,
        receive_bytes: 1024,
        send_bytes: 512,
        runs: 5,
        early_runs: 6,
        resets: 3,
    };
    let need = layout(&config);
    assert_eq!(need.rows, 2);
    assert_eq!(need.owed, 3);
    assert_eq!(need.buffer_bytes, 2 * (1024 + 512));
    assert_eq!(need.runs, 5);
    assert_eq!(need.early, 6);
    assert_eq!(need.run_places, 2 * (5 + 6));
    let tables = |n: usize, rx: usize, tx: usize, early: usize, sacked: usize| {
        (0..n)
            .map(|_| {
                Conn::closed(
                    vec![0; rx],
                    vec![0; tx],
                    vec![Run::EMPTY; early],
                    vec![Run::EMPTY; sacked],
                )
            })
            .collect::<Vec<Conn<Vec<u8>, Vec<Run>>>>()
    };
    let rows = |n: usize, rx: usize, tx: usize| tables(n, rx, tx, 6, 5);
    let make = |rows: Vec<Conn<Vec<u8>, Vec<Run>>>, owed: usize| {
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
    assert!(make(tables(2, 1024, 512, 7, 5), 3));
    assert!(!make(tables(2, 1024, 512, 5, 5), 3));
    assert!(!make(tables(2, 1024, 512, 6, 4), 3));
    assert!(!make(tables(2, 1024, 512, 0, 0), 3));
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
        runs: runs_for(4096),
        early_runs: runs_for(4096),
        resets: 2,
    };
    let arenas = Arenas {
        rows: vec![Conn::closed(
            vec![0; 4096],
            vec![0; 4096],
            vec![Run::EMPTY; runs_for(4096)],
            vec![Run::EMPTY; runs_for(4096)],
        )],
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
        let (len, _) = crate::common::pull(&mut peer, &mut out, 0).expect("a SYN");
        let want = if port < 2 {
            Arrived::Closed
        } else {
            Arrived::Untaken
        };
        assert_eq!(small.take(&net, &out[..len], Syns::Taken, 0), want);
    }
    let mut sent = 0;
    while crate::common::pull(&mut small, &mut out, 0).is_some() {
        sent += 1;
    }
    assert_eq!(sent, 2);
}

/// RFC 9293 section 3.9.2.2 and RFC 5927 section 5.1: ICMPv4 Protocol or Port
/// Unreachable (type 3, codes 2 and 3) and `ICMPv6` Destination Unreachable
/// codes 1 and 4 are hard errors and abort a connection in SYN-SENT; soft
/// errors (`ICMPv6` type 1 codes 0 and 3) leave the connection opening.
#[test]
fn only_rfc_9293_hard_errors_abort() {
    use fictionet_interface_datagrams::IcmpMessage;
    use fictionet_layer_tcp::Effect;
    let ends = |v6: bool| Ends {
        network: if v6 {
            Network::V6 {
                source: 0x2001_0db8 << 96 | u128::from(A),
                destination: 0x2001_0db8 << 96 | u128::from(B),
            }
        } else {
            Network::V4 {
                source: A,
                destination: B,
            }
        },
        local_port: 10000,
        remote_port: 81,
    };
    let opening = |v6: bool| {
        let mut a = host(1, 5);
        a.connect(0, ends(v6), 1).unwrap();
        let mut out = vec![0u8; 1600];
        let (n, _) = crate::common::pull(&mut a, &mut out, 1).unwrap();
        let seq = seq_of(&out[..n]);
        (a, seq)
    };
    let (mut a, seq) = opening(true);
    let v6_soft = IcmpMessage {
        kind: 1,
        code: 0,
        rest: [0; 4],
    };
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, v6_soft, seq),
        Effect::Kept
    );
    assert_eq!(a.rows[0].incarnation.state, State::SynSent);
    assert_eq!(a.rows[0].incarnation.soft_error, Some(v6_soft));
    let (mut a, seq) = opening(true);
    let v6_port = IcmpMessage {
        kind: 1,
        code: 4,
        rest: [0; 4],
    };
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, v6_port, seq),
        Effect::Abort
    );
    let (mut a, seq) = opening(false);
    let v4_port = IcmpMessage {
        kind: 3,
        code: 3,
        rest: [0; 4],
    };
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, v4_port, seq),
        Effect::Abort
    );
}

/// Gap 1 (RFC 9293 §3.8.3 MUST-20..23): R1 signals negative advice to IP
/// without aborting, R2 aborts the connection and reports `Aborted`, and
/// SYN R2 obeys the >= 180 s floor.
#[test]
fn r1_r2_thresholds_and_negative_advice() {
    use fictionet_core::layer::{Pulled, Takes};
    use fictionet_interface_streams::Notice;
    use fictionet_interface_streams::tcp::TcpReport;
    let ends = Ends {
        network: Network::V4 {
            source: A,
            destination: B,
        },
        local_port: 11000,
        remote_port: 80,
    };
    let mut a = host(1, 10);
    let mut b = host(1, 20);
    b.listen(0, 80, fictionet_layer_tcp::Bound::Any).unwrap();
    a.connect(0, ends, 0).unwrap();
    assert_eq!(settle(&mut a, &mut b, 0), 3);
    a.rows[0].set_r2(10_000);
    a.rows[0].set_reports(true);
    a.rows[0].send_buffer.write(b"hello");
    row_send_written(&mut a, 0, 5).unwrap();
    let mut out = vec![0u8; 1600];
    assert!(crate::common::pull(&mut a, &mut out, 0).is_some());

    // Drop every retransmission and step past R1 (the third retransmission,
    // at about 9 s with the RTO doubling from 1 s) and R2 (10 s).
    let mut now = 0u64;
    let mut saw_neg = false;
    let mut saw_r1_report = false;
    let mut saw_abort = false;
    for _ in 0..20 {
        now += 1_500;
        a.fire_timers(now);
        if crate::common::take_advice(&mut a) {
            saw_neg = true;
        }
        while let Pulled::Up(Notice::Report(ev)) = Takes::pull(&mut a, now) {
            match ev.report {
                TcpReport::ExcessiveRetransmission => saw_r1_report = true,
                TcpReport::Aborted => saw_abort = true,
                _ => {}
            }
        }
        let _ = crate::common::pull(&mut a, &mut out, now);
    }
    assert!(saw_neg, "R1 must raise negative advice");
    assert!(saw_r1_report, "R1 must emit upward report when enabled");
    assert!(saw_abort, "R2 must abort and report Aborted");
    assert_eq!(a.rows[0].incarnation.state, State::Closed);

    // SYN R2 floor: setting r2 to 1000 ms still waits at least 180_000 ms for SYN.
    let mut syn_host = host(1, 30);
    syn_host.connect(0, ends, 0).unwrap();
    syn_host.rows[0].set_r2(1_000);
    let _ = crate::common::pull(&mut syn_host, &mut out, 0);
    syn_host.fire_timers(5_000);
    assert_eq!(
        syn_host.rows[0].incarnation.state,
        State::SynSent,
        "SYN must not abort before 180 s"
    );
}

/// Gap 2 (RFC 6298 §3 / MUST-18): non-Timestamp connections (the default)
/// estimate RTT via Karn's algorithm, ignoring retransmitted segments while
/// updating RTO on clean ACKs; opt-in Timestamps negotiate `Stamps::On` with
/// `Eff.snd.MSS = 1448` and 32-byte headers.
#[test]
fn non_timestamp_rtt_and_karn() {
    use fictionet_layer_tcp::Stamps;
    let ends = Ends {
        network: Network::V4 {
            source: A,
            destination: B,
        },
        local_port: 12000,
        remote_port: 80,
    };
    let mut a = host(1, 100);
    let mut b = host(1, 200);
    b.listen(0, 80, fictionet_layer_tcp::Bound::Any).unwrap();
    a.connect(0, ends, 0).unwrap();
    let mut out = vec![0u8; 1600];

    // Step handshake with 500 ms RTT: Timestamps are OFF by default on both ends.
    let (n, net) = crate::common::pull(&mut a, &mut out, 0).unwrap();
    b.take(&net, &out[..n], Syns::Taken, 250);
    assert!(
        matches!(b.rows[0].incarnation.agreed.stamps, Stamps::Off),
        "Timestamps must be OFF by default"
    );
    let (n, net) = crate::common::pull(&mut b, &mut out, 250).unwrap();
    a.take(&net, &out[..n], Syns::Taken, 500);
    let (n, net) = crate::common::pull(&mut a, &mut out, 500).unwrap();
    b.take(&net, &out[..n], Syns::Taken, 750);

    assert!(
        matches!(a.rows[0].incarnation.agreed.stamps, Stamps::Off),
        "default handshake negotiates Stamps::Off"
    );
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 1460);
    let rto_after_syn = a.rows[0].rto_ms();
    assert_eq!(
        rto_after_syn, 1_500,
        "Karn SYN-ACK 500 ms RTT sample must set RTO to 1500 ms"
    );

    // Send data at t=800, ACK at t=1800 (1000 ms RTT) -> RTO updates.
    crate::common::row_send(&mut a, 0, &[1u8; 16]).unwrap();
    let (n, net) = crate::common::pull(&mut a, &mut out, 800).unwrap();
    b.take(&net, &out[..n], Syns::Taken, 1_300);
    let (n, net) = crate::common::pull(&mut b, &mut out, 1_300).unwrap();
    a.take(&net, &out[..n], Syns::Taken, 1_800);
    let rto_after_data = a.rows[0].rto_ms();
    assert_ne!(
        rto_after_data, rto_after_syn,
        "clean non-TS data ACK must update RTO"
    );

    // Retransmitted segment must NOT produce a Karn sample (Karn's rule).
    crate::common::row_send(&mut a, 0, &[2u8; 16]).unwrap();
    let _dropped = crate::common::pull(&mut a, &mut out, 2_000).unwrap();
    let retransmit_at = 2_000 + a.rows[0].rto_ms() + 10;
    a.fire_timers(retransmit_at);
    let rto_backed_off = a.rows[0].rto_ms();
    let (n, net) = crate::common::pull(&mut a, &mut out, retransmit_at).unwrap();
    b.take(&net, &out[..n], Syns::Taken, retransmit_at + 10);
    let (n, net) = crate::common::pull(&mut b, &mut out, retransmit_at + 10).unwrap();
    a.take(&net, &out[..n], Syns::Taken, retransmit_at + 50);
    assert_eq!(
        a.rows[0].rto_ms(),
        rto_backed_off,
        "Karn must ignore retransmitted segment RTT"
    );
}

/// Gap 3 (RFC 9293 MUST-48/49): per-connection TOS and Hop Limit are carried
/// onto `send_of_with` through `Layer::prepare`.
#[test]
fn per_connection_tos_and_hop_limit() {
    use fictionet_core::layer::Layer;
    let ends = Ends {
        network: Network::V4 {
            source: A,
            destination: B,
        },
        local_port: 13000,
        remote_port: 80,
    };
    let mut a = host(1, 11);
    a.connect(0, ends, 0).unwrap();
    a.rows[0].set_tos(0xb8);
    assert!(a.rows[0].set_hop_limit(Some(42)));
    assert!(!a.rows[0].set_hop_limit(Some(0)), "zero hop limit rejected");
    let hdr = a.prepare(0).expect("prepared SYN");
    assert_eq!(hdr.requested.tos, 0xb8);
    assert_eq!(hdr.requested.hop_limit, Some(42));
}

/// Gap 4 (RFC 9293 MUST-12/32/47): upward `Notice::Report` delivers urgent
/// pointer arrival, normal close, and soft ICMP error; a SEND with the
/// URGENT flag sets the TCP URG flag on the wire.
#[test]
fn upward_pull_urgent_and_normal_close() {
    use fictionet_core::layer::{Pulled, Takes};
    use fictionet_interface_streams::Notice;
    use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall};
    use fictionet_layer_tcp::Bound;
    let ends = Ends {
        network: Network::V4 {
            source: A,
            destination: B,
        },
        local_port: 14000,
        remote_port: 80,
    };
    let mut a = host(1, 21);
    let mut b = host(1, 22);
    let _l = b.listen(0, 80, Bound::Any).unwrap();
    let name = a.connect(0, ends, 0).unwrap();
    assert_eq!(settle(&mut a, &mut b, 0), 3);
    b.rows[0].set_reports(true);

    // Send urgent data: written in the send room, sent with URGENT.
    a.send_room(name).expect("live").0[..6].copy_from_slice(b"urgent");
    assert_eq!(
        a.host_call(
            1,
            TcpHostCall::SendWritten {
                name,
                count: 6,
                urgent: true,
            }
        ),
        TcpHostAnswer::Taken
    );
    let mut out = vec![0u8; 1600];
    let (n, net) = crate::common::pull(&mut a, &mut out, 1).unwrap();
    assert_ne!(
        out[13] & 0x20,
        0,
        "URG flag must be set on outgoing urgent segment"
    );
    b.take(&net, &out[..n], Syns::Taken, 2);

    // Peer `b` surfaces upward TcpReport::Urgent through Takes::pull.
    let mut got_urgent = false;
    while let Pulled::Up(Notice::Report(ev)) = Takes::pull(&mut b, 2) {
        if matches!(
            ev.report,
            fictionet_interface_streams::tcp::TcpReport::Urgent { .. }
        ) {
            got_urgent = true;
        }
    }
    assert!(got_urgent, "receiver must report urgent data upward");

    // Normal close reports TcpReport::ClosedNormally on LAST-ACK / TIME-WAIT finish.
    assert_eq!(
        a.host_call(3, TcpHostCall::Close { name }),
        TcpHostAnswer::Taken
    );
    settle(&mut a, &mut b, 3);
    b.rows[0].close().unwrap();
    settle(&mut a, &mut b, 4);
    let mut got_normal = false;
    while let Pulled::Up(Notice::Report(ev)) = Takes::pull(&mut b, 5) {
        if matches!(
            ev.report,
            fictionet_interface_streams::tcp::TcpReport::ClosedNormally
        ) {
            got_normal = true;
        }
    }
    assert!(got_normal, "clean close must report Report::ClosedNormally");
}

/// Gap 5 (RFC 9293 MUST-41/42): host-level OPEN refuses a duplicate
/// 4-tuple `connect`; a passive OPEN is taken beside a `SynSent` row and
/// beside another listener on the same port ("several pending passive
/// OPENs ... with the same local socket", RFC 793 section 2.7).
#[test]
fn host_open_collision_and_must42() {
    use fictionet_interface_streams::tcp::TcpError;
    use fictionet_layer_tcp::Bound;
    let ends = Ends {
        network: Network::V4 {
            source: A,
            destination: B,
        },
        local_port: 8080,
        remote_port: 9090,
    };
    let mut h = host(3, 55);
    assert!(h.connect(0, ends, 0).is_ok());
    assert_eq!(
        h.connect(1, ends, 0),
        Err(TcpError::ConnectionAlreadyExists)
    );
    // MUST-42: passive OPEN on same port as SYN-SENT is permitted.
    assert!(h.listen(1, 8080, Bound::Any).is_ok());
    // A second passive OPEN on an overlapping bound is taken too.
    assert!(h.listen(2, 8080, Bound::V4(A)).is_ok());
}

/// Gap 6 (RFC 5961 §7 & RFC 6191): challenge-ACKs are rate-limited per
/// second, and a fresh SYN in TIME-WAIT with a higher sequence number is
/// handed to the listener on the port, whose ISS is strictly above the old
/// `SND.NXT`.
#[test]
fn challenge_ack_rate_limit_and_time_wait_reuse() {
    use fictionet_layer_tcp::{Bound, wire};
    let ends = Ends {
        network: Network::V4 {
            source: A,
            destination: B,
        },
        local_port: 15000,
        remote_port: 80,
    };
    let mut a = host(2, 31);
    let mut b = host(1, 32);
    b.listen(0, 80, Bound::Any).unwrap();
    a.connect(0, ends, 0).unwrap();
    assert_eq!(settle(&mut a, &mut b, 0), 3);

    // Only one challenge reply is allowed in the 1000 ms budget window.
    b.rows[0].set_challenge_ack_limit(1);
    for (now, answered) in [(1_000, true), (1_500, false)] {
        b.rows[0].now = now;
        b.rows[0].incarnation.ack_owed = false;
        b.rows[0].owe_challenge_ack();
        assert_eq!(b.rows[0].incarnation.ack_owed, answered);
    }
    b.rows[0].now = 2_000;
    b.rows[0].incarnation.ack_owed = false;
    b.rows[0].owe_challenge_ack();
    assert!(
        b.rows[0].incarnation.ack_owed,
        "challenge ACK budget resets after 1000 ms"
    );

    // Drive `a` into TIME-WAIT, then reopen it with a SYN carrying seq > old RCV.NXT.
    let mut out = vec![0u8; 1600];
    a.rows[0].close().unwrap();
    settle(&mut a, &mut b, 10);
    b.rows[0].close().unwrap();
    settle(&mut a, &mut b, 20);
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    let prev_snd_max = wire(a.rows[0].incarnation.send.next);
    a.listen(1, 15000, Bound::Any).unwrap();

    // Peer `b` (now CLOSED) initiates a new connection on the exact same 4-tuple
    // with a higher sequence number.
    let rev_ends = Ends {
        network: Network::V4 {
            source: B,
            destination: A,
        },
        local_port: 80,
        remote_port: 15000,
    };
    let mut b2 = host(1, 777);
    b2.connect(0, rev_ends, 5_000).unwrap();
    b2.rows[0].seat_iss(wire(a.rows[0].incarnation.recv.next).wrapping_add(100));
    let (n, net) = crate::common::pull(&mut b2, &mut out, 5_000).unwrap();
    a.take(&net, &out[..n], Syns::Taken, 5_000);
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
    assert_eq!(
        a.rows[1].incarnation.state,
        State::SynReceived,
        "RFC 6191: the higher-seq SYN in TIME-WAIT goes to the listener"
    );
    let (n2, _) = crate::common::pull(&mut a, &mut out, 5_000).unwrap();
    let new_iss = seq_of(&out[..n2]);
    assert!(
        new_iss.wrapping_sub(prev_snd_max) < 0x8000_0000 && new_iss != prev_snd_max,
        "reopened ISS must advance strictly beyond previous SND.NXT"
    );
}

fn set_lifecycle_setting(
    host: &mut Host,
    now: u64,
    setting: fictionet_interface_streams::tcp::TcpSetting,
) {
    use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall, TcpName};

    let name = TcpName {
        row: 0,
        generation: host.rows[0].generation,
    };
    assert_eq!(
        host.host_call(now, TcpHostCall::Set { name, setting }),
        TcpHostAnswer::Taken
    );
}

fn configured_listener() -> Host {
    use fictionet_interface_streams::tcp::{TcpHopLimit, TcpSetting};

    let mut listener = made(1, 2048, 3072, 32);
    listener
        .listen(0, 80, fictionet_layer_tcp::Bound::Any)
        .unwrap();
    for setting in [
        TcpSetting::Timestamps(true),
        TcpSetting::Ecn(true),
        TcpSetting::Nagle(false),
        TcpSetting::R2Ms(45_000),
        TcpSetting::UserTimeoutMs(40_000),
        TcpSetting::KeepAliveMs(30_000),
        TcpSetting::KeepAliveIntvlMs(45_000),
        TcpSetting::KeepAliveProbes(6),
        TcpSetting::FinTimeoutMs(42_000),
        TcpSetting::Reports(false),
        TcpSetting::Tos(0x28),
        TcpSetting::HopLimit(TcpHopLimit::Set(37)),
        TcpSetting::AckDelayMs(37),
        TcpSetting::Cubic(true),
        TcpSetting::ChallengeAckLimit(7),
        TcpSetting::ChallengeAckIntervalMs(2300),
    ] {
        set_lifecycle_setting(&mut listener, 1, setting);
    }
    listener
}

fn assert_lifecycle_settings(
    row: &Conn<Vec<u8>, Vec<Run>>,
    challenge_limit: u32,
    challenge_interval_ms: u64,
) {
    use fictionet_layer_tcp::{Algorithm, Ecn, Nagle, ReportSwitch, Settings};

    let Settings {
        nagle,
        r2_ms,
        user_timeout_ms,
        keep_alive_ms,
        keep_alive_intvl_ms,
        keep_alive_probes,
        fin_timeout_ms,
        reports,
        tos,
        hop_limit,
        offer_timestamps,
        offer_ecn,
        ack_delay_ms,
        algorithm,
        challenge_limit: actual_limit,
        challenge_interval_ms: actual_interval,
    } = row.settings;
    #[cfg(feature = "cubic")]
    let expected_algorithm = Algorithm::Cubic;
    #[cfg(not(feature = "cubic"))]
    let expected_algorithm = Algorithm::Reno;
    assert_eq!(nagle, Nagle::Off);
    assert_eq!(r2_ms, 45_000);
    assert_eq!(user_timeout_ms, 40_000);
    assert_eq!(keep_alive_ms, 30_000);
    assert_eq!(keep_alive_intvl_ms, 45_000);
    assert_eq!(keep_alive_probes, 6);
    assert_eq!(fin_timeout_ms, 42_000);
    assert_eq!(reports, ReportSwitch::Off);
    assert_eq!(tos, 0x28);
    assert_eq!(hop_limit, Some(37));
    assert!(offer_timestamps);
    assert_eq!(offer_ecn, Ecn::On);
    assert_eq!(ack_delay_ms, 37);
    assert_eq!(algorithm, expected_algorithm);
    assert_eq!(actual_limit, challenge_limit);
    assert_eq!(actual_interval, challenge_interval_ms);
    assert_eq!(row.recv_buffer.capacity(), 2048);
    assert_eq!(row.send_buffer.capacity(), 3072);
}

const LIFECYCLE_NETWORK: Network = Network::V4 {
    source: A,
    destination: B,
};
const LIFECYCLE_ENDS: Ends = Ends {
    network: LIFECYCLE_NETWORK,
    local_port: 10000,
    remote_port: 80,
};

fn listener_in_time_wait(unread: &[u8], challenge_acks: u32) -> (Host, Host) {
    let mut peer = host(1, 31);
    let mut listener = configured_listener();
    peer.connect(0, LIFECYCLE_ENDS, 2).unwrap();
    assert_eq!(settle(&mut peer, &mut listener, 2), 3);
    assert_eq!(listener.rows[0].incarnation.state, State::Established);
    assert_lifecycle_settings(&listener.rows[0], 7, 2300);

    if !unread.is_empty() {
        assert_eq!(
            crate::common::row_send(&mut peer, 0, unread).unwrap(),
            unread.len()
        );
        settle(&mut peer, &mut listener, 3);
    }
    let in_window =
        fictionet_layer_tcp::wire(listener.rows[0].incarnation.recv.next).wrapping_add(1);
    let pace = crate::conn::INVALID_RATELIMIT_MS;
    for i in 0..u64::from(challenge_acks) {
        let now = 4 + pace * i;
        receive_lifecycle_segment(&mut listener, now, in_window, fictionet_layer_tcp::RST);
        assert_eq!(settle(&mut peer, &mut listener, now), 1);
    }
    let later = pace * u64::from(challenge_acks);
    listener.rows[0].close().unwrap();
    settle(&mut peer, &mut listener, 10 + later);
    peer.rows[0].close().unwrap();
    settle(&mut peer, &mut listener, 20 + later);
    assert_eq!(listener.rows[0].incarnation.state, State::TimeWait);
    assert_eq!(peer.rows[0].incarnation.state, State::Closed);
    (peer, listener)
}

fn receive_lifecycle_segment(listener: &mut Host, now: u64, sequence: u32, flags: u8) {
    use fictionet_proto_tcp::segment::{self, Outgoing, Summary};

    let outgoing = Outgoing {
        source_port: LIFECYCLE_ENDS.local_port,
        destination_port: LIFECYCLE_ENDS.remote_port,
        sequence,
        acknowledgment: 0,
        flags,
        window: 4096,
        urgent: 0,
        options: Summary::absent(),
    };
    let header = segment::encode(&LIFECYCLE_NETWORK, &outgoing, &[]).unwrap();
    assert_eq!(
        listener.take(
            &LIFECYCLE_NETWORK,
            &header.bytes[..usize::from(header.len)],
            Syns::Taken,
            now,
        ),
        Arrived::Row(0)
    );
}

#[test]
fn unread_text_keeps_the_time_wait_incarnation() {
    let unread = b"read after close";
    let (_, mut listener) = listener_in_time_wait(unread, 0);
    let deadline = listener.rows[0].incarnation.timers.time_wait;
    let next = listener.rows[0].incarnation.recv.next;
    assert_eq!(listener.rows[0].readable(), (unread.as_slice(), &[][..]));

    let new_syn = fictionet_layer_tcp::wire(next).wrapping_add(100);
    receive_lifecycle_segment(&mut listener, 100, new_syn, fictionet_layer_tcp::SYN);

    assert_eq!(listener.rows[0].incarnation.state, State::TimeWait);
    assert_eq!(listener.rows[0].incarnation.timers.time_wait, deadline);
    assert_eq!(listener.rows[0].incarnation.recv.next, next);
    assert_eq!(listener.rows[0].readable(), (unread.as_slice(), &[][..]));
}

#[test]
fn settings_survive_return_to_listen() {
    let mut listener = configured_listener();
    receive_lifecycle_segment(&mut listener, 100, 4000, fictionet_layer_tcp::SYN);
    assert_eq!(listener.rows[0].incarnation.state, State::SynReceived);
    receive_lifecycle_segment(&mut listener, 101, 4001, fictionet_layer_tcp::RST);
    assert_eq!(listener.rows[0].incarnation.state, State::Listen);
    assert_lifecycle_settings(&listener.rows[0], 7, 2300);

    receive_lifecycle_segment(&mut listener, 102, 5000, fictionet_layer_tcp::SYN);
    assert_eq!(listener.rows[0].incarnation.state, State::SynReceived);
    assert_lifecycle_settings(&listener.rows[0], 7, 2300);
}

/// Gap 7 (RFC 2018 / RFC 6675 SACK & RFC 3168 ECN): SACK negotiates in the
/// handshake, out-of-order segments emit SACK blocks, RTO clears SACKed
/// scoreboard, and ECN negotiates ECE/CWR and reduces cwnd on IP CE.
#[test]
fn sack_and_ecn_end_to_end() {
    use fictionet_layer_tcp::{Bound, Ecn, Sack};
    let ends = Ends {
        network: Network::V4 {
            source: A,
            destination: B,
        },
        local_port: 16000,
        remote_port: 80,
    };
    let mut a = host(1, 41);
    let mut b = host(1, 42);
    b.listen(0, 80, Bound::Any).unwrap();
    a.connect(0, ends, 0).unwrap();
    a.rows[0].set_ecn(true);
    b.rows[0].set_ecn(true);
    assert_eq!(settle(&mut a, &mut b, 0), 3);
    assert!(
        matches!(a.rows[0].incarnation.agreed.sack, Sack::On),
        "SACK must negotiate on"
    );
    assert!(
        matches!(b.rows[0].incarnation.agreed.sack, Sack::On),
        "peer SACK must negotiate on"
    );
    assert!(
        matches!(a.rows[0].incarnation.agreed.ecn, Ecn::On),
        "ECN must negotiate on"
    );
    assert!(
        matches!(b.rows[0].incarnation.agreed.ecn, Ecn::On),
        "peer ECN must negotiate on"
    );

    // Send 2 segments, drop the first, deliver the second with IP CE=true.
    let mss = usize::try_from(a.rows[0].incarnation.agreed.send_mss).unwrap();
    assert_eq!(
        crate::common::row_send(&mut a, 0, &vec![0xAB; mss * 2]).unwrap(),
        mss * 2
    );
    let mut out = vec![0u8; 1600];
    let _dropped = crate::common::pull(&mut a, &mut out, 10).unwrap();
    let (n2, net2) = crate::common::pull(&mut a, &mut out, 10).unwrap();
    b.take_with_ce(&net2, &out[..n2], Syns::Taken, true, 15);
    assert_eq!(b.rows[0].early.len, 1, "out-of-order block queued");
    assert!(
        b.rows[0].incarnation.ecn.ece_owed,
        "CE must trigger ECE echo on receiver"
    );

    // Pull SACK+ECE ACK from `b` and feed to `a`.
    let (ack_len, ack_net) = crate::common::pull(&mut b, &mut out, 15).unwrap();
    assert_ne!(out[13] & 0x40, 0, "ECE flag must be set on ACK");
    let cwnd_before = a.rows[0].incarnation.congestion.cwnd;
    a.take(&ack_net, &out[..ack_len], Syns::Taken, 20);
    assert_eq!(a.rows[0].sacked.len, 1, "sender must record SACKed range");
    assert!(
        a.rows[0].incarnation.congestion.cwnd < cwnd_before,
        "ECE must reduce sender cwnd"
    );
    assert!(
        a.rows[0].incarnation.ecn.cwr_owed,
        "sender must arm CWR after ECE"
    );

    // RTO must clear the SACK scoreboard (RFC 6675 §5.1 / TimeoutResendOk).
    let rto_at = 20 + a.rows[0].rto_ms() + 50;
    a.fire_timers(rto_at);
    assert_eq!(a.rows[0].sacked.len, 0, "RTO must clear SACKed ranges");
}

/// An open pair whose receiver `b` has run tables of `runs` places, and
/// `count` segments of 20 octets from `a`, none yet given to `b`. One
/// segment of 20 octets goes first and is acknowledged, so SND.UNA has
/// moved and the initial window's segment count (RFC 5681 section 3.1)
/// no longer limits the `count` that follow; `b` reads it, so its receive
/// buffer is empty and its run tables untouched.
fn pair_with_segments(runs: usize, count: usize) -> (Host, Host, Vec<Vec<u8>>) {
    let mut a = made_with_runs(1, 4096, 4096, 64, 51);
    let mut b = made_with_runs(1, 4096, 4096, runs, 52);
    b.listen(0, 80, fictionet_layer_tcp::Bound::Any).unwrap();
    let ends = Ends {
        network: Network::V4 {
            source: A,
            destination: B,
        },
        local_port: 17000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
    assert_eq!(settle(&mut a, &mut b, 1), 3);
    assert!(matches!(
        b.rows[0].incarnation.agreed.sack,
        fictionet_layer_tcp::Sack::On
    ));
    row_set(
        &mut a,
        0,
        fictionet_interface_streams::tcp::TcpSetting::Nagle(false),
    );
    crate::common::row_send(&mut a, 0, &[7; 20]).unwrap();
    settle(&mut a, &mut b, 2);
    assert_eq!(
        a.rows[0].send_buffer.len, 0,
        "the first segment is acknowledged"
    );
    let have = b.rows[0].recv_buffer.len;
    b.rows[0].consume(have);
    let mut out = vec![0u8; 1600];
    let segments = (0..count)
        .map(|_| {
            crate::common::row_send(&mut a, 0, &[7; 20]).unwrap();
            let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
            out[..n].to_vec()
        })
        .collect();
    (a, b, segments)
}

/// The SACK blocks of the segment in `out`, as `(left, right)`.
fn sack_blocks(out: &[u8]) -> Vec<(u32, u32)> {
    let header = usize::from(out[12] >> 4) * 4;
    let word = |at: usize| u32::from_be_bytes([out[at], out[at + 1], out[at + 2], out[at + 3]]);
    let mut blocks = Vec::new();
    let mut at = 20;
    while at < header {
        match out[at] {
            0 => break,
            1 => at += 1,
            kind => {
                let len = usize::from(out[at + 1]);
                if kind == 5 {
                    let mut block = at + 2;
                    while block < at + len {
                        blocks.push((word(block), word(block + 4)));
                        block += 8;
                    }
                }
                at += len;
            }
        }
    }
    blocks
}

/// The run tables hold as many runs as their arenas have places (RFC 9293
/// section 3.10.7.4, RFC 2018 section 4). A receiver with tables of 64
/// places keeps 40 runs of early text, each apart from the next, and its
/// acknowledgment reports the newest first. With tables of 4 places the
/// fifth new run is not held, as a segment lost on the way, and nothing
/// held is dropped for it (RFC 2018 section 8), while text that joins a
/// run it holds is still taken.
#[test]
fn run_tables_hold_as_many_runs_as_their_arenas() {
    let up = Network::V4 {
        source: A,
        destination: B,
    };
    let mut out = vec![0u8; 1600];

    let (_a, mut b, segments) = pair_with_segments(64, 81);
    let next = b.rows[0].incarnation.recv.next;
    for k in 0..40 {
        b.take(&up, &segments[2 * k + 1], Syns::Taken, 3);
        assert_eq!(b.rows[0].early.len, k + 1, "run {k} is kept");
    }
    assert_eq!(
        b.rows[0].incarnation.recv.next, next,
        "nothing is in order yet"
    );
    for (k, run) in b.rows[0].early.rows[..40].iter().enumerate() {
        let start = next + 20 * (2 * k as u64 + 1);
        assert_eq!((run.start, run.end), (start, start + 20), "run {k}");
    }
    let (n, _) = crate::common::pull(&mut b, &mut out, 3).unwrap();
    let blocks = sack_blocks(&out[..n]);
    let newest = seq_of(&segments[79]);
    assert_eq!(blocks.len(), 4, "four blocks without Timestamps");
    assert_eq!(blocks[0], (newest, newest.wrapping_add(20)), "newest first");
    let prev = seq_of(&segments[77]);
    assert_eq!(
        blocks[1],
        (prev, prev.wrapping_add(20)),
        "most recently reported second"
    );
    b.take(&up, &segments[0], Syns::Taken, 4);
    assert_eq!(
        b.rows[0].incarnation.recv.next,
        next + 40,
        "the first run joined"
    );
    assert_eq!(b.rows[0].early.len, 39);

    let (_a, mut b, segments) = pair_with_segments(4, 11);
    let next = b.rows[0].incarnation.recv.next;
    for k in 0..4 {
        b.take(&up, &segments[2 * k + 1], Syns::Taken, 3);
    }
    assert_eq!(b.rows[0].early.len, 4);
    let four: Vec<Run> = b.rows[0].early.rows[..4].to_vec();
    b.take(&up, &segments[9], Syns::Taken, 3);
    assert_eq!(b.rows[0].early.len, 4, "the fifth run is not held");
    assert_eq!(
        &b.rows[0].early.rows[..4],
        &four[..],
        "nothing held is dropped"
    );
    let (n, _) = crate::common::pull(&mut b, &mut out, 3).unwrap();
    let refused = seq_of(&segments[9]);
    let latest = seq_of(&segments[7]);
    let blocks = sack_blocks(&out[..n]);
    assert!(
        !blocks.contains(&(refused, refused.wrapping_add(20))),
        "the segment not held is not reported"
    );
    assert_eq!(
        blocks[0],
        (latest, latest.wrapping_add(20)),
        "RFC 2018 §4: the first SACK block reports the latest segment held"
    );
    b.take(&up, &segments[2], Syns::Taken, 4);
    assert_eq!(b.rows[0].early.len, 3, "text joining two runs is taken");
    let run = b.rows[0].early.rows[0];
    assert_eq!((run.start, run.end), (next + 20, next + 80));
}

/// RFC 6675 loss recovery: two segments of one window are lost. With SACK
/// agreed, the sender sends exactly those two again, the second one on the
/// scoreboard's word while SND.UNA still waits for the first (`NextSeg`
/// rule 1, with the pipe leaving room), no timer runs, and fast recovery
/// ends at ssthresh once the whole window is acknowledged.
#[test]
fn sack_repairs_two_losses_of_one_window_without_a_timeout() {
    use fictionet_layer_tcp::{Bound, Recovery, Repair, Sack};
    let ends = Ends {
        network: Network::V4 {
            source: A,
            destination: B,
        },
        local_port: 16001,
        remote_port: 80,
    };
    let up = Network::V4 {
        source: A,
        destination: B,
    };
    let down = Network::V4 {
        source: B,
        destination: A,
    };
    let mut a = made(1, 1 << 17, 1 << 17, 51);
    let mut b = made(1, 1 << 17, 1 << 17, 52);
    b.listen(0, 80, Bound::Any).unwrap();
    a.connect(0, ends, 0).unwrap();
    assert_eq!(settle(&mut a, &mut b, 0), 3);
    assert!(matches!(a.rows[0].incarnation.agreed.sack, Sack::On));
    assert!(matches!(
        a.rows[0].incarnation.congestion.repair,
        Repair::Sack
    ));
    row_set(
        &mut a,
        0,
        fictionet_interface_streams::tcp::TcpSetting::Nagle(false),
    );
    let mss = usize::try_from(a.rows[0].incarnation.agreed.send_mss).unwrap();

    // Slow start until cwnd holds sixteen segments.
    let mut now = 1;
    let mut wrote = 0usize;
    let mut read = 0usize;
    while a.rows[0].incarnation.congestion.cwnd < 16 * mss as u64 {
        wrote += crate::common::row_send(&mut a, 0, &vec![7; 4 * mss]).unwrap();
        settle(&mut a, &mut b, now);
        let have = b.rows[0].recv_buffer.len;
        b.rows[0].consume(have);
        read += have;
        now += 1;
    }
    assert_eq!(read, wrote);
    settle(&mut a, &mut b, now);

    // Sixteen segments go; the second and the fifth are lost.
    wrote += crate::common::row_send(&mut a, 0, &vec![9; 16 * mss]).unwrap();
    let mut out = vec![0u8; 1600];
    let mut acks: Vec<Vec<u8>> = Vec::new();
    let mut ack = vec![0u8; 1600];
    let mut sent = 0;
    while let Some((n, net)) = crate::common::pull(&mut a, &mut out, now) {
        assert_eq!(net, up);
        sent += 1;
        if sent == 2 || sent == 5 {
            continue;
        }
        let _ = b.take(&up, &out[..n], Syns::Taken, now);
        while let Some((m, _)) = crate::common::pull(&mut b, &mut ack, now) {
            acks.push(ack[..m].to_vec());
        }
    }
    assert_eq!(sent, 16);
    assert_eq!(b.rows[0].early.len, 2, "two runs wait past the first hole");
    let max = a.rows[0].incarnation.send.max;
    let flight = max - a.rows[0].incarnation.send.una;

    // The ACKs come back; every segment the sender then sends is one sent
    // before, and goes to the receiver, whose ACKs come back in turn.
    let mut again = Vec::new();
    let mut at = 0;
    while at < acks.len() {
        let _ = a.take(&down, &acks[at], Syns::Taken, now);
        at += 1;
        while let Some((n, _)) = crate::common::pull(&mut a, &mut out, now) {
            let seq = u32::from_be_bytes([out[4], out[5], out[6], out[7]]);
            again.push(seq);
            let _ = b.take(&up, &out[..n], Syns::Taken, now);
            while let Some((m, _)) = crate::common::pull(&mut b, &mut ack, now) {
                acks.push(ack[..m].to_vec());
            }
        }
    }
    let first = (max - 16 * mss as u64) as u32;
    assert_eq!(
        again,
        vec![
            first.wrapping_add(mss as u32),
            first.wrapping_add(4 * mss as u32)
        ],
        "exactly the two lost segments go again, in order"
    );
    assert_eq!(
        a.rows[0].incarnation.send.una, max,
        "the whole window is acknowledged"
    );
    assert!(matches!(
        a.rows[0].incarnation.congestion.recovery,
        Recovery::None
    ));
    assert_eq!(
        a.rows[0].incarnation.congestion.cwnd, a.rows[0].incarnation.congestion.ssthresh,
        "fast recovery ends at ssthresh"
    );
    // The first of the sixteen was acknowledged before the third duplicate
    // ACK: equation (4) halves the fifteen then outstanding.
    assert_eq!(
        a.rows[0].incarnation.congestion.ssthresh,
        (flight - mss as u64) / 2
    );
    assert_eq!(a.rows[0].sacked.len, 0);
    assert_eq!(b.rows[0].recv_buffer.len, 16 * mss);
    let (x, y) = b.rows[0].readable();
    assert!(x.iter().chain(y).all(|&o| o == 9));
    let _ = wrote;
}

/// RFC 6582 without SACK is unchanged by the scoreboard: with reordering
/// and no loss, a SACK sender in fast recovery sends nothing again on the
/// partial acknowledgment that follows (the scoreboard shows nothing
/// lost), where the first unacknowledged segment would go again without
/// SACK.
#[test]
fn sack_partial_ack_sends_nothing_again_without_a_lost_segment() {
    use fictionet_layer_tcp::{Bound, Recovery};
    let ends = Ends {
        network: Network::V4 {
            source: A,
            destination: B,
        },
        local_port: 16002,
        remote_port: 80,
    };
    let up = Network::V4 {
        source: A,
        destination: B,
    };
    let down = Network::V4 {
        source: B,
        destination: A,
    };
    let mut a = made(1, 1 << 17, 1 << 17, 61);
    let mut b = made(1, 1 << 17, 1 << 17, 62);
    b.listen(0, 80, Bound::Any).unwrap();
    a.connect(0, ends, 0).unwrap();
    assert_eq!(settle(&mut a, &mut b, 0), 3);
    row_set(
        &mut a,
        0,
        fictionet_interface_streams::tcp::TcpSetting::Nagle(false),
    );
    let mss = usize::try_from(a.rows[0].incarnation.agreed.send_mss).unwrap();
    let mut now = 1;
    while a.rows[0].incarnation.congestion.cwnd < 16 * mss as u64 {
        crate::common::row_send(&mut a, 0, &vec![7; 4 * mss]).unwrap();
        settle(&mut a, &mut b, now);
        let have = b.rows[0].recv_buffer.len;
        b.rows[0].consume(have);
        now += 1;
    }
    settle(&mut a, &mut b, now);

    // Twelve segments go; the first arrives after the next five.
    crate::common::row_send(&mut a, 0, &vec![9; 12 * mss]).unwrap();
    let mut out = vec![0u8; 1600];
    let mut held = Vec::new();
    let mut acks: Vec<Vec<u8>> = Vec::new();
    let mut ack = vec![0u8; 1600];
    let mut sent = 0;
    while let Some((n, _)) = crate::common::pull(&mut a, &mut out, now) {
        sent += 1;
        if sent == 1 {
            held = out[..n].to_vec();
            continue;
        }
        let _ = b.take(&up, &out[..n], Syns::Taken, now);
        if sent == 6 {
            let _ = b.take(&up, &held, Syns::Taken, now);
        }
        while let Some((m, _)) = crate::common::pull(&mut b, &mut ack, now) {
            acks.push(ack[..m].to_vec());
        }
    }
    assert_eq!(sent, 12);
    let max = a.rows[0].incarnation.send.max;
    let first = (max - 12 * mss as u64) as u32;

    // Four duplicate ACKs: fast retransmit of the first segment.
    let mut again = Vec::new();
    let mut at = 0;
    while at < 4 {
        let _ = a.take(&down, &acks[at], Syns::Taken, now);
        at += 1;
    }
    assert!(matches!(
        a.rows[0].incarnation.congestion.recovery,
        Recovery::Fast
    ));
    let ssthresh = a.rows[0].incarnation.congestion.ssthresh;
    while let Some((n, _)) = crate::common::pull(&mut a, &mut out, now) {
        again.push(u32::from_be_bytes([out[4], out[5], out[6], out[7]]));
        let _ = b.take(&up, &out[..n], Syns::Taken, now);
        while let Some((m, _)) = crate::common::pull(&mut b, &mut ack, now) {
            acks.push(ack[..m].to_vec());
        }
    }
    assert_eq!(again, vec![first], "the fast retransmit, and nothing else");

    // The rest are partial acknowledgments, then the full one.
    while at < acks.len() {
        let _ = a.take(&down, &acks[at], Syns::Taken, now);
        at += 1;
        assert!(
            a.rows[0].incarnation.send.una > max
                || a.rows[0].incarnation.congestion.cwnd <= ssthresh + 3 * mss as u64,
            "cwnd stays within what the scoreboard shows"
        );
        while let Some((n, _)) = crate::common::pull(&mut a, &mut out, now) {
            let seq = u32::from_be_bytes([out[4], out[5], out[6], out[7]]);
            assert!(
                seq.wrapping_sub(first) >= 12 * mss as u32,
                "no segment goes again on a partial acknowledgment"
            );
            let _ = b.take(&up, &out[..n], Syns::Taken, now);
            while let Some((m, _)) = crate::common::pull(&mut b, &mut ack, now) {
                acks.push(ack[..m].to_vec());
            }
        }
    }
    assert_eq!(a.rows[0].incarnation.send.una, max);
    assert!(matches!(
        a.rows[0].incarnation.congestion.recovery,
        Recovery::None
    ));
    assert_eq!(a.rows[0].incarnation.congestion.cwnd, ssthresh);
}

/// RFC 9438 pure-integer fixed-point CUBIC: verifies exact cube root, K,
/// `W_cubic`, fast convergence (17/20), beta=0.7 multiplicative decrease,
/// timeout reset, and per-connection selection alongside default Reno.
#[cfg(feature = "cubic")]
#[test]
fn cubic_rfc9438_fixed_point() {
    use fictionet_layer_tcp::{
        Algorithm, Cubic, cubic_k_ms, cubic_on_loss, cubic_ssthresh, cubic_timeout, cubic_w, icbrt,
    };
    // Exact integer floor cube root across boundaries.
    assert_eq!(icbrt(0), 0);
    assert_eq!(icbrt(1), 1);
    assert_eq!(icbrt(7), 1);
    assert_eq!(icbrt(8), 2);
    assert_eq!(icbrt(27), 3);
    assert_eq!(icbrt(1_000_000_000), 1_000);
    assert_eq!(icbrt(u64::MAX), 2_642_245);

    // K_ms and W_cubic at t=K return W_max; t>K grows convexly.
    let mss = 1_460u64;
    let w_max = 100 * mss;
    let cwnd_epoch = 70 * mss;
    let k = cubic_k_ms(w_max, cwnd_epoch, mss);
    assert!(k > 4_000 && k < 4_500, "K should be ~4217 ms, got {k}");
    assert_eq!(cubic_w(w_max, k, mss, k), w_max);
    assert!(cubic_w(w_max, k, mss, k + 1_000) > w_max);

    // Loss sets ssthresh = max(7/10 * flight, 2 * mss) and applies fast convergence.
    let mut cong = fictionet_layer_tcp::Congestion::new(mss);
    cong.cwnd = 100 * mss;
    let cb = Cubic::INITIAL;
    assert_eq!(cubic_ssthresh(100 * mss, mss), 70 * mss);
    let (cong1, cb1) = cubic_on_loss(cong, cb, 100 * mss);
    assert_eq!(cong1.cwnd, 70 * mss);
    assert_eq!(cong1.ssthresh, 70 * mss);
    assert_eq!(cb1.w_max, 100 * mss);
    // Second loss at lower cwnd triggers fast convergence: w_max = 17/20 * cwnd.
    let mut cong_low = cong1;
    cong_low.cwnd = 80 * mss;
    let (_cong2, cb2) = cubic_on_loss(cong_low, cb1, 80 * mss);
    assert_eq!(cb2.w_max, 68 * mss);

    // Timeout resets cwnd to 1*MSS and ssthresh to 7/10*flight.
    let (cong_to, _cb_to) = cubic_timeout(cong1, cb1, 60 * mss, 100 * mss, false);
    assert_eq!(cong_to.cwnd, mss);
    assert_eq!(cong_to.ssthresh, 42 * mss);

    // Per-connection selection keeps Reno as default and supports Cubic.
    let mut conn = Conn::closed(
        vec![0; 4096],
        vec![0; 4096],
        vec![Run::EMPTY; runs_for(4096)],
        vec![Run::EMPTY; runs_for(4096)],
    );
    assert_eq!(conn.settings.algorithm, Algorithm::Reno);
    conn.set_congestion_control(Algorithm::Cubic);
    assert_eq!(conn.settings.algorithm, Algorithm::Cubic);
}

/// A corrupted established data segment or pure ACK taking the speculative
/// fused RX path is dropped with zero observable state change, and a valid
/// retransmission is received cleanly with exact bytes.
#[test]
fn speculative_fused_rx_drops_corrupted_checksum_cleanly() {
    let (mut a, mut b) = open_pair();
    let payload = b"speculative-rx-check-payload-0123456789abcdef";
    assert_eq!(
        crate::common::row_send(&mut a, 0, payload).unwrap(),
        payload.len()
    );
    let mut out = vec![0u8; 1600];
    let (len, net) = crate::common::pull(&mut a, &mut out, 10).expect("data segment");

    let recv_next_before = b.rows[0].incarnation.recv.next;
    let recv_len_before = b.rows[0].recv_buffer.len;
    let ts_before = b.rows[0].incarnation.ts_recent;
    let ack_owed_before = b.rows[0].incarnation.ack_owed;

    let mut bad = out[..len].to_vec();
    bad[len - 1] ^= 0x80;
    assert!(matches!(
        b.take(&net, &bad, Syns::Taken, 10),
        Arrived::Dropped
    ));
    assert_eq!(b.rows[0].incarnation.recv.next, recv_next_before);
    assert_eq!(b.rows[0].recv_buffer.len, recv_len_before);
    assert_eq!(b.rows[0].incarnation.ts_recent, ts_before);
    assert_eq!(b.rows[0].incarnation.ack_owed, ack_owed_before);

    // Delivering the uncorrupted segment overwrites the speculative free tail
    // and commits exact payload bytes.
    assert!(matches!(
        b.take(&net, &out[..len], Syns::Taken, 10),
        Arrived::Row(0)
    ));
    assert_eq!(b.rows[0].recv_buffer.len, payload.len());
    let got = crate::common::received(&b);
    b.rows[0].consume(payload.len());
    assert_eq!(&got, payload);

    // Pure ACK with corrupted checksum is also dropped cleanly.
    let (ack_len, ack_net) = crate::common::pull(&mut b, &mut out, 10).expect("pure ACK");
    let una_before = a.rows[0].incarnation.send.una;
    let mut bad_ack = out[..ack_len].to_vec();
    bad_ack[17] ^= 1;
    assert!(matches!(
        a.take(&ack_net, &bad_ack, Syns::Taken, 10),
        Arrived::Dropped
    ));
    assert_eq!(a.rows[0].incarnation.send.una, una_before);
    assert!(matches!(
        a.take(&ack_net, &out[..ack_len], Syns::Taken, 10),
        Arrived::Row(0)
    ));
    assert_eq!(
        a.rows[0].incarnation.send.una,
        una_before + payload.len() as u64
    );
}

/// Decision 4: RFC 7323 Timestamps are off by default (`Eff.snd.MSS = 1460`,
/// 20-byte established headers) and negotiate `Stamps::On` (`Eff.snd.MSS = 1448`,
/// 32-byte headers) when enabled via `Conn::set_timestamps(true)` on both ends.
#[test]
fn timestamps_opt_in_and_default_off() {
    use fictionet_layer_tcp::Stamps;
    let ends = Ends {
        network: Network::V4 {
            source: A,
            destination: B,
        },
        local_port: 13000,
        remote_port: 80,
    };

    // 1. One-sided opt-in (active offers, passive default-off) stays Stamps::Off.
    let mut a = host(1, 301);
    let mut b = host(1, 302);
    b.listen(0, 80, fictionet_layer_tcp::Bound::Any).unwrap();
    a.connect(0, ends, 1).unwrap();
    a.rows[0].set_timestamps(true);
    settle(&mut a, &mut b, 2);
    assert!(matches!(a.rows[0].incarnation.agreed.stamps, Stamps::Off));
    assert!(matches!(b.rows[0].incarnation.agreed.stamps, Stamps::Off));
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 1460);

    // 2. Both ends opt in: negotiates Stamps::On, Eff.snd.MSS = 1448, 32-byte headers.
    let mut a = host(1, 303);
    let mut b = host(1, 304);
    b.listen(0, 80, fictionet_layer_tcp::Bound::Any).unwrap();
    a.connect(0, ends, 1).unwrap();
    a.rows[0].set_timestamps(true);
    b.rows[0].set_timestamps(true);
    settle(&mut a, &mut b, 2);
    assert!(matches!(a.rows[0].incarnation.agreed.stamps, Stamps::On));
    assert!(matches!(b.rows[0].incarnation.agreed.stamps, Stamps::On));
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 1448);
    assert_eq!(b.rows[0].incarnation.agreed.send_mss, 1448);
    assert_eq!(crate::common::row_send(&mut a, 0, b"hello").unwrap(), 5);
    let mut out = vec![0u8; 1600];
    let (n, net) = crate::common::pull(&mut a, &mut out, 10).unwrap();
    assert_eq!(n, 32 + 5, "32-byte header with Timestamps option");
    let _ = b.take(&net, &out[..n], Syns::Taken, 15);
    assert_eq!(
        b.rows[0].incarnation.ts_recent,
        10u32.wrapping_add(a.rows[0].incarnation.send_cold.ts_offset)
    );
}
/// A second expiry before emission still uses the current segment size.
#[test]
fn ssthresh_recomputed_when_timer_resend_has_not_been_sent() {
    use fictionet_layer_tcp::Algorithm;
    check_ssthresh_after_unsent_timer_resend(Algorithm::Reno, Some(2 * 512), false);
    #[cfg(feature = "cubic")]
    check_ssthresh_after_unsent_timer_resend(Algorithm::Cubic, Some(2 * 512), false);
}

/// A timer resend the lower layer refuses counts as sent and lost on the wire,
/// as the endpoint record logs it: the next expiry holds ssthresh (RFC 5681
/// section 3.1, equation 4).
#[test]
fn ssthresh_held_when_the_lower_layer_refuses_the_timer_resend() {
    use fictionet_layer_tcp::Algorithm;
    check_ssthresh_after_unsent_timer_resend(Algorithm::Reno, None, true);
    #[cfg(feature = "cubic")]
    check_ssthresh_after_unsent_timer_resend(Algorithm::Cubic, None, true);
}

/// `expected` is the ssthresh after the second expiry, or `None` when that
/// expiry holds it.
fn check_ssthresh_after_unsent_timer_resend(
    algorithm: fictionet_layer_tcp::Algorithm,
    expected: Option<u64>,
    refuse: bool,
) {
    use fictionet_interface_datagrams::IcmpMessage;
    let (mut sender, _) = open_pair();
    sender.rows[0].set_congestion_control(algorithm);
    crate::common::row_send(&mut sender, 0, &[1; 1000]).unwrap();
    let mut out = [0; 1600];
    crate::common::pull(&mut sender, &mut out, 10).unwrap();
    let una = sender.rows[0].incarnation.send.una;
    assert_eq!(sender.rows[0].incarnation.send.max - una, 1000);
    let mss = sender.rows[0].incarnation.congestion.mss;
    assert!(mss > 500);

    let first_expiry = sender.rows[0].incarnation.timers.retransmit;
    sender.fire_timers(first_expiry);
    assert_eq!(sender.rows[0].incarnation.congestion.ssthresh, 2 * mss);
    assert_eq!(sender.rows[0].incarnation.send.next, una);
    crate::common::icmp_error(
        &mut sender,
        0,
        IcmpMessage {
            kind: 3,
            code: 4,
            rest: [0, 0, 2, 40],
        },
        fictionet_layer_tcp::wire(una),
    );
    assert_eq!(sender.rows[0].incarnation.congestion.mss, 512);
    assert_eq!(sender.rows[0].incarnation.send.next, una);
    if refuse {
        assert!(crate::common::prepare(&mut sender, first_expiry).is_some());
        sender.unsent_chosen(first_expiry);
    }
    let held = sender.rows[0].incarnation.congestion.ssthresh;
    sender.fire_timers(sender.rows[0].incarnation.timers.retransmit);
    assert_eq!(
        sender.rows[0].incarnation.congestion.ssthresh,
        expected.unwrap_or(held)
    );
}

/// RFC 5681 section 3.1: "when a TCP sender detects segment loss using the
/// retransmission timer and the given segment has already been
/// retransmitted by way of the retransmission timer at least once, the
/// value of ssthresh is held constant". Eighty segments of 100 octets are
/// lost; the timer's retransmission goes again from SND.UNA as one full
/// segment and is lost too; the first original segment then arrives late,
/// and its ACK moves SND.UNA to an octet inside that timer retransmission.
/// At the next expiry the segment at SND.UNA was already retransmitted by
/// the timer, so ssthresh stays as the first expiry set it.
#[test]
fn ssthresh_held_when_the_octet_at_snd_una_was_resent_by_the_timer() {
    use fictionet_layer_tcp::Bound;
    let ends = Ends {
        network: Network::V4 {
            source: A,
            destination: B,
        },
        local_port: 16101,
        remote_port: 80,
    };
    let up = Network::V4 {
        source: A,
        destination: B,
    };
    let down = Network::V4 {
        source: B,
        destination: A,
    };
    let mut a = made(1, 1 << 17, 1 << 17, 61);
    let mut b = made(1, 1 << 17, 1 << 17, 62);
    b.listen(0, 80, Bound::Any).unwrap();
    a.connect(0, ends, 0).unwrap();
    assert_eq!(settle(&mut a, &mut b, 0), 3);
    row_set(
        &mut a,
        0,
        fictionet_interface_streams::tcp::TcpSetting::Nagle(false),
    );
    let mss = a.rows[0].incarnation.congestion.mss;

    // Slow start until cwnd holds more than the eighty small segments.
    let mut now = 1;
    while a.rows[0].incarnation.congestion.cwnd < 16 * mss {
        crate::common::row_send(&mut a, 0, &vec![7; 4 * mss as usize]).unwrap();
        settle(&mut a, &mut b, now);
        let have = b.rows[0].recv_buffer.len;
        b.rows[0].consume(have);
        now += 1;
    }
    settle(&mut a, &mut b, now);

    // Eighty segments of 100 octets go and are lost; the first is kept.
    let mut out = vec![0u8; 1600];
    let mut first: Option<Vec<u8>> = None;
    for _ in 0..80 {
        assert_eq!(crate::common::row_send(&mut a, 0, &[9; 100]).unwrap(), 100);
        let (n, net) =
            crate::common::pull(&mut a, &mut out, now).expect("a segment of 100 octets goes");
        assert_eq!(net, up);
        if first.is_none() {
            first = Some(out[..n].to_vec());
        }
    }
    let una = a.rows[0].incarnation.send.una;
    assert_eq!(a.rows[0].incarnation.send.max - una, 8000);

    // The first expiry: equation (4) halves the flight, and the timer's
    // retransmission (one full segment from SND.UNA) is lost.
    let rto_at = a.rows[0].incarnation.timers.retransmit;
    a.fire_timers(rto_at);
    let held = a.rows[0].incarnation.congestion.ssthresh;
    assert_eq!(held, 4000);
    let (n, _) = crate::common::pull(&mut a, &mut out, rto_at).expect("the timer's retransmission");
    let seq = u64::from(u32::from_be_bytes([out[4], out[5], out[6], out[7]]));
    assert_eq!(seq, una & 0xffff_ffff, "it goes again from SND.UNA");
    assert!(n - 20 > 100, "it is longer than the first segment");

    // The first original segment arrives late; its ACK moves SND.UNA to an
    // octet the timer's retransmission carried.
    let late = first.unwrap();
    let _ = b.take(&up, &late, Syns::Taken, rto_at);
    let mut acked = false;
    let mut ack = vec![0u8; 1600];
    for t in [rto_at, rto_at + 500] {
        b.fire_timers(t);
        while let Some((m, net)) = crate::common::pull(&mut b, &mut ack, t) {
            assert_eq!(net, down);
            let _ = a.take(&down, &ack[..m], Syns::Taken, t);
            acked = true;
        }
        if acked {
            break;
        }
    }
    assert!(acked);
    assert_eq!(a.rows[0].incarnation.send.una, una + 100);
    // Whatever a sends now is lost.
    while crate::common::pull(&mut a, &mut out, rto_at + 500).is_some() {}

    // The second expiry: the octet at SND.UNA went with the timer's
    // retransmission, so ssthresh is held.
    let rto_at = a.rows[0].incarnation.timers.retransmit;
    a.fire_timers(rto_at);
    assert_eq!(a.rows[0].incarnation.congestion.ssthresh, held);
}

/// RFC 9293 section 3.8.3 (SHLD-10): "The value of R1 SHOULD correspond to
/// at least 3 retransmissions, at the current RTO." With every segment
/// lost and the RTO at its first second, R1 (its report and negative
/// advice) comes at the third retransmission, not before.
#[test]
fn r1_comes_at_the_third_retransmission() {
    use fictionet_core::layer::{Pulled, Takes};
    use fictionet_interface_streams::Notice;
    use fictionet_interface_streams::tcp::TcpReport;
    let ends = Ends {
        network: Network::V4 {
            source: A,
            destination: B,
        },
        local_port: 11001,
        remote_port: 80,
    };
    let mut a = host(1, 11);
    let mut b = host(1, 21);
    b.listen(0, 80, fictionet_layer_tcp::Bound::Any).unwrap();
    a.connect(0, ends, 0).unwrap();
    assert_eq!(settle(&mut a, &mut b, 0), 3);
    a.rows[0].set_reports(true);
    a.rows[0].send_buffer.write(b"hello");
    row_send_written(&mut a, 0, 5).unwrap();
    let mut out = vec![0u8; 1600];
    assert!(
        crate::common::pull(&mut a, &mut out, 0).is_some(),
        "the first transmission"
    );
    let mut retransmissions = 0;
    let mut r1_at = None;
    let mut now = 0u64;
    while (now < 30_000) && r1_at.is_none() {
        now += 50;
        a.fire_timers(now);
        while crate::common::pull(&mut a, &mut out, now).is_some() {
            retransmissions += 1;
        }
        let advised = crate::common::take_advice(&mut a);
        while let Pulled::Up(Notice::Report(ev)) = Takes::pull(&mut a, now) {
            if matches!(ev.report, TcpReport::ExcessiveRetransmission) {
                r1_at.get_or_insert(retransmissions);
            }
        }
        if advised {
            r1_at.get_or_insert(retransmissions);
        }
    }
    assert_eq!(r1_at, Some(3), "R1 at the third retransmission");
}

/// Active and passive IPv4 & IPv6 opens use domain-separated SipHash-2-4 ISN
/// and timestamp offsets, and same-tuple reincarnation across TIME-WAIT
/// preserves the exact RFC 6191 timestamp offset for monotonic `TSval`.
#[test]
fn siphash_isn_ts_offset_v4_v6_and_time_wait_reincarnation() {
    use fictionet_layer_tcp::{Stamps, State, isn, ts_offset};

    let v4_ends = Ends {
        network: Network::V4 {
            source: A,
            destination: B,
        },
        local_port: 41001,
        remote_port: 80,
    };
    let v6_a: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0001;
    let v6_b: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0002;
    let v6_ends = Ends {
        network: Network::V6 {
            source: v6_a,
            destination: v6_b,
        },
        local_port: 41002,
        remote_port: 443,
    };

    let settle_any = |a: &mut Host, b: &mut Host, now: u64| -> usize {
        let mut out = vec![0u8; 1600];
        let mut count = 0;
        loop {
            let mut moved = false;
            while let Some((n, net)) = crate::common::pull(a, &mut out, now) {
                let _ = b.take(&net, &out[..n], Syns::Taken, now);
                moved = true;
                count += 1;
            }
            while let Some((n, net)) = crate::common::pull(b, &mut out, now) {
                let _ = a.take(&net, &out[..n], Syns::Taken, now);
                moved = true;
                count += 1;
            }
            if !moved {
                return count;
            }
        }
    };

    for (ends, listen_port, seed_a, seed_b) in [
        (v4_ends, 80u16, 401u32, 402u32),
        (v6_ends, 443u16, 403u32, 404u32),
    ] {
        let mut a = host(2, seed_a);
        let mut b = host(1, seed_b);
        let nb = b
            .listen(0, listen_port, fictionet_layer_tcp::Bound::Any)
            .unwrap();
        let na = a.connect(0, ends, 10).unwrap();
        for (h, name) in [(&mut a, na), (&mut b, nb)] {
            let _ = h.host_call(
                10,
                fictionet_interface_streams::tcp::TcpHostCall::Set {
                    name,
                    setting: fictionet_interface_streams::tcp::TcpSetting::Timestamps(true),
                },
            );
        }
        assert_eq!(settle_any(&mut a, &mut b, 10), 3);
        assert!(matches!(a.rows[0].incarnation.state, State::Established));
        assert!(matches!(b.rows[0].incarnation.state, State::Established));
        assert!(matches!(a.rows[0].incarnation.agreed.stamps, Stamps::On));
        assert!(matches!(b.rows[0].incarnation.agreed.stamps, Stamps::On));

        let key_a = key_of(seed_a);
        let key_b = key_of(seed_b);
        let peer_ends = Ends {
            network: match ends.network {
                Network::V4 {
                    source,
                    destination,
                } => Network::V4 {
                    source: destination,
                    destination: source,
                },
                Network::V6 {
                    source,
                    destination,
                } => Network::V6 {
                    source: destination,
                    destination: source,
                },
            },
            local_port: ends.remote_port,
            remote_port: ends.local_port,
        };
        let a_ts_off = a.rows[0].incarnation.send_cold.ts_offset;
        let b_ts_off = b.rows[0].incarnation.send_cold.ts_offset;
        assert_eq!(a_ts_off, ts_offset(&key_a, &ends));
        assert_eq!(b_ts_off, ts_offset(&key_b, &peer_ends));
        assert_eq!(
            (a.rows[0].incarnation.send.iss & 0xffff_ffff) as u32,
            isn(&key_a, &ends, 10_000)
        );
        assert_eq!(
            (b.rows[0].incarnation.send.iss & 0xffff_ffff) as u32,
            isn(&key_b, &peer_ends, 10_000)
        );
        // ISN offset (at t=0) and TS offset must be domain-separated.
        assert_ne!(isn(&key_a, &ends, 0), a_ts_off);
        assert_ne!(isn(&key_b, &peer_ends, 0), b_ts_off);

        // Graceful close: active end enters TIME-WAIT, passive end returns to CLOSED.
        a.rows[0].close().unwrap();
        settle_any(&mut a, &mut b, 20);
        b.rows[0].close().unwrap();
        settle_any(&mut a, &mut b, 25);
        assert!(matches!(a.rows[0].incarnation.state, State::TimeWait));
        assert!(matches!(b.rows[0].incarnation.state, State::Closed));
        let prev_ts_recent = a.rows[0].incarnation.ts_recent;
        a.listen(1, ends.local_port, fictionet_layer_tcp::Bound::Any)
            .unwrap();
        a.rows[1].set_timestamps(true);

        // RFC 6191 same-tuple reincarnation while `a` is in TIME-WAIT: `b` opens
        // actively to `a` on the same 4-tuple at a later time (`t = 50`).
        crate::common::drain_reports(&mut b);
        let nb = b.connect(0, peer_ends, 50).unwrap();
        let _ = b.host_call(
            50,
            fictionet_interface_streams::tcp::TcpHostCall::Set {
                name: nb,
                setting: fictionet_interface_streams::tcp::TcpSetting::Timestamps(true),
            },
        );
        assert_eq!(
            b.rows[0].incarnation.send_cold.ts_offset, b_ts_off,
            "same 4-tuple must keep identical timestamp offset across incarnations"
        );
        settle_any(&mut b, &mut a, 50);
        assert!(matches!(a.rows[0].incarnation.state, State::Closed));
        assert!(matches!(a.rows[1].incarnation.state, State::Established));
        assert!(matches!(b.rows[0].incarnation.state, State::Established));
        assert_eq!(
            a.rows[1].incarnation.send_cold.ts_offset, a_ts_off,
            "the listener the SYN is handed to keeps the timestamp offset"
        );
        assert_eq!(
            b.rows[0].incarnation.send_cold.ts_offset, b_ts_off,
            "reincarnation must preserve active timestamp offset"
        );
        // Timestamp advanced strictly from the prior incarnation (50 > 25).
        assert_eq!(
            a.rows[1].incarnation.ts_recent.wrapping_sub(prev_ts_recent),
            25
        );
    }
}

/// RFC 5681 section 3.1: "when a TCP sender detects segment loss using the
/// retransmission timer and the given segment has already been
/// retransmitted by way of the retransmission timer at least once, the
/// value of ssthresh is held constant". The peer's text arrives out of
/// order, so every data segment carries a SACK block and holds 12 octets
/// less than cwnd's one SMSS after an expiry. Two segments are lost; after
/// the expiry IP refuses the timer's first retransmission, and what cwnd
/// still allows goes after it. An ACK then moves SND.UNA to the end of the
/// refused range. At the next expiry ssthresh is held exactly when a timer
/// retransmission carried the octet at SND.UNA.
#[test]
fn ssthresh_after_a_refused_timer_resend_follows_what_went() {
    use fictionet_layer_tcp::Bound;
    use fictionet_proto_tcp::segment::{self, Outgoing, Summary};
    let ends = Ends {
        network: Network::V4 {
            source: A,
            destination: B,
        },
        local_port: 16102,
        remote_port: 80,
    };
    let down = Network::V4 {
        source: B,
        destination: A,
    };
    let mut a = made(1, 1 << 17, 1 << 17, 63);
    let mut b = made(1, 1 << 17, 1 << 17, 64);
    b.listen(0, 80, Bound::Any).unwrap();
    a.connect(0, ends, 0).unwrap();
    assert_eq!(settle(&mut a, &mut b, 0), 3);
    row_set(
        &mut a,
        0,
        fictionet_interface_streams::tcp::TcpSetting::Nagle(false),
    );
    let mss = a.rows[0].incarnation.congestion.mss;

    // Slow start until cwnd holds the flight below.
    let mut now = 1;
    while a.rows[0].incarnation.congestion.cwnd < 16 * mss {
        crate::common::row_send(&mut a, 0, &vec![7; 4 * mss as usize]).unwrap();
        settle(&mut a, &mut b, now);
        let have = b.rows[0].recv_buffer.len;
        b.rows[0].consume(have);
        now += 1;
    }
    settle(&mut a, &mut b, now);
    let mut out = vec![0u8; 1600];
    let recv_next = fictionet_layer_tcp::wire(a.rows[0].incarnation.recv.next);
    let ack_at = |ack: u32, seq: u32, text: &[u8], out: &mut [u8]| -> usize {
        let header = Outgoing {
            source_port: 80,
            destination_port: 16102,
            sequence: seq,
            acknowledgment: ack,
            flags: fictionet_layer_tcp::ACK,
            window: 0xffff,
            urgent: 0,
            options: Summary::absent(),
        };
        let len = 20 + text.len();
        out[20..len].copy_from_slice(text);
        assert!(segment::write(&down, &header, &[], 20, &mut out[..len]));
        len
    };
    let una = a.rows[0].incarnation.send.una;
    let mut packet = [0u8; 64];
    let len = ack_at(
        fictionet_layer_tcp::wire(una),
        recv_next + 100,
        &[9],
        &mut packet,
    );
    a.take(&down, &packet[..len], Syns::Taken, now);
    assert_eq!(a.rows[0].early.len, 1);
    while crate::common::pull(&mut a, &mut out, now).is_some() {}

    assert_eq!(
        crate::common::row_send(&mut a, 0, &[1; 10000]).unwrap(),
        10000
    );
    let mut first_text = 0;
    while let Some((m, _)) = crate::common::pull(&mut a, &mut out, now) {
        if first_text == 0 {
            first_text = (m - usize::from(out[12] >> 4) * 4) as u64;
        }
    }
    assert_eq!(a.rows[0].incarnation.send.max - una, 10000);
    assert!(first_text < mss, "a SACK block shortens each segment");

    let rto_at = a.rows[0].incarnation.timers.retransmit;
    a.fire_timers(rto_at);
    let held = a.rows[0].incarnation.congestion.ssthresh;
    assert_eq!(a.rows[0].incarnation.send.next, una);

    // IP refuses the timer's first retransmission, as long as the first
    // segment; whatever goes after it in the same recovery is lost, and its
    // sequence ranges are kept.
    assert!(crate::common::prepare(&mut a, rto_at).is_some());
    a.unsent_chosen(rto_at);
    let refused_end = una + first_text;
    let mut resent = Vec::new();
    while let Some((m, _)) = crate::common::pull(&mut a, &mut out, rto_at) {
        let seq = u64::from(u32::from_be_bytes([out[4], out[5], out[6], out[7]]));
        let offset = usize::from(out[12] >> 4) * 4;
        if m > offset {
            resent.push((seq, (m - offset) as u64));
        }
    }

    // An ACK moves SND.UNA to the end of the refused range.
    let len = ack_at(
        fictionet_layer_tcp::wire(refused_end),
        recv_next,
        &[],
        &mut packet,
    );
    a.take(&down, &packet[..len], Syns::Taken, rto_at + 1);
    assert_eq!(a.rows[0].incarnation.send.una, refused_end);
    while crate::common::pull(&mut a, &mut out, rto_at + 1).is_some() {}

    let wire_una = refused_end & 0xffff_ffff;
    let carried = resent
        .iter()
        .any(|&(seq, len)| seq <= wire_una && wire_una < seq + len);
    let rto_at = a.rows[0].incarnation.timers.retransmit;
    a.fire_timers(rto_at);
    assert_eq!(
        a.rows[0].incarnation.congestion.ssthresh == held,
        carried,
        "ssthresh is held exactly when a timer retransmission carried SND.UNA \
         (resent {resent:?}, SND.UNA {wire_una})"
    );
}
