//! SYNs outside the window in SYN-RECEIVED, SYN,ACKs among them, are answered
//! at most once in 500 ms, with text or without, like Linux `tcp_check_req`
//! through `tcp_oow_rate_limited`: "Data packets without SYNs are not likely
//! part of an ACK loop". Against gVisor, which sends its SYN again on every
//! such ACK, the two answered each other 33,000 times in a run.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::*;
use fictionet_layer_tcp::{Bound, Ecn, Ends, State, Syns};
use fictionet_proto_tcp::segment::{Network, Outgoing, Summary};

fn from(network: &Network, ports: (u16, u16), sequence: u32, flags: u8, text: &[u8]) -> Vec<u8> {
    let out = Outgoing {
        source_port: ports.0,
        destination_port: ports.1,
        sequence,
        acknowledgment: 0,
        flags,
        window: 65535,
        urgent: 0,
        options: Summary::absent(),
    };
    bytes_of(network, &out, text)
}

/// How many segments answer one with `flags` and `text` from below the
/// window at each of `times`, in SYN-RECEIVED after a SYN at 7000.
fn answers<const N: usize>(flags: u8, text: &[u8], times: [u64; N]) -> [usize; N] {
    let mut b = made(65536, 9);
    b.listen(0, 80, Bound::Any).unwrap();
    let syn = from(&A_TO_B, (10000, 80), 7000, F_SYN, &[]);
    let _ = b.take(&A_TO_B, &syn, Syns::Taken, 0, 0, 0);
    assert_eq!(drain(&mut b, 0).len(), 1, "the SYN,ACK");
    let old = from(&A_TO_B, (10000, 80), 6990, flags, text);
    times.map(|now| {
        let _ = b.take(&A_TO_B, &old, Syns::Taken, 0, now, 0);
        let out = drain(&mut b, now);
        assert!(
            out.iter()
                .all(|s| flags_of(s) == F_ACK && ack_of(s) == 7001)
        );
        out.len()
    })
}

#[test]
fn old_syns_in_syn_received_draw_one_ack_in_500_ms() {
    let times = [100, 101, 102, 599, 600, 601];
    for flags in [F_SYN, F_SYN | F_ACK] {
        for text in [&b""[..], b"text"] {
            assert_eq!(
                answers(flags, text, times),
                [1, 0, 0, 0, 1, 0],
                "{flags:#x} {text:?}"
            );
        }
    }
}

#[test]
fn old_text_is_answered_each_time() {
    assert_eq!(answers(F_ACK, b"text", [100, 101, 102]), [1, 1, 1]);
}

/// Two hosts connect to each other at 0, 20 ms apart, so that their SYNs
/// cross and then their SYN,ACKs. With `old_syns` each gets an old SYN at 30,
/// whose answer is lost: the crossing SYN,ACK at 40 finds the pace spent.
/// When both are open, and whether each has ECN.
fn crossed_open(ecn: bool, old_syns: bool) -> (u64, [bool; 2]) {
    let nets = [A_TO_B, B_TO_A];
    let ports = [(10000, 80), (80, 10000)];
    let mut hosts = [made(65536, 3), made(65536, 900_003)];
    for ((host, network), (local_port, remote_port)) in hosts.iter_mut().zip(nets).zip(ports) {
        let ends = Ends {
            network,
            local_port,
            remote_port,
        };
        host.connect(0, ends, 0).unwrap();
        host.rows[0].set_ecn(ecn);
    }
    let mut wire: Vec<(u64, usize, Vec<u8>)> = Vec::new();
    let mut isn = [0; 2];
    for now in 0..10_000 {
        for to in 0..2 {
            let from_peer = &nets[1 - to];
            if old_syns && now == 30 {
                assert_eq!(hosts[to].rows[0].incarnation.state, State::SynReceived);
                let sequence = isn[1 - to] - 10;
                let old = from(from_peer, ports[1 - to], sequence, F_SYN, &[]);
                let _ = hosts[to].take(from_peer, &old, Syns::Taken, 0, now, 0);
                assert_eq!(drain(&mut hosts[to], now).len(), 1);
            }
            for (_, _, segment) in wire.extract_if(.., |(at, h, _)| *at == now && *h == to) {
                let _ = hosts[to].take(from_peer, &segment, Syns::Taken, 0, now, 0);
            }
            for segment in drain(&mut hosts[to], now) {
                if now == 0 {
                    isn[to] = seq_of(&segment);
                }
                wire.push((now + 20, 1 - to, segment));
            }
        }
        let rows = [0, 1].map(|h| &hosts[h].rows[0].incarnation);
        if rows.iter().all(|row| row.state == State::Established) {
            return (now, rows.map(|row| row.agreed.ecn == Ecn::On));
        }
    }
    panic!("not open in 10 s");
}

#[test]
fn a_simultaneous_open_takes_one_and_a_half_round_trips() {
    assert_eq!(crossed_open(false, false), (60, [false; 2]));
    assert_eq!(crossed_open(true, false), (60, [true; 2]));
}

#[test]
fn a_crossing_syn_ack_held_by_the_pace_is_answered_when_it_comes_again() {
    assert_eq!(crossed_open(false, true), (1060, [false; 2]));
    assert_eq!(crossed_open(true, true), (1060, [true; 2]));
}
