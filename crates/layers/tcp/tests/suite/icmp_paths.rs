//! ICMP errors and path MTU as they act on a connection: which errors end
//! it, which are only reported, and how a smaller path changes what is
//! sent.
#![allow(
    missing_docs,
    clippy::pedantic,
    clippy::nursery,
    clippy::too_many_arguments
)]

use crate::common::FireTimers;
use crate::common::Opens;
use fictionet_core::layer::Layer;
use fictionet_interface_datagrams::IcmpMessage;
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall};
use fictionet_layer_tcp::{
    Arenas, Config, Conn, Effect, Ends, Memory, NO_RESET, Owed, RESETS, Run, State, Syns, Tcp,
    layout, runs_for,
};
use fictionet_proto_tcp::segment::Network;

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

fn made(bytes: usize, seed: u32) -> Host {
    made_with_flight(bytes, seed, fictionet_layer_tcp::flight_runs_for(bytes))
}

fn made_with_flight(bytes: usize, seed: u32, flight_runs: usize) -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs: runs_for(bytes),
        early_runs: runs_for(bytes),
        resets: RESETS,
    };
    let need = layout(&config);
    let rows = (0..need.rows)
        .map(|_| {
            Conn::closed_with_flight(
                vec![0; need.receive_bytes],
                vec![0; need.send_bytes],
                vec![Run::EMPTY; need.early],
                vec![Run::EMPTY; need.runs],
                vec![Run::EMPTY; flight_runs],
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

const A4: u32 = 0x0a00_0001;
const B4: u32 = 0x0a00_0002;
const A6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0001;
const B6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0002;

fn net(v6: bool, from_a: bool) -> Network {
    match (v6, from_a) {
        (false, true) => Network::V4 {
            source: A4,
            destination: B4,
        },
        (false, false) => Network::V4 {
            source: B4,
            destination: A4,
        },
        (true, true) => Network::V6 {
            source: A6,
            destination: B6,
        },
        (true, false) => Network::V6 {
            source: B6,
            destination: A6,
        },
    }
}

fn seq_of(out: &[u8]) -> u32 {
    u32::from_be_bytes([out[4], out[5], out[6], out[7]])
}

/// Moves segments both ways until both hosts are quiet; answers the
/// lengths of the segments `a` sent.
fn settle(a: &mut Host, b: &mut Host, v6: bool, now: u64) -> Vec<usize> {
    let mut out = vec![0u8; 70_000];
    let mut sent = Vec::new();
    loop {
        let mut moved = false;
        while let Some((n, _)) = crate::common::pull(a, &mut out, now) {
            sent.push(n);
            let _ = b.take(&net(v6, true), &out[..n], Syns::Taken, now);
            moved = true;
        }
        while let Some((n, _)) = crate::common::pull(b, &mut out, now) {
            let _ = a.take(&net(v6, false), &out[..n], Syns::Taken, now);
            moved = true;
        }
        if !moved {
            return sent;
        }
    }
}

fn ends(v6: bool) -> Ends {
    Ends {
        network: net(v6, true),
        local_port: 10000,
        remote_port: 80,
    }
}

fn pair(v6: bool, bytes: usize) -> (Host, Host) {
    pair_with_timestamps(v6, bytes, false)
}

fn pair_with_timestamps(v6: bool, bytes: usize, timestamps: bool) -> (Host, Host) {
    open_pair(v6, made(bytes, 1000), made(bytes, 900_000), timestamps)
}

fn open_pair(v6: bool, mut a: Host, mut b: Host, timestamps: bool) -> (Host, Host) {
    b.rows[0]
        .open_passive(80, fictionet_layer_tcp::Bound::Any, 1)
        .unwrap();
    a.connect(0, ends(v6), 1).unwrap();
    if timestamps {
        a.rows[0].set_timestamps(true);
        b.rows[0].set_timestamps(true);
    }
    settle(&mut a, &mut b, v6, 1);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    (a, b)
}

#[test]
fn late_ipv6_resolution_failure_does_not_report_on_a_reopened_row() {
    const OLD_WAIT: u128 = 7;
    for passive in [false, true] {
        let mut tcp = made(4096, 1000);
        let old = tcp
            .connect(0, ends(true), 1)
            .expect("open first connection");
        assert!(tcp.prepare(1).is_some(), "prepare the first SYN");
        tcp.waiting_for_v6(OLD_WAIT);
        tcp.deferred(1);
        assert_eq!(tcp.rows[0].incarnation.wait_v6, OLD_WAIT);
        assert_eq!(
            tcp.host_call(1, TcpHostCall::Abort { name: old }),
            TcpHostAnswer::Taken
        );
        assert_eq!(tcp.rows[0].incarnation.state, State::Closed);

        let new = if passive {
            tcp.listen(0, 80, fictionet_layer_tcp::Bound::Any)
        } else {
            tcp.connect(0, ends(true), 2)
        }
        .expect("open the same row again");
        assert_ne!(old.generation, new.generation);
        let state = if passive {
            State::Listen
        } else {
            State::SynSent
        };
        assert_eq!(tcp.rows[0].incarnation.state, state);

        tcp.failed_v6(2, OLD_WAIT);
        let row = &tcp.rows[0];
        assert_eq!(row.incarnation.state, state);
        assert_eq!(row.incarnation.soft_error, None);
        assert!(!row.reports.icmp.active);
        assert!(!row.reports.pending);
    }
}

const PORT_UNREACHABLE_V4: IcmpMessage = IcmpMessage {
    kind: 3,
    code: 3,
    rest: [0; 4],
};

fn too_big_v4(mtu: u16) -> IcmpMessage {
    let m = mtu.to_be_bytes();
    IcmpMessage {
        kind: 3,
        code: 4,
        rest: [0, 0, m[0], m[1]],
    }
}

/// Builds a synthetic IPv4 ICMP payload (8-byte ICMP header + 20-byte quoted
/// IPv4 header with `quoted_total_len` + 8-byte quoted TCP header).
fn make_v4_icmp_bytes(
    kind: u8,
    code: u8,
    rest: [u8; 4],
    src_ip: u32,
    dst_ip: u32,
    quoted_total_len: u16,
    src_port: u16,
    dst_port: u16,
    seq: u32,
) -> Vec<u8> {
    let mut buf = vec![0u8; 8 + 20 + 8];
    buf[0] = kind;
    buf[1] = code;
    buf[4..8].copy_from_slice(&rest);
    // Quoted IPv4 header at offset 8..28
    buf[8] = 0x45; // version 4, IHL 5 (20 bytes)
    buf[10..12].copy_from_slice(&quoted_total_len.to_be_bytes());
    buf[17] = 6; // TCP
    buf[20..24].copy_from_slice(&src_ip.to_be_bytes());
    buf[24..28].copy_from_slice(&dst_ip.to_be_bytes());
    // Quoted TCP first 8 bytes at offset 28..36
    buf[28..30].copy_from_slice(&src_port.to_be_bytes());
    buf[30..32].copy_from_slice(&dst_port.to_be_bytes());
    buf[32..36].copy_from_slice(&seq.to_be_bytes());
    buf
}

#[test]
fn hard_error_in_passive_syn_received_returns_to_listen() {
    let mut a = made(4096, 1000);
    let mut b = made(4096, 900_000);
    b.rows[0]
        .open_passive(80, fictionet_layer_tcp::Bound::Any, 1)
        .unwrap();
    a.connect(0, ends(false), 1).unwrap();
    let mut out = [0; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 1).expect("send SYN");
    let _ = b.take(&net(false, true), &out[..n], Syns::Taken, 1);
    let (n, _) = crate::common::pull(&mut b, &mut out, 1).expect("send SYN and ACK");
    let syn_ack_seq = seq_of(&out[..n]);
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);

    for seq in [syn_ack_seq.wrapping_add(1), syn_ack_seq] {
        let icmp_bytes = make_v4_icmp_bytes(3, 3, [0; 4], B4, A4, 44, 80, 10000, seq);
        b.report(crate::common::quoted_error(&icmp_bytes, 0, 28, 36, 6));
        if seq != syn_ack_seq {
            assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
            assert!(!b.rows[0].reports.icmp.active);
        }
    }
    assert_eq!(b.rows[0].incarnation.state, State::Listen);
    assert_eq!(b.rows[0].incarnation.ends.local_port, 80);
}

/// RFC 1122 section 4.2.3.9 hard error in SYN-RECEIVED from a passive OPEN:
/// the row goes back to LISTEN (RFC 9293 section 3.10.7.4). The octets
/// SEND queued for the connection (section 3.10.2) go with it, and the user
/// is told (`Report::Abandoned`), as on a reset. DST seed 168384: a port
/// unreachable sent the row back to LISTEN, the queued octets were dropped
/// with no report, and the next connection sent the later octets first.
#[test]
fn hard_error_in_passive_syn_received_reports_queued_send() {
    let mut a = made(4096, 1000);
    let mut b = made(4096, 900_000);
    b.rows[0]
        .open_passive(80, fictionet_layer_tcp::Bound::Any, 1)
        .unwrap();
    a.connect(0, ends(false), 1).unwrap();
    let mut out = [0; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 1).expect("send SYN");
    let _ = b.take(&net(false, true), &out[..n], Syns::Taken, 1);
    let (n, _) = crate::common::pull(&mut b, &mut out, 1).expect("send SYN and ACK");
    let syn_ack_seq = seq_of(&out[..n]);
    assert_eq!(crate::common::row_send(&mut b, 0, &[7u8; 300]), Ok(300));
    let icmp_bytes = make_v4_icmp_bytes(3, 3, [0; 4], B4, A4, 44, 80, 10000, syn_ack_seq);
    b.report(crate::common::quoted_error(&icmp_bytes, 0, 28, 36, 6));
    assert_eq!(b.rows[0].incarnation.state, State::Listen);
    assert_eq!(b.rows[0].send_buffer.len, 0);
    let mut abandoned = None;
    while let Some(r) = b.rows[0].take_report() {
        if let fictionet_layer_tcp::Report::Abandoned { octets } = r {
            abandoned = Some(octets);
        }
    }
    assert_eq!(abandoned, Some(300));
}

/// After the user's CLOSE in passive SYN-RECEIVED (RFC 9293 section
/// 3.10.4) the user has let the socket go: a hard ICMP error that ends the
/// opening connection (RFC 1122 section 4.2.3.9) does not return it to
/// LISTEN (RFC 9293 section 3.10.7.4); it is CLOSED as an actively opened
/// one, and the ICMP report is the user's notice.
#[test]
fn hard_error_after_close_in_passive_syn_received_closes() {
    let mut a = made(4096, 1000);
    let mut b = made(4096, 900_000);
    b.rows[0]
        .open_passive(80, fictionet_layer_tcp::Bound::Any, 1)
        .unwrap();
    a.connect(0, ends(false), 1).unwrap();
    let mut out = [0; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 1).expect("send SYN");
    let _ = b.take(&net(false, true), &out[..n], Syns::Taken, 1);
    let (n, _) = crate::common::pull(&mut b, &mut out, 1).expect("send SYN and ACK");
    let syn_ack_seq = seq_of(&out[..n]);
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(crate::common::row_send(&mut b, 0, &[5u8; 100]), Ok(100));
    assert_eq!(b.rows[0].close(), Ok(()));
    let icmp_bytes = make_v4_icmp_bytes(3, 3, [0; 4], B4, A4, 44, 80, 10000, syn_ack_seq);
    b.report(crate::common::quoted_error(&icmp_bytes, 0, 28, 36, 6));
    assert_eq!(b.rows[0].incarnation.state, State::Closed);
    assert_eq!(b.rows[0].send_buffer.len, 0);
    assert!(b.rows[0].reports.icmp.active);
}

#[test]
fn hard_error_in_active_syn_received_closes_and_reports() {
    let mut a = made(4096, 1000);
    let mut b = made(4096, 900_000);
    a.connect(0, ends(false), 1).unwrap();
    b.connect(
        0,
        Ends {
            network: net(false, false),
            local_port: 80,
            remote_port: 10000,
        },
        1,
    )
    .unwrap();
    let mut out = [0; 1600];
    crate::common::pull(&mut a, &mut out, 1).expect("send initial SYN");
    let (n, _) = crate::common::pull(&mut b, &mut out, 1).expect("send crossing SYN");
    let _ = a.take(&net(false, false), &out[..n], Syns::Taken, 2);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    let (n, _) = crate::common::pull(&mut a, &mut out, 2).expect("send SYN and ACK");
    let syn_ack_seq = seq_of(&out[..n]);
    let icmp_bytes = make_v4_icmp_bytes(3, 3, [0; 4], A4, B4, 44, 10000, 80, syn_ack_seq);
    a.report(crate::common::quoted_error(&icmp_bytes, 0, 28, 36, 6));
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
    assert!(a.reports_owed);
    assert!(a.rows[0].reports.icmp.active);
    assert_eq!(a.rows[0].reports.icmp.kind, 3);
    assert_eq!(a.rows[0].reports.icmp.code, 3);
}

/// RFC 5927 section 5.1, as rfc/tcp `IcmpError.hard` reads it: `ICMPv6`
/// Destination Unreachable codes 1 and 4 are hard errors, and a hard error
/// SHOULD abort an opening connection (RFC 9293 SHLD-26).
#[test]
fn icmpv6_port_unreachable_aborts_syn_sent() {
    for code in [1u8, 4] {
        let mut a = made(4096, 1000);
        a.connect(0, ends(true), 1).unwrap();
        let mut out = vec![0u8; 1600];
        let (n, _) = crate::common::pull(&mut a, &mut out, 1).unwrap();
        let seq = seq_of(&out[..n]);
        let message = IcmpMessage {
            kind: 1,
            code,
            rest: [0; 4],
        };
        assert_eq!(
            crate::common::icmp_error(&mut a, 0, message, seq),
            Effect::Abort,
            "ICMPv6 Destination Unreachable code {code} keeps SYN-SENT open"
        );
    }
}

/// RFC 5927 section 5.2 and RFC 9293 section 3.9.2.2: once synchronized
/// (ESTABLISHED through TIME-WAIT), hard errors are treated as soft errors
/// (reported, never aborting) to prevent blind-reset attacks.
#[test]
fn hard_error_in_established_kept_as_soft() {
    let (mut a, _b) = pair(false, 4096);
    crate::common::row_send(&mut a, 0, &[1; 100]).unwrap();
    let mut out = vec![0u8; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
    let seq = seq_of(&out[..n]);
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, PORT_UNREACHABLE_V4, seq),
        Effect::Kept
    );
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(a.rows[0].incarnation.soft_error, Some(PORT_UNREACHABLE_V4));
}

/// RFC 1191 sections 5 and 6.4: a burst of segments that all hit one old
/// router (Next-Hop MTU zero) gives one Datagram Too Big per segment, each
/// quoting a datagram of the same size. The next estimate is the plateau
/// below that size (corrected by `4 * IHL` when not below the current PMTU);
/// repeated notices for datagrams of that size must not walk the estimate
/// down a plateau each.
#[test]
fn old_router_burst_steps_down_one_plateau() {
    // 4.2BSD old router quotes Total Length = 1500 + 20 = 1520 (IHL = 20):
    // corrected = 1520 - 20 = 1500 -> plateau 1492 -> send_mss = 1452,
    // unchanged across all 3 notices of the burst.
    {
        let (mut a, _b) = pair(false, 65536);
        assert_eq!(a.rows[0].incarnation.agreed.send_mss, 1460);
        crate::common::row_send(&mut a, 0, &[9; 3 * 1460]).unwrap();
        let mut out = vec![0u8; 1600];
        let mut seqs = Vec::new();
        while let Some((n, _)) = crate::common::pull(&mut a, &mut out, 2) {
            if n == 20 + 1460 {
                seqs.push(seq_of(&out[..n]));
            }
        }
        assert!(seqs.len() >= 3, "three full segments in flight: {seqs:?}");
        for seq in &seqs {
            let icmp_bytes = make_v4_icmp_bytes(3, 4, [0; 4], A4, B4, 1520, 10000, 80, *seq);
            let errored = crate::common::quoted_error(&icmp_bytes[..], 0, 28, 36, 6);
            a.report(errored);
        }
        assert_eq!(
            a.rows[0].incarnation.agreed.send_mss,
            1492 - 40,
            "three 4.2BSD old-router notices must stop at plateau 1492 (send_mss 1452)"
        );
    }

    // Standard old router quotes Total Length = 1500 (IHL = 20):
    // RFC 1191 §5 conservatively reduces 1500 >= 1500 by 20 -> 1480 ->
    // plateau 1006 -> send_mss = 966, and repeated notices in the burst
    // MUST NOT step down further (never 508/468).
    {
        let (mut a, _b) = pair(false, 65536);
        assert_eq!(a.rows[0].incarnation.agreed.send_mss, 1460);
        crate::common::row_send(&mut a, 0, &[9; 3 * 1460]).unwrap();
        let mut out = vec![0u8; 1600];
        let mut seqs = Vec::new();
        while let Some((n, _)) = crate::common::pull(&mut a, &mut out, 2) {
            if n == 20 + 1460 {
                seqs.push(seq_of(&out[..n]));
            }
        }
        assert!(seqs.len() >= 3, "three full segments in flight: {seqs:?}");
        for seq in &seqs {
            let icmp_bytes = make_v4_icmp_bytes(3, 4, [0; 4], A4, B4, 1500, 10000, 80, *seq);
            let errored = crate::common::quoted_error(&icmp_bytes[..], 0, 28, 36, 6);
            a.report(errored);
        }
        assert_eq!(
            a.rows[0].incarnation.agreed.send_mss,
            1006 - 40,
            "three standard old-router notices must stop at one plateau (1006 -> send_mss 966), not walk to 468"
        );
    }
}

/// RFC 8201 section 4: an `ICMPv6` Packet Too Big reporting an MTU below
/// 1280 must be discarded (neither lowering nor clamping `path_mss`/`send_mss`).
#[test]
fn ipv6_ptb_below_1280_discarded() {
    let (mut a, _b) = pair(true, 4096);
    let before_send = a.rows[0].incarnation.agreed.send_mss;
    let before_path = a.rows[0].incarnation.send_cold.path_mss;
    crate::common::row_send(&mut a, 0, &[5; 200]).unwrap();
    let mut out = vec![0u8; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
    let seq = seq_of(&out[..n]);
    let ptb_1000 = IcmpMessage {
        kind: 2,
        code: 0,
        rest: 1000u32.to_be_bytes(),
    };
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, ptb_1000, seq),
        Effect::Kept
    );
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, before_send);
    assert_eq!(a.rows[0].incarnation.send_cold.path_mss, before_path);
}

/// IPv6 keeps no floor of IPv4's 552: a Packet Too Big at its minimum
/// link MTU, 1280 (RFC 8200 section 5), sets a path MSS of 1220, the
/// reported path less the IPv6 and TCP headers, and the send MSS stays
/// at 1220.
#[test]
fn ipv6_ptb_at_1280_leaves_a_send_mss_of_1220() {
    let (mut a, _b) = pair(true, 4096);
    assert_eq!(a.rows[0].incarnation.send_cold.path_mss, u64::MAX);
    crate::common::row_send(&mut a, 0, &[5; 200]).unwrap();
    let mut out = vec![0u8; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
    let seq = seq_of(&out[..n]);
    let ptb_1280 = IcmpMessage {
        kind: 2,
        code: 0,
        rest: 1280u32.to_be_bytes(),
    };
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, ptb_1280, seq),
        Effect::Kept
    );
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 1220);
    assert_eq!(a.rows[0].incarnation.send_cold.path_mss, 1220);
}

#[test]
fn packet_too_big_scales_the_initial_congestion_window() {
    let (mut a, _b) = pair(false, 16384);
    let old = a.rows[0].incarnation.congestion;
    assert!(old.cwnd > old.mss);
    assert_eq!(
        a.rows[0].incarnation.send.una,
        a.rows[0].incarnation.send.iss + 1
    );
    crate::common::row_send(&mut a, 0, &[5; 1460]).expect("queue initial data");
    let mut out = [0; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 2).expect("send initial data");
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, too_big_v4(576), seq_of(&out[..n])),
        Effect::Kept
    );
    assert_eq!(a.rows[0].incarnation.congestion.mss, 536);
    assert_eq!(
        a.rows[0].incarnation.congestion.cwnd,
        old.cwnd * 536 / old.mss
    );
}

#[test]
fn packet_too_big_after_a_data_ack_preserves_the_congestion_window() {
    let (mut a, mut b) = pair(false, 16384);
    crate::common::row_send(&mut a, 0, &[5; 1460]).expect("queue initial data");
    settle(&mut a, &mut b, false, 2);
    settle(&mut a, &mut b, false, 250);
    assert!(a.rows[0].incarnation.send.una > a.rows[0].incarnation.send.iss + 1);
    let old = a.rows[0].incarnation.congestion;
    crate::common::row_send(&mut a, 0, &[6; 1460]).expect("queue more data");
    let mut out = [0; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 251).expect("send another segment");
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, too_big_v4(576), seq_of(&out[..n])),
        Effect::Kept
    );
    assert_eq!(a.rows[0].incarnation.congestion.mss, 536);
    assert_eq!(a.rows[0].incarnation.congestion.cwnd, old.cwnd);
}

/// RFC 1191 section 6.4: after a Datagram Too Big the segment is sent
/// again no larger than the new PMTU (here at the retransmission timeout).
#[test]
fn too_big_segment_goes_again_at_the_new_size() {
    let (mut a, _b) = pair(false, 16384);
    crate::common::row_send(&mut a, 0, &[5; 1460]).unwrap();
    let mut out = vec![0u8; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
    assert_eq!(n, 20 + 1460);
    let seq = seq_of(&out[..n]);
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, too_big_v4(576), seq),
        Effect::Kept
    );
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 536);
    let mut longest = 0;
    for t in (3..5000).step_by(50) {
        a.fire_timers(t);
        while let Some((n, _)) = crate::common::pull(&mut a, &mut out, t) {
            longest = longest.max(n);
        }
    }
    assert!(longest > 0, "nothing was sent again");
    assert!(
        longest <= 576 - 20,
        "a segment of {longest} octets on a 576 path"
    );
}

/// After a Packet Too Big that lowers the SMSS below a segment in flight,
/// that segment is sent again at once at the new size (the immediate form
/// RFC 1191 section 6.4 offers).
#[test]
fn too_big_segment_goes_again_at_once() {
    let (mut a, _b) = pair(false, 16384);
    crate::common::row_send(&mut a, 0, &[5; 1460]).unwrap();
    let mut out = vec![0u8; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
    assert_eq!(n, 20 + 1460);
    let seq = seq_of(&out[..n]);
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, too_big_v4(576), seq),
        Effect::Kept
    );
    let mut sent = Vec::new();
    while let Some((n, _)) = crate::common::pull(&mut a, &mut out, 3) {
        sent.push((seq_of(&out[..n]), n));
    }
    assert!(
        sent.first()
            .is_some_and(|&(s, n)| s == seq && n <= 576 - 20),
        "segments sent 1 ms after the Packet Too Big (seq, octets): {sent:?}"
    );
}

/// RFC 1191 section 6.4, RFC 8201 section 5.4: IP refuses a segment
/// larger than the path it holds for the destination, which no Packet Too
/// Big told this connection about. The segment is cut to the path and
/// chosen again; the refused one was never sent, so SND.NXT does not move
/// past what leaves (RFC 9293 section 3.3.1).
#[test]
fn segment_refused_as_too_large_goes_at_the_path_size() {
    let (mut a, mut b) = pair(false, 16384);
    crate::common::row_send(&mut a, 0, &[5; 1460]).unwrap();
    let max = a.rows[0].incarnation.send.max;
    let (len, _) = crate::common::prepare(&mut a, 2).unwrap();
    assert_eq!(len, 20 + 1460);
    a.too_large_chosen(2, crate::icmp::Limit::PathMtu(576));
    assert_eq!(a.rows[0].incarnation.send.max, max);
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 536);
    let sent = settle(&mut a, &mut b, false, 2);
    assert!(
        sent.iter().all(|&n| n <= 576 - 20),
        "segments of {sent:?} octets on a 576 path"
    );
    assert_eq!(a.rows[0].incarnation.send.max, max + 1460);
    assert_eq!(a.rows[0].incarnation.send.una, max + 1460);
}

/// A Fragmentation Needed reporting an MTU below 552 takes the SMSS down
/// to the reported path (RFC 1191 section 6.1, RFC 9293 section 3.7.1),
/// but not below what 552 leaves: the IPv4 minimum of 68 (RFC 791 section
/// 3.2) leaves 512, as IP keeps the path at 552 (Linux
/// `net.ipv4.route.min_pmtu`).
#[test]
fn fragmentation_needed_below_552_takes_the_smss_down_to_the_floor() {
    let (mut a, _b) = pair(false, 16384);
    crate::common::row_send(&mut a, 0, &[5; 1460]).unwrap();
    let mut out = vec![0u8; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
    assert_eq!(n, 20 + 1460);
    let seq = seq_of(&out[..n]);
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, too_big_v4(68), seq),
        Effect::Kept
    );
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 512);
    let mut longest = 0;
    for t in (3..5000).step_by(50) {
        a.fire_timers(t);
        while let Some((n, _)) = crate::common::pull(&mut a, &mut out, t) {
            longest = longest.max(n);
        }
    }
    assert_eq!(
        longest,
        512 + 20,
        "the longest segment sent again on a 68 path, at the floor"
    );
}

/// RFC 8200 section 8.1: the IPv6 pseudo-header is the source and
/// destination addresses, the 32-bit upper-layer length and the next
/// header, three zero octets before it. A segment the stack sends over
/// IPv6 checks under that sum computed here independently.
#[test]
fn ipv6_segments_carry_the_rfc_8200_pseudo_header_checksum() {
    let (mut a, mut b) = pair(true, 4096);
    crate::common::row_send(&mut a, 0, &[0xab; 333]).unwrap();
    let mut out = vec![0u8; 1600];
    let (n, network) = crate::common::pull(&mut a, &mut out, 2).unwrap();
    assert_eq!(network, net(true, true));
    let mut words: u64 = 0;
    let mut add = |bytes: &[u8]| {
        let mut i = 0;
        while i < bytes.len() {
            let hi = u64::from(bytes[i]) << 8;
            let lo = if i + 1 < bytes.len() {
                u64::from(bytes[i + 1])
            } else {
                0
            };
            words += hi | lo;
            i += 2;
        }
    };
    add(&A6.to_be_bytes());
    add(&B6.to_be_bytes());
    add(&(n as u32).to_be_bytes());
    add(&[0, 0, 0, 6]);
    add(&out[..n]);
    while words > 0xffff {
        words = (words & 0xffff) + (words >> 16);
    }
    assert_eq!(words, 0xffff, "IPv6 pseudo-header checksum does not verify");
    // And the receiver takes it.
    let _ = b.take(&net(true, true), &out[..n], Syns::Taken, 2);
    let (x, y) = b.rows[0].readable();
    assert_eq!(x.len() + y.len(), 333);
    // A one-octet change to the pseudo-header (another source) is refused.
    let wrong = Network::V6 {
        source: A6 ^ 1,
        destination: B6,
    };
    let (mut c, mut d) = pair(true, 4096);
    crate::common::row_send(&mut c, 0, &[0xab; 10]).unwrap();
    let (n, _) = crate::common::pull(&mut c, &mut out, 2).unwrap();
    let _ = d.take(&wrong, &out[..n], Syns::Taken, 2);
    let (x, y) = d.rows[0].readable();
    assert_eq!(x.len() + y.len(), 0);
}

/// Fast retransmission of the oldest unacknowledged segment starts a new
/// retransmission interval.
#[test]
fn a_fast_retransmission_of_the_first_segment_rearms_the_retransmission_timer() {
    let (mut a, mut b) = pair(false, 65536);
    crate::common::row_send(&mut a, 0, &[5; 12 * 1460]).unwrap();
    let mut out = vec![0u8; 70_000];
    let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
    let first = seq_of(&out[..n]);
    let mut resent_at = None;
    let mut queue: Vec<Vec<u8>> = Vec::new();
    while let Some((n, _)) = crate::common::pull(&mut a, &mut out, 2) {
        queue.push(out[..n].to_vec());
    }
    let mut now = 2;
    for _ in 0..200 {
        now += 1;
        let mut acks = Vec::new();
        for s in queue.drain(..) {
            let _ = b.take(&net(false, true), &s, Syns::Taken, now);
            while let Some((n, _)) = crate::common::pull(&mut b, &mut out, now) {
                acks.push(out[..n].to_vec());
            }
        }
        now += 1;
        for k in acks {
            let _ = a.take(&net(false, false), &k, Syns::Taken, now);
            while let Some((n, _)) = crate::common::pull(&mut a, &mut out, now) {
                if seq_of(&out[..n]) == first && resent_at.is_none() {
                    resent_at = Some(now);
                } else {
                    queue.push(out[..n].to_vec());
                }
            }
        }
        if resent_at.is_some() || queue.is_empty() {
            break;
        }
    }
    let t = resent_at.expect("the first segment is resent on duplicate ACKs");
    let rto = a.rows[0].rto_ms();
    assert!(
        a.rows[0].incarnation.timers.retransmit >= t + rto,
        "retransmission timer at {} after the resend at {t} (RTO {rto})",
        a.rows[0].incarnation.timers.retransmit
    );
}

#[test]
fn report_sets_too_big_only_for_in_window_fragmentation_needed() {
    let (mut a, _b) = pair(false, 4096);
    crate::common::row_send(&mut a, 0, &[9; 1000]).unwrap();
    let mut out = vec![0u8; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 2).expect("segment in flight");
    let seq = seq_of(&out[..n]);
    assert!(a.rows[0].sent_unacknowledged(seq));
    assert!(!a.rows[0].sent_unacknowledged(seq.wrapping_add(1 << 30)));

    let rest = 1000u32.to_be_bytes();
    let forged = make_v4_icmp_bytes(
        3,
        4,
        rest,
        A4,
        B4,
        1040,
        10000,
        80,
        seq.wrapping_add(1 << 30),
    );
    a.report(crate::common::quoted_error(&forged, 0, 28, 36, 6));
    assert!(a.too_big.is_none());

    let valid = make_v4_icmp_bytes(3, 4, rest, A4, B4, 1040, 10000, 80, seq);
    a.report(crate::common::quoted_error(&valid, 0, 28, 36, 6));
    let taken = a
        .too_big
        .expect("in-window Fragmentation Needed sets too_big");
    assert_eq!(taken.destination, fictionet_core::Address::v4(B4));
    assert_eq!(taken.mtu, 1000);
    assert_eq!(taken.quoted, (1040, 20));

    let other = make_v4_icmp_bytes(3, 3, [0; 4], A4, B4, 1040, 10000, 80, seq);
    a.report(crate::common::quoted_error(&other, 0, 28, 36, 6));
    assert!(a.too_big.is_none());
}

/// A Packet Too Big that lowers the SMSS sends again only segments that
/// no longer fit; a smaller segment in flight waits for its timer or ACK.
#[test]
fn too_big_does_not_resend_a_segment_that_fits_the_new_size() {
    let (mut a, _b) = pair(false, 16384);
    crate::common::row_send(&mut a, 0, &[5; 123]).unwrap();
    let mut out = vec![0u8; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
    assert_eq!(n, 20 + 123);
    let seq = seq_of(&out[..n]);
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, too_big_v4(576), seq),
        Effect::Kept
    );
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 536);
    let mut sent = Vec::new();
    while let Some((n, _)) = crate::common::pull(&mut a, &mut out, 3) {
        sent.push((seq_of(&out[..n]), n));
    }
    assert!(
        sent.is_empty(),
        "segments sent 1 ms after the Packet Too Big (seq, octets): {sent:?}"
    );
}

#[test]
fn too_big_resends_oversized_segments_separated_by_fitting_segments() {
    let (mut a, mut b) = pair(false, 16384);
    crate::common::row_send(&mut a, 0, &[0; 1460]).unwrap();
    settle(&mut a, &mut b, false, 2);
    settle(&mut a, &mut b, false, 250);
    assert_eq!(
        a.rows[0].incarnation.send.una,
        a.rows[0].incarnation.send.max
    );
    a.rows[0].set_nagle(false);
    let mut out = [0; 1600];
    let mut flight = Vec::new();
    for len in [123, 1200, 181, 900] {
        crate::common::row_send(&mut a, 0, &[5; 1200][..len]).unwrap();
        let (n, _) = crate::common::pull(&mut a, &mut out, 251).unwrap();
        assert_eq!(n, 20 + len);
        flight.push((seq_of(&out[..n]), len));
    }

    assert_eq!(
        crate::common::icmp_error(&mut a, 0, too_big_v4(576), flight[1].0),
        Effect::Kept
    );
    let mut resent = Vec::new();
    while let Some((n, _)) = crate::common::pull(&mut a, &mut out, 252) {
        assert!(n <= 576 - 20);
        let seq = seq_of(&out[..n]);
        resent.extend((0..n - 20).map(|offset| seq.wrapping_add(offset as u32)));
    }
    let expected: Vec<_> = [flight[1], flight[3]]
        .into_iter()
        .flat_map(|(seq, len)| (0..len).map(move |offset| seq.wrapping_add(offset as u32)))
        .collect();
    assert_eq!(resent.len(), expected.len(), "the number of octets resent");
    assert!(
        resent == expected,
        "only the oversized segments are resent in sequence order"
    );
}

#[test]
fn path_retry_leaves_a_separate_fin_that_fits() {
    let (mut a, _b) = pair(false, 16384);
    let mut out = [0; 1600];
    crate::common::row_send(&mut a, 0, &[5; 1460]).unwrap();
    let (len, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
    let seq = seq_of(&out[..len]);
    assert_eq!((len, out[13]), (1480, 0x18));

    a.rows[0].close().unwrap();
    let (len, _) = crate::common::pull(&mut a, &mut out, 3).unwrap();
    assert_eq!(
        (seq_of(&out[..len]), len, out[13]),
        (seq.wrapping_add(1460), 20, 0x11)
    );

    assert_eq!(
        crate::common::icmp_error(&mut a, 0, too_big_v4(1000), seq),
        Effect::Kept
    );
    let mut repairs = Vec::new();
    while let Some((len, _)) = crate::common::pull(&mut a, &mut out, 4) {
        repairs.push((seq_of(&out[..len]), len, out[13]));
    }
    assert_eq!(
        repairs,
        [(seq, 980, 0x10), (seq.wrapping_add(960), 520, 0x18)]
    );
}

/// A CLOSE made while a path repair is armed: every queued octet has been
/// sent and the FIN is queued, yet the next segment is the repair of the
/// oversized packet at its old sequence number, not the FIN at SND.NXT.
#[test]
fn close_during_a_path_retry_sends_the_repair_before_the_fin() {
    let (mut a, _b) = pair(false, 16384);
    let mut out = [0; 1600];
    crate::common::row_send(&mut a, 0, &[5; 1460]).unwrap();
    let (len, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
    let seq = seq_of(&out[..len]);
    assert_eq!((len, out[13]), (1480, 0x18));
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, too_big_v4(1000), seq),
        Effect::Kept
    );

    a.rows[0].close().unwrap();
    let row = &a.rows[0];
    let send = &row.incarnation.send;
    assert_eq!(row.incarnation.state, State::FinWait1);
    assert!(matches!(send.fin, fictionet_layer_tcp::Fin::Queued));
    assert!(send.una + row.send_buffer.len as u64 <= send.next);
    assert_ne!(send.next, send.iss);
    assert!(matches!(
        row.incarnation.resend,
        fictionet_layer_tcp::conn::Resend::No
    ));
    assert!(!row.incarnation.ecn.timer_hold);
    assert!(!matches!(
        row.incarnation.congestion.recovery,
        fictionet_layer_tcp::congestion::Recovery::Fast
    ));

    let mut segments = Vec::new();
    while let Some((len, _)) = crate::common::pull(&mut a, &mut out, 3) {
        segments.push((seq_of(&out[..len]), len, out[13]));
    }
    assert_eq!(
        segments,
        [
            (seq, 980, 0x10),
            (seq.wrapping_add(960), 520, 0x18),
            (seq.wrapping_add(1460), 20, 0x11)
        ]
    );
}

#[test]
fn path_retry_includes_the_fin_of_an_oversized_data_packet() {
    let (mut a, _b) = pair(false, 16384);
    let mut out = [0; 1600];
    crate::common::row_send(&mut a, 0, &[5; 1460]).unwrap();
    a.rows[0].close().unwrap();
    let (len, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
    let seq = seq_of(&out[..len]);
    assert_eq!((len, out[13]), (1480, 0x19));

    assert_eq!(
        crate::common::icmp_error(&mut a, 0, too_big_v4(1000), seq),
        Effect::Kept
    );
    let mut repairs = Vec::new();
    while let Some((len, _)) = crate::common::pull(&mut a, &mut out, 3) {
        repairs.push((seq_of(&out[..len]), len, out[13]));
    }
    assert_eq!(
        repairs,
        [(seq, 980, 0x10), (seq.wrapping_add(960), 520, 0x19)]
    );
}

fn send_fin_with_three_sack_blocks(a: &mut Host, b: &mut Host) -> u32 {
    let mut out = [0; 1600];
    crate::common::row_send(b, 0, &[5]).unwrap();
    let (len, peer_net) = crate::common::pull(b, &mut out, 2).unwrap();
    let peer_seq = seq_of(&out[..len]);
    for gap in [10, 20, 30] {
        let segment =
            crate::common::text_at(&peer_net, &out[..len], peer_seq.wrapping_add(gap), &[5]);
        let _ = a.take(&peer_net, &segment, Syns::Taken, 2);
    }
    assert_eq!(a.rows[0].early.len, 3);

    a.rows[0].close().unwrap();
    let (len, _) = crate::common::pull(a, &mut out, 3).unwrap();
    let seq = seq_of(&out[..len]);
    assert_eq!((len, out[13]), (56, 0x11));
    seq
}

/// A FIN without data carries at most the 60 octets of a full TCP header,
/// within the 532 the smallest path leaves at the floor (552 less the IPv4
/// header): no path cut makes it oversized, so nothing is repaired at once.
#[test]
fn a_fin_without_data_fits_the_smallest_path() {
    let (mut a, mut b) = pair_with_timestamps(false, 16384, true);
    let seq = send_fin_with_three_sack_blocks(&mut a, &mut b);
    let mut out = [0; 1600];
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, too_big_v4(68), seq),
        Effect::Kept
    );
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 512 - 12);
    assert!(crate::common::pull(&mut a, &mut out, 4).is_none());
}

/// Segments of one octet fill the table of packets in flight, and then a full
/// one goes. When the path MTU falls, the full one still goes again at once.
#[test]
fn a_full_packet_is_repaired_when_small_ones_filled_the_table() {
    let places = 2;
    let (mut a, _b) = open_pair(
        false,
        made_with_flight(16384, 1000, 2 * places),
        made(16384, 900_000),
        false,
    );
    a.rows[0].set_nagle(false);
    let mut out = [0; 1600];
    for at in 0..places as u64 {
        crate::common::row_send(&mut a, 0, &[1]).unwrap();
        assert_eq!(
            crate::common::pull(&mut a, &mut out, 10 + at).unwrap().0,
            20 + 1
        );
    }
    crate::common::row_send(&mut a, 0, &[5; 1460]).unwrap();
    let (n, _) = crate::common::pull(&mut a, &mut out, 20).unwrap();
    assert_eq!(n, 20 + 1460);
    let seq = seq_of(&out[..n]);
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, too_big_v4(1000), seq),
        Effect::Kept
    );
    let (n, _) = crate::common::pull(&mut a, &mut out, 21).expect("the full one goes again");
    assert_eq!((n, seq_of(&out[..n])), (20 + 960, seq));
    let (n, _) = crate::common::pull(&mut a, &mut out, 21).expect("and the rest of it");
    assert_eq!((n, seq_of(&out[..n])), (20 + 500, seq + 960));
}

#[test]
fn an_empty_flight_arena_keeps_fin_on_ordinary_retransmission_timing() {
    let (mut a, mut b) = open_pair(
        false,
        made_with_flight(16384, 1000, 0),
        made(16384, 900_000),
        true,
    );
    let seq = send_fin_with_three_sack_blocks(&mut a, &mut b);
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, too_big_v4(68), seq),
        Effect::Kept
    );
    let mut out = [0; 1600];
    assert!(crate::common::pull(&mut a, &mut out, 4).is_none());
}

#[test]
fn an_empty_flight_arena_discards_fin_history_on_the_first_payload_send() {
    let (mut a, _b) = open_pair(
        false,
        made_with_flight(16384, 1000, 0),
        made(16384, 900_000),
        false,
    );
    crate::common::row_send(&mut a, 0, &[5; 1460]).unwrap();
    a.rows[0].close().unwrap();
    let mut out = [0; 1600];
    let (len, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
    let seq = seq_of(&out[..len]);
    assert_eq!((len, out[13]), (1480, 0x19));

    assert_eq!(
        crate::common::icmp_error(&mut a, 0, too_big_v4(1000), seq),
        Effect::Kept
    );
    assert!(crate::common::pull(&mut a, &mut out, 3).is_none());
}

#[test]
fn a_second_path_reduction_leaves_already_fitting_fragments_in_flight() {
    let (mut a, _b) = pair(false, 16384);
    crate::common::row_send(&mut a, 0, &[5; 1460]).unwrap();
    let mut out = [0; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
    assert_eq!(n, 20 + 1460);
    let seq = seq_of(&out[..n]);
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, too_big_v4(1000), seq),
        Effect::Kept
    );
    assert_eq!(
        crate::common::pull(&mut a, &mut out, 3).unwrap().0,
        20 + 960
    );
    assert_eq!(
        crate::common::pull(&mut a, &mut out, 3).unwrap().0,
        20 + 500
    );
    assert!(crate::common::pull(&mut a, &mut out, 3).is_none());

    assert_eq!(
        crate::common::icmp_error(&mut a, 0, too_big_v4(900), seq),
        Effect::Kept
    );
    let (n, _) = crate::common::pull(&mut a, &mut out, 4).unwrap();
    assert_eq!(seq_of(&out[..n]), seq);
    assert_eq!(n, 20 + 860);
    let (n, _) = crate::common::pull(&mut a, &mut out, 4).unwrap();
    assert_eq!(seq_of(&out[..n]), seq.wrapping_add(860));
    assert_eq!(n, 20 + 100);
    assert!(crate::common::pull(&mut a, &mut out, 4).is_none());
}

/// After a retransmission timeout coalesces unacknowledged octets into a
/// larger segment from SND.UNA and the link refuses that resend, the
/// immediate repair starts at SND.UNA rather than at the first send's
/// later boundary.
#[test]
fn too_big_for_a_timer_resend_resends_the_refused_octets_from_snd_una() {
    let (mut a, mut b) = pair(false, 16384);
    crate::common::row_send(&mut a, 0, &[0; 1460]).unwrap();
    settle(&mut a, &mut b, false, 2);
    settle(&mut a, &mut b, false, 250);
    a.rows[0].set_nagle(false);
    let una = a.rows[0].incarnation.send.una;
    assert_eq!(una, a.rows[0].incarnation.send.max);
    let mut out = [0; 1600];
    for len in [8, 940] {
        crate::common::row_send(&mut a, 0, &[5; 940][..len]).unwrap();
        let (n, _) = crate::common::pull(&mut a, &mut out, 251).unwrap();
        assert_eq!(n, 20 + len);
    }
    // No ACK: the retransmission timer resends from SND.UNA.
    let mut timer_resend = None;
    for t in (300..10_000).step_by(10) {
        a.fire_timers(t);
        if let Some((n, _)) = crate::common::pull(&mut a, &mut out, t) {
            timer_resend = Some((t, seq_of(&out[..n]), n - 20));
            while crate::common::pull(&mut a, &mut out, t).is_some() {}
            break;
        }
    }
    let (t, seq, len) = timer_resend.expect("the retransmission timer resent");
    assert!(len > 536, "the timer resent {len} octets at once");
    // The link refuses that resend: a Fragmentation Needed of 576 quoting it.
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, too_big_v4(576), seq),
        Effect::Kept
    );
    let mut resent = Vec::new();
    while let Some((n, _)) = crate::common::pull(&mut a, &mut out, t + 1) {
        resent.push((seq_of(&out[..n]), n - 20));
    }
    assert!(
        resent.first().is_some_and(|&(s, _)| s == seq),
        "the timer resent {len} octets at {seq} (refused); sent at once after the notice (seq, octets): {resent:?}"
    );
}

#[test]
fn path_mtu_retry_waits_for_fast_recovery_to_finish() {
    let (mut a, mut b) = pair(false, 16384);
    crate::common::row_send(&mut a, 0, &[0; 1460]).unwrap();
    settle(&mut a, &mut b, false, 2);
    settle(&mut a, &mut b, false, 250);
    a.rows[0].set_nagle(false);

    let mut out = [0u8; 1600];
    let mut segs = Vec::new();
    for i in 0..4u8 {
        crate::common::row_send(&mut a, 0, &[i + 1; 1000]).unwrap();
        let (n, _) = crate::common::pull(&mut a, &mut out, 251).unwrap();
        assert_eq!(n, 20 + 1000);
        segs.push(out[..n].to_vec());
    }

    // Drop segs[0]; deliver segs[1..4] to trigger 3 duplicate ACKs and fast recovery.
    let mut acks = Vec::new();
    for seg in &segs[1..] {
        let _ = b.take(&net(false, true), seg, Syns::Taken, 252);
        while let Some((n, _)) = crate::common::pull(&mut b, &mut out, 252) {
            acks.push(out[..n].to_vec());
        }
    }
    assert!(acks.len() >= 3);

    let mut recovery_sends = Vec::new();
    for ack in &acks {
        let _ = a.take(&net(false, false), ack, Syns::Taken, 253);
        while let Some((n, _)) = crate::common::pull(&mut a, &mut out, 253) {
            recovery_sends.push(out[..n].to_vec());
        }
    }
    // Queue extra data once inside fast recovery to spend the remaining round budget.
    crate::common::row_send(&mut a, 0, &[9; 1000]).unwrap();
    while let Some((n, _)) = crate::common::pull(&mut a, &mut out, 253) {
        recovery_sends.push(out[..n].to_vec());
    }
    assert!(
        a.rows[0].incarnation.send_cold.ep_seg_sent
            >= a.rows[0].incarnation.send_cold.ep_seg_budget,
        "round budget should be spent before PTB (sent={}, budget={})",
        a.rows[0].incarnation.send_cold.ep_seg_sent,
        a.rows[0].incarnation.send_cold.ep_seg_budget
    );
    let extra_seg = recovery_sends
        .iter()
        .find(|s| seq_of(s) == seq_of(&segs[3]).wrapping_add(1000))
        .expect("second recovery send emitted the queued 1000-byte segment")
        .clone();
    assert_eq!(extra_seg.len(), 20 + 1000);

    // PTB arrives while still in Fast Recovery with round budget spent.
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, too_big_v4(600), seq_of(&extra_seg)),
        Effect::Kept
    );
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 560);
    assert!(
        crate::common::pull(&mut a, &mut out, 254).is_none(),
        "path retry must not emit while in fast recovery"
    );

    // Deliver the retransmitted first segment so peer ACKs through segs[3],
    // exiting fast recovery while extra_seg (1000 bytes) remains unacknowledged.
    let _ = b.take(&net(false, true), &segs[0], Syns::Taken, 255);
    let mut exit_acks = Vec::new();
    while let Some((n, _)) = crate::common::pull(&mut b, &mut out, 255) {
        exit_acks.push(out[..n].to_vec());
    }
    assert!(!exit_acks.is_empty());
    for ack in &exit_acks {
        let _ = a.take(&net(false, false), ack, Syns::Taken, 256);
    }

    let mut resent = Vec::new();
    while let Some((n, _)) = crate::common::pull(&mut a, &mut out, 256) {
        assert!(n <= 600 - 20);
        resent.push((seq_of(&out[..n]), n - 20));
    }
    assert_eq!(
        resent,
        vec![
            (seq_of(&extra_seg), 560),
            (seq_of(&extra_seg).wrapping_add(560), 440),
        ]
    );
}

#[test]
fn zero_window_probe_while_path_retry_is_pending_does_not_corrupt_retry() {
    let (mut a, mut b) = pair(false, 16384);
    crate::common::row_send(&mut a, 0, &[0; 1460]).unwrap();
    settle(&mut a, &mut b, false, 2);
    settle(&mut a, &mut b, false, 250);
    a.rows[0].set_nagle(false);

    let mut out = [0u8; 1600];
    crate::common::row_send(&mut a, 0, &[7; 1200]).unwrap();
    let (n, _) = crate::common::pull(&mut a, &mut out, 251).unwrap();
    assert_eq!(n, 20 + 1200);
    let seq = seq_of(&out[..n]);

    // Peer closes window to 0 while [seq, seq + 1200) is in flight; RTO schedules
    // a zero-window probe.
    a.rows[0].incarnation.send.window = 0;
    let rto = a.rows[0].rto_ms();
    let probe_t = 251 + rto + 10;
    a.fire_timers(probe_t);

    // PTB arrives while the zero-window probe is owed and window == 0.
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, too_big_v4(600), seq),
        Effect::Kept
    );
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 560);

    // Pull emits the 1-byte zero-window probe (not a path retry).
    let (n, _) = crate::common::pull(&mut a, &mut out, probe_t).unwrap();
    assert_eq!(seq_of(&out[..n]), seq);
    assert_eq!(n, 20 + 1);
    assert!(crate::common::pull(&mut a, &mut out, probe_t).is_none());

    // When the peer reopens the window, the remaining oversized octets
    // [seq + 1, seq + 1200) go out in <= 560-byte fragments without resending
    // the 1-byte probe at `seq`.
    a.rows[0].incarnation.send.window = 4000;
    a.rows[0].owes = true;
    let mut resent = Vec::new();
    while let Some((n, _)) = crate::common::pull(&mut a, &mut out, probe_t + 1) {
        assert!(n <= 600 - 20);
        resent.push((seq_of(&out[..n]), n - 20));
    }
    assert_eq!(
        resent,
        vec![
            (seq.wrapping_add(1), 560),
            (seq.wrapping_add(561), 560),
            (seq.wrapping_add(1121), 79),
        ]
    );
}

#[test]
fn path_mtu_retry_in_timeout_recovery_stops_at_timer_resent_end() {
    let (mut a, mut b) = pair(false, 16384);
    crate::common::row_send(&mut a, 0, &[0; 1460]).unwrap();
    settle(&mut a, &mut b, false, 2);
    settle(&mut a, &mut b, false, 250);
    a.rows[0].set_nagle(false);

    let mut out = [0u8; 1600];
    // Send 200 bytes; drop it so RTO enters timeout recovery.
    crate::common::row_send(&mut a, 0, &[1; 200]).unwrap();
    let (n, _) = crate::common::pull(&mut a, &mut out, 251).unwrap();
    assert_eq!(n, 20 + 200);
    let seg0 = out[..n].to_vec();

    // Tick until RTO resends the 200 bytes (advancing send.next == send.max
    // and timer_resent.end == una + 200 while staying in Recovery::Timeout).
    let mut rto_t = 0;
    for t in (300..10_000).step_by(10) {
        a.fire_timers(t);
        if let Some((n, _)) = crate::common::pull(&mut a, &mut out, t) {
            assert_eq!(n, 20 + 200);
            rto_t = t;
            break;
        }
    }
    assert!(rto_t > 0);
    assert_eq!(
        a.rows[0].incarnation.send.next,
        a.rows[0].incarnation.send.max
    );

    // While still in timeout recovery (no ACK yet), cwnd still holds 1260 bytes.
    // Send a small 100-byte segment followed by an oversized 1000-byte segment.
    crate::common::row_send(&mut a, 0, &[2; 100]).unwrap();
    let (n, _) = crate::common::pull(&mut a, &mut out, rto_t + 1).unwrap();
    assert_eq!(n, 20 + 100);
    let seg1 = out[..n].to_vec();

    crate::common::row_send(&mut a, 0, &[3; 1000]).unwrap();
    let (n, _) = crate::common::pull(&mut a, &mut out, rto_t + 1).unwrap();
    assert_eq!(n, 20 + 1000);
    let seg2 = out[..n].to_vec();
    let seq2 = seq_of(&seg2);

    // PTB(600) arrives (new send_mss = 560) while still in timeout recovery.
    // Because seg2 starts strictly past timer_resent.end, retrying it during
    // timeout recovery would create a non-contiguous timer-resent hole.
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, too_big_v4(600), seq2),
        Effect::Kept
    );
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 560);
    assert!(
        crate::common::pull(&mut a, &mut out, rto_t + 2).is_none(),
        "path retry during timeout recovery must not jump past timer_resent.end"
    );

    // Deliver seg0 and seg1 so the peer ACKs through seg1, exiting timeout
    // recovery while seg2 remains unacknowledged; seg2 then retries at once.
    let _ = b.take(&net(false, true), &seg0, Syns::Taken, rto_t + 3);
    let _ = b.take(&net(false, true), &seg1, Syns::Taken, rto_t + 3);
    let mut acks = Vec::new();
    while let Some((n, _)) = crate::common::pull(&mut b, &mut out, rto_t + 3) {
        acks.push(out[..n].to_vec());
    }
    assert!(!acks.is_empty());
    for ack in &acks {
        let _ = a.take(&net(false, false), ack, Syns::Taken, rto_t + 4);
    }

    let mut resent = Vec::new();
    while let Some((n, _)) = crate::common::pull(&mut a, &mut out, rto_t + 4) {
        assert!(n <= 600 - 20);
        resent.push((seq_of(&out[..n]), n - 20));
    }
    assert_eq!(resent, vec![(seq2, 560), (seq2.wrapping_add(560), 440)]);
}

#[test]
fn path_mtu_retry_at_r1_goes_after_fresh_advice() {
    let (mut a, mut b) = pair(false, 16384);
    crate::common::row_send(&mut a, 0, &[0; 1460]).unwrap();
    settle(&mut a, &mut b, false, 2);
    settle(&mut a, &mut b, false, 250);
    a.rows[0].set_nagle(false);

    let mut out = [0u8; 1600];
    crate::common::row_send(&mut a, 0, &[9; 1000]).unwrap();
    let (n, _) = crate::common::pull(&mut a, &mut out, 251).unwrap();
    assert_eq!(n, 20 + 1000);
    let seq = seq_of(&out[..n]);

    // Drop every transmission until R1 (3 timeouts) has fired and the third
    // timeout retransmission has gone out.
    let mut t = 260u64;
    let mut rtos = 0u8;
    while rtos < 3 && t < 60_000 {
        a.fire_timers(t);
        if let Some((n, _)) = crate::common::pull(&mut a, &mut out, t) {
            assert_eq!(seq_of(&out[..n]), seq);
            rtos += 1;
            while crate::common::pull(&mut a, &mut out, t).is_some() {}
        }
        t += 10;
    }
    assert_eq!(rtos, 3);
    assert!(a.rows[0].incarnation.retrans.retransmissions >= 3);
    while crate::common::take_advice(&mut a) {}

    // PTB(600) arrives after R1 has been reached on SND.UNA. Retransmitting
    // SND.UNA without fresh negative advice to IP would violate RFC 9293 §3.8.3 (b).
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, too_big_v4(600), seq),
        Effect::Kept
    );
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 560);
    assert!(a.advice_owed, "to the host");
    assert!(crate::common::take_advice(&mut a), "and by the row");
    let (n, _) = crate::common::pull(&mut a, &mut out, t + 1).unwrap();
    assert_eq!((seq_of(&out[..n]), n), (seq, 20 + 560));
}

#[test]
fn path_mtu_retry_respects_cwnd() {
    // Before any data is acknowledged (SND.UNA = ISS + 1), a PMTU drop lowers
    // cwnd to the initial window at the smaller SMSS (RFC 5681 section 3.1).
    // Path retry must not transmit octets past SND.UNA + cwnd (RFC 5681 section 2).
    let (mut a, mut _b) = pair(false, 16384);
    a.rows[0].set_nagle(false);

    let mut out = [0u8; 1600];
    crate::common::row_send(&mut a, 0, &[7; 3000]).unwrap();
    let mut seqs = Vec::new();
    while let Some((n, _)) = crate::common::pull(&mut a, &mut out, 2) {
        seqs.push(seq_of(&out[..n]));
    }
    assert!(seqs.len() >= 3);
    let una = a.rows[0].incarnation.send.una;

    // PTB(576) reduces send_mss to 536 and lowers cwnd from 4*1460 to IW(536) = 4*536 = 2144.
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, too_big_v4(576), seqs[0]),
        Effect::Kept
    );
    let cwnd = a.rows[0].incarnation.congestion.cwnd;
    assert!(
        cwnd < 3000,
        "cwnd should have been lowered below flight size"
    );

    let mut max_end = una;
    while let Some((n, _)) = crate::common::pull(&mut a, &mut out, 3) {
        let len = (n - 20) as u64;
        let start =
            a.rows[0].incarnation.send.una + seq_of(&out[..n]).wrapping_sub(una as u32) as u64;
        let end = start + len;
        if end > max_end {
            max_end = end;
        }
    }
    assert!(
        max_end <= una + cwnd,
        "path retry sent up to {max_end}, past SND.UNA + cwnd = {}",
        una + cwnd
    );
}

#[test]
fn path_mtu_retry_waits_for_post_timeout_recovery_point() {
    // After a retransmission timeout with SACK enabled, RFC 6675 section 5.1
    // forbids retransmitting past unresent earlier octets while SND.UNA has
    // not reached RecoveryPoint (recover + 1).
    let (mut a, mut b) = pair(false, 16384);
    crate::common::row_send(&mut a, 0, &[0; 1460]).unwrap();
    settle(&mut a, &mut b, false, 2);
    settle(&mut a, &mut b, false, 250);
    a.rows[0].set_nagle(false);

    let mut out = [0u8; 1600];
    crate::common::row_send(&mut a, 0, &[1; 200]).unwrap();
    let (n, _) = crate::common::pull(&mut a, &mut out, 251).unwrap();
    assert_eq!(n, 20 + 200);
    let seg0 = out[..n].to_vec();

    crate::common::row_send(&mut a, 0, &[2; 400]).unwrap();
    let (n, _) = crate::common::pull(&mut a, &mut out, 251).unwrap();
    assert_eq!(n, 20 + 400);

    crate::common::row_send(&mut a, 0, &[3; 1000]).unwrap();
    let (n, _) = crate::common::pull(&mut a, &mut out, 251).unwrap();
    assert_eq!(n, 20 + 1000);
    let seg2 = out[..n].to_vec();
    let seq2 = seq_of(&seg2);

    // Trigger RTO: SND.NXT rewinds to SND.UNA and recover is set to SND.MAX - 1.
    let mut rto_t = 0;
    for t in (300..10_000).step_by(10) {
        a.fire_timers(t);
        if a.rows[0].incarnation.send.next == a.rows[0].incarnation.send.una {
            rto_t = t;
            break;
        }
    }
    assert!(rto_t > 0);
    let fictionet_layer_tcp::Planned::Segment(plan) = a.rows[0].plan() else {
        panic!("expected RTO retransmission plan");
    };
    a.rows[0].refused_after_sent(&plan);
    assert_eq!(
        a.rows[0].incarnation.send.next,
        a.rows[0].incarnation.send.max
    );

    // Partial ACK for seg0 exits Recovery::Timeout while SND.UNA <= recover
    // and the 400-byte segment was never resent after the timeout.
    let _ = b.take(&net(false, true), &seg0, Syns::Taken, rto_t + 1);
    while let Some((n, _)) = crate::common::pull(&mut b, &mut out, rto_t + 1) {
        let _ = a.take(&net(false, false), &out[..n], Syns::Taken, rto_t + 2);
    }
    assert!(a.rows[0].incarnation.send.una <= a.rows[0].incarnation.congestion.recover);

    // PTB(600) marks seg2 (1000 > 560) oversized while seg1 (400 <= 560) fits.
    // Path retry must wait until SND.UNA passes recover rather than skipping seg1.
    assert_eq!(
        crate::common::icmp_error(&mut a, 0, too_big_v4(600), seq2),
        Effect::Kept
    );
    assert!(
        crate::common::pull(&mut a, &mut out, rto_t + 3).is_none(),
        "path retry must not skip unresent post-timeout data before SND.UNA passes recover"
    );
}

#[test]
fn carrier_segment_ceiling_includes_tcp_options_and_can_be_below_the_path_floor() {
    use fictionet_core::layer::Layer;
    use fictionet_interface_datagrams::SendRefusal;
    for v6 in [false, true] {
        for stamps in [false, true] {
            let (mut a, mut b) = pair_with_timestamps(v6, 16384, stamps);
            crate::common::row_send(&mut a, 0, &[5; 1460]).unwrap();
            let max = a.rows[0].incarnation.send.max;
            let (len, _) = crate::common::prepare(&mut a, 2).unwrap();
            assert!(len > 500);
            a.unsent(2, SendRefusal::TooLarge(500));
            assert_eq!(a.rows[0].incarnation.send.max, max);
            assert_eq!(a.rows[0].incarnation.send_cold.path_mss, 480);
            assert_eq!(
                a.rows[0].incarnation.agreed.send_mss,
                if stamps { 468 } else { 480 }
            );
            let sent = settle(&mut a, &mut b, v6, 2);
            assert_eq!(sent.first(), Some(&500));
            assert!(sent.iter().all(|&n| n <= 500));
            assert_eq!(a.rows[0].incarnation.send.una, max + 1460);
        }
    }
}

#[test]
fn a_transport_quote_and_typed_facts_identify_the_connection_without_network_headers() {
    use fictionet_interface_datagrams::{DatagramEndpoints, Errored, Specific};
    let (mut a, _b) = pair(false, 4096);
    crate::common::row_send(&mut a, 0, &[9; 1000]).unwrap();
    let mut out = [0; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
    assert_eq!(n, 1020);
    let e = Errored {
        packet: &out[..8],
        start: 0,
        upper: 0,
        end: 8,
        protocol: 6,
        hop_limit: 64,
        fragment_header: false,
        specific: Specific::Destination,
        control_endpoints: DatagramEndpoints::V4 {
            source: B4,
            destination: A4,
        },
        quoted_endpoints: DatagramEndpoints::V4 {
            source: A4,
            destination: B4,
        },
        quoted_ip_len: 1040,
        quoted_header_len: 20,
        icmp: too_big_v4(1000),
    };
    assert!(core::ptr::eq(e.quoted(), &out[..8]));
    a.report(e);
    let taken = a.too_big.unwrap();
    assert_eq!(taken.destination, fictionet_core::Address::v4(B4));
    assert_eq!(taken.mtu, 1000);
    assert_eq!(taken.quoted, (1040, 20));
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 960);
}

#[test]
fn a_quote_whose_ipv4_header_length_is_not_four_times_an_ihl_is_ignored() {
    use fictionet_interface_datagrams::{DatagramEndpoints, Errored, Specific};
    // A quoted IPv4 header whose IHL field is 0 or 4, which a peer can
    // send and a carrier that reads the IHL field hands up as IHL x 4.
    for header in [0u16, 16] {
        let (mut a, _b) = pair(false, 4096);
        crate::common::row_send(&mut a, 0, &[9; 1000]).unwrap();
        let mut out = [0; 1600];
        let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
        assert_eq!(n, 1020);
        let mss = a.rows[0].incarnation.agreed.send_mss;
        let e = Errored {
            packet: &out[..8],
            start: 0,
            upper: 0,
            end: 8,
            protocol: 6,
            hop_limit: 64,
            fragment_header: false,
            specific: Specific::Destination,
            control_endpoints: DatagramEndpoints::V4 {
                source: B4,
                destination: A4,
            },
            quoted_endpoints: DatagramEndpoints::V4 {
                source: A4,
                destination: B4,
            },
            quoted_ip_len: 1040,
            quoted_header_len: header,
            icmp: too_big_v4(1000),
        };
        a.report(e);
        assert!(a.too_big.is_none(), "header length {header}");
        assert_eq!(
            a.rows[0].incarnation.agreed.send_mss, mss,
            "header length {header}"
        );
    }
}

/// A size refusal whose limit is below the path MSS but not below the send
/// MSS (the peer's MSS option holds the send MSS lower): `limit_segment`
/// lowers the path MSS while the send MSS stays, and the refusal is then
/// taken as sent (`unsent_chosen`): SND.MAX moves past the refused segment.
/// The reduction comes first (`too_large_chosen` runs `limit_segment`, then
/// `unsent_chosen`), so the log reads IP's refusal, the path reduction, then
/// the segment sent; the segment fits the reduced path.
#[test]
fn size_refusal_above_send_mss_lowers_the_path_mss_only() {
    use fictionet_core::layer::Layer;
    use fictionet_interface_datagrams::SendRefusal;
    let mut a = made(16384, 1000);
    let mut b = made(16384, 900_000);
    b.rows[0]
        .open_passive(80, fictionet_layer_tcp::Bound::Any, 1)
        .unwrap();
    a.connect(0, ends(false), 1).unwrap();
    let mut out = vec![0u8; 70_000];
    // The peer's device carries 576 octets: its <SYN,ACK> offers MSS 536.
    let (n, _) = crate::common::pull(&mut a, &mut out, 1).unwrap();
    let _ = b.take_with_mtu(&net(false, true), &out[..n], Syns::Taken, false, 1, 576);
    let _ = settle(&mut a, &mut b, false, 1);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 536);
    let path_before = a.rows[0].incarnation.send_cold.path_mss;
    crate::common::row_send(&mut a, 0, &[5; 536]).unwrap();
    let max = a.rows[0].incarnation.send.max;
    let (len, _) = crate::common::prepare(&mut a, 2).unwrap();
    assert_eq!(len, 20 + 536);
    // The congestion record logged with the reduction, before the segment
    // sent, reads the row's congestion state: `limit_segment` with the send
    // MSS kept and `unsent_chosen` leave cwnd, ssthresh and SMSS as they were.
    let c = &a.rows[0].incarnation.congestion;
    let congestion_before = (c.cwnd, c.ssthresh, c.mss);
    a.unsent(2, SendRefusal::TooLarge(1000));
    let c = &a.rows[0].incarnation.congestion;
    assert_eq!((c.cwnd, c.ssthresh, c.mss), congestion_before);
    assert_eq!(congestion_before.2, 536);
    let path_after = a.rows[0].incarnation.send_cold.path_mss;
    eprintln!("path_mss before {path_before} after {path_after} congestion {congestion_before:?}");
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 536);
    assert_eq!(path_after, 980);
    assert!(path_before > 980);
    assert_eq!(a.rows[0].incarnation.send.max, max + 536);
    assert!(len - 20 <= path_after as usize);
}

/// An ICMP error that gives no path feedback (here a soft error quoting a
/// sequence number outside SND.UNA..SND.MAX, RFC 5927 section 4.1) changes
/// nothing; the segment chosen next, at the same time, can still be refused
/// by IP as larger than the path takes, and that refusal lowers the send MSS
/// at once (RFC 9293 section 3.7.1 MMS_S, RFC 1191 section 6.4). The
/// reduction follows the ICMP error with no other input between them.
#[test]
fn a_size_refusal_right_after_an_ignored_icmp_error_lowers_the_send_mss() {
    use fictionet_core::layer::Layer;
    use fictionet_interface_datagrams::SendRefusal;
    let (mut a, _b) = pair(false, 16384);
    crate::common::row_send(&mut a, 0, &[5; 1460]).unwrap();
    let una = a.rows[0].incarnation.send.una;
    let before = a.rows[0].incarnation.agreed.send_mss;
    assert_eq!(
        crate::common::icmp_error(
            &mut a,
            0,
            PORT_UNREACHABLE_V4,
            una.wrapping_sub(1000) as u32
        ),
        Effect::Kept
    );
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, before);
    assert_eq!(a.rows[0].incarnation.soft_error, None);
    let max = a.rows[0].incarnation.send.max;
    let (len, _) = crate::common::prepare(&mut a, 2).unwrap();
    assert_eq!(len, 20 + 1460);
    a.unsent(2, SendRefusal::TooLarge(1000));
    assert_eq!(a.rows[0].incarnation.send.max, max);
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 980);
    assert_eq!(a.rows[0].incarnation.send_cold.path_mss, 980);
}

/// A SYN-SENT row opened on a small device (IP MTU 300: MSS 260) whose
/// first SYN IP refuses as too large with a transport limit that is no
/// smaller than the opening path (1500 octets): the refusal lowers no
/// segment size. It records the limit as the path's (1480 octets of
/// transport MSS room) and leaves the send MSS and the congestion state's
/// SMSS where the open set them, equal to each other.
#[test]
fn a_size_refusal_above_the_send_mss_on_a_small_device_lowers_only_the_path_mss() {
    let mut a = made(16384, 7);
    a.connect_on_device(0, ends(false), 0, 300).unwrap();
    let opened = a.rows[0].incarnation;
    assert_eq!(opened.agreed.send_mss, 260);
    assert_eq!(opened.congestion.mss, opened.agreed.send_mss);
    let (len, _) = crate::common::prepare(&mut a, 0).unwrap();
    assert!(len > 0);
    a.too_large_chosen(0, crate::icmp::Limit::Segment(1500));
    let row = a.rows[0].incarnation;
    assert_eq!(row.agreed.send_mss, 260);
    assert_eq!(row.congestion.mss, 260);
    assert_eq!(row.send_cold.path_mss, 1480);
}

/// A size refusal of the ACK a row in TIME-WAIT owes lowers the send MSS
/// and the learned path together (RFC 1191 section 6.4, RFC 9293 section
/// 3.7.1): in TIME-WAIT, as before it, the send MSS with its options fits
/// the learned path.
#[test]
fn a_size_refusal_in_time_wait_keeps_the_send_mss_within_the_path() {
    let (mut a, mut b) = pair_with_timestamps(false, 16384, true);
    crate::common::row_send(&mut a, 0, &[5; 1000]).unwrap();
    assert!(crate::common::prepare(&mut a, 2).is_some());
    a.too_large_chosen(2, crate::icmp::Limit::PathMtu(1000));
    assert_eq!(a.rows[0].incarnation.send_cold.path_mss, 960);
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 948);
    settle(&mut a, &mut b, false, 2);
    a.rows[0].close().unwrap();
    settle(&mut a, &mut b, false, 3);
    assert_eq!(a.rows[0].incarnation.state, State::FinWait2);
    b.rows[0].close().unwrap();
    let mut out = vec![0u8; 1600];
    let (n, _) = crate::common::pull(&mut b, &mut out, 4).unwrap();
    let fin = out[..n].to_vec();
    let _ = a.take(&net(false, false), &fin, Syns::Taken, 4);
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    assert!(crate::common::prepare(&mut a, 4).is_some());
    a.too_large_chosen(4, crate::icmp::Limit::Segment(600));
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    assert_eq!(a.rows[0].incarnation.send_cold.path_mss, 580);
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 568);
    assert!(crate::common::pull(&mut a, &mut out, 5).is_some());
    let _ = a.take(&net(false, false), &fin, Syns::Taken, 6);
    assert!(crate::common::pull(&mut a, &mut out, 6).is_some());
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
}
