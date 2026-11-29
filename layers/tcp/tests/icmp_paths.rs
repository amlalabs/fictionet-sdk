//! ICMP errors and path MTU as they act on a connection: which errors end
//! it, which are only reported, and how a smaller path changes what is
//! sent.
#![allow(
    missing_docs,
    clippy::pedantic,
    clippy::nursery,
    clippy::too_many_arguments
)]

use fictionet_interface_datagrams::{Errored, IcmpMessage, Specific};
use fictionet_layer_tcp::{
    Arenas, Config, Conn, Effect, Ends, Memory, NO_RESET, Owed, RESETS, Run, State, Syns, Tcp,
    layout, runs_for,
};
use fictionet_proto_tcp::segment::Network;

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Listeners = [fictionet_layer_tcp::Listener; fictionet_layer_tcp::LISTENERS];
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

fn made(bytes: usize, seed: u32) -> Host {
    made_with_ipv4_floor(
        bytes,
        seed,
        fictionet_interface_datagrams::DEFAULT_IPV4_PATH_MTU_FLOOR,
    )
}

fn made_with_ipv4_floor(bytes: usize, seed: u32, floor: u16) -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs: runs_for(bytes),
        early_runs: fictionet_layer_tcp::EARLY_RUNS,
        resets: RESETS,
    };
    let need = layout(&config);
    let rows = (0..need.rows)
        .map(|_| {
            let mut conn = Conn::closed_with_flight(
                vec![0; need.receive_bytes],
                vec![0; need.send_bytes],
                vec![Run::EMPTY; need.early],
                vec![Run::EMPTY; need.runs],
                vec![
                    Run::EMPTY;
                    fictionet_layer_tcp::flight_runs_for_ipv4_floor(need.send_bytes, floor)
                ],
            );
            assert!(conn.set_ipv4_path_mtu_floor(floor));
            conn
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
        while let Some((n, _)) = a.pull(&mut out, now) {
            sent.push(n);
            let _ = b.take(&net(v6, true), &out[..n], Syns::Taken, now);
            moved = true;
        }
        while let Some((n, _)) = b.pull(&mut out, now) {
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
    let mut a = made(bytes, 1000);
    let mut b = made(bytes, 900_000);
    b.rows[0]
        .open_passive(80, fictionet_layer_tcp::Bound::Any)
        .unwrap();
    a.connect(0, ends(v6), 1).unwrap();
    settle(&mut a, &mut b, v6, 1);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    (a, b)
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
        .open_passive(80, fictionet_layer_tcp::Bound::Any)
        .unwrap();
    a.connect(0, ends(false), 1).unwrap();
    let mut out = [0; 1600];
    let (n, _) = a.pull(&mut out, 1).expect("send SYN");
    let _ = b.take(&net(false, true), &out[..n], Syns::Taken, 1);
    let (n, _) = b.pull(&mut out, 1).expect("send SYN and ACK");
    let syn_ack_seq = seq_of(&out[..n]);
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);

    for seq in [syn_ack_seq.wrapping_add(1), syn_ack_seq] {
        let icmp_bytes = make_v4_icmp_bytes(3, 3, [0; 4], B4, A4, 44, 80, 10000, seq);
        b.report(Errored {
            packet: &icmp_bytes,
            start: 0,
            upper: 28,
            end: 36,
            protocol: 6,
            hop_limit: 64,
            fragment_header: false,
            specific: Specific::Destination,
        });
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
        .open_passive(80, fictionet_layer_tcp::Bound::Any)
        .unwrap();
    a.connect(0, ends(false), 1).unwrap();
    let mut out = [0; 1600];
    let (n, _) = a.pull(&mut out, 1).expect("send SYN");
    let _ = b.take(&net(false, true), &out[..n], Syns::Taken, 1);
    let (n, _) = b.pull(&mut out, 1).expect("send SYN and ACK");
    let syn_ack_seq = seq_of(&out[..n]);
    assert_eq!(b.rows[0].send(&[7u8; 300]), Ok(300));
    let icmp_bytes = make_v4_icmp_bytes(3, 3, [0; 4], B4, A4, 44, 80, 10000, syn_ack_seq);
    b.report(Errored {
        packet: &icmp_bytes,
        start: 0,
        upper: 28,
        end: 36,
        protocol: 6,
        hop_limit: 64,
        fragment_header: false,
        specific: Specific::Destination,
    });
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
    a.pull(&mut out, 1).expect("send initial SYN");
    let (n, _) = b.pull(&mut out, 1).expect("send crossing SYN");
    let _ = a.take(&net(false, false), &out[..n], Syns::Taken, 2);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    let (n, _) = a.pull(&mut out, 2).expect("send SYN and ACK");
    let syn_ack_seq = seq_of(&out[..n]);
    let icmp_bytes = make_v4_icmp_bytes(3, 3, [0; 4], A4, B4, 44, 10000, 80, syn_ack_seq);
    a.report(Errored {
        packet: &icmp_bytes,
        start: 0,
        upper: 28,
        end: 36,
        protocol: 6,
        hop_limit: 64,
        fragment_header: false,
        specific: Specific::Destination,
    });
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
        let (n, _) = a.pull(&mut out, 1).unwrap();
        let seq = seq_of(&out[..n]);
        let message = IcmpMessage {
            kind: 1,
            code,
            rest: [0; 4],
        };
        assert_eq!(
            a.rows[0].icmp_error(message, true, seq),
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
    a.rows[0].send(&[1; 100]).unwrap();
    let mut out = vec![0u8; 1600];
    let (n, _) = a.pull(&mut out, 2).unwrap();
    let seq = seq_of(&out[..n]);
    assert_eq!(
        a.rows[0].icmp_error(PORT_UNREACHABLE_V4, false, seq),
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
        a.rows[0].send(&[9; 3 * 1460]).unwrap();
        let mut out = vec![0u8; 1600];
        let mut seqs = Vec::new();
        while let Some((n, _)) = a.pull(&mut out, 2) {
            if n == 20 + 1460 {
                seqs.push(seq_of(&out[..n]));
            }
        }
        assert!(seqs.len() >= 3, "three full segments in flight: {seqs:?}");
        for seq in &seqs {
            let icmp_bytes = make_v4_icmp_bytes(3, 4, [0; 4], A4, B4, 1520, 10000, 80, *seq);
            let errored = Errored {
                packet: &icmp_bytes[..],
                start: 0,
                upper: 28,
                end: 36,
                protocol: 6,
                hop_limit: 64,
                fragment_header: false,
                specific: Specific::Destination,
            };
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
        a.rows[0].send(&[9; 3 * 1460]).unwrap();
        let mut out = vec![0u8; 1600];
        let mut seqs = Vec::new();
        while let Some((n, _)) = a.pull(&mut out, 2) {
            if n == 20 + 1460 {
                seqs.push(seq_of(&out[..n]));
            }
        }
        assert!(seqs.len() >= 3, "three full segments in flight: {seqs:?}");
        for seq in &seqs {
            let icmp_bytes = make_v4_icmp_bytes(3, 4, [0; 4], A4, B4, 1500, 10000, 80, *seq);
            let errored = Errored {
                packet: &icmp_bytes[..],
                start: 0,
                upper: 28,
                end: 36,
                protocol: 6,
                hop_limit: 64,
                fragment_header: false,
                specific: Specific::Destination,
            };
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
    a.rows[0].send(&[5; 200]).unwrap();
    let mut out = vec![0u8; 1600];
    let (n, _) = a.pull(&mut out, 2).unwrap();
    let seq = seq_of(&out[..n]);
    let ptb_1000 = IcmpMessage {
        kind: 2,
        code: 0,
        rest: 1000u32.to_be_bytes(),
    };
    assert_eq!(a.rows[0].icmp_error(ptb_1000, true, seq), Effect::Kept);
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, before_send);
    assert_eq!(a.rows[0].incarnation.send_cold.path_mss, before_path);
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
    a.rows[0].send(&[5; 1460]).expect("queue initial data");
    let mut out = [0; 1600];
    let (n, _) = a.pull(&mut out, 2).expect("send initial data");
    assert_eq!(
        a.rows[0].icmp_error(too_big_v4(576), false, seq_of(&out[..n])),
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
    a.rows[0].send(&[5; 1460]).expect("queue initial data");
    settle(&mut a, &mut b, false, 2);
    settle(&mut a, &mut b, false, 250);
    assert!(a.rows[0].incarnation.send.una > a.rows[0].incarnation.send.iss + 1);
    let old = a.rows[0].incarnation.congestion;
    a.rows[0].send(&[6; 1460]).expect("queue more data");
    let mut out = [0; 1600];
    let (n, _) = a.pull(&mut out, 251).expect("send another segment");
    assert_eq!(
        a.rows[0].icmp_error(too_big_v4(576), false, seq_of(&out[..n])),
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
    a.rows[0].send(&[5; 1460]).unwrap();
    let mut out = vec![0u8; 1600];
    let (n, _) = a.pull(&mut out, 2).unwrap();
    assert_eq!(n, 20 + 1460);
    let seq = seq_of(&out[..n]);
    assert_eq!(
        a.rows[0].icmp_error(too_big_v4(576), false, seq),
        Effect::Kept
    );
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 536);
    let mut longest = 0;
    for t in (3..5000).step_by(50) {
        a.tick(t);
        while let Some((n, _)) = a.pull(&mut out, t) {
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
/// Linux sends that segment again at once at the new size
/// (tcp_v4_mtu_reduced -> tcp_simple_retransmit), the immediate form RFC
/// 1191 section 6.4 offers ("the retransmission could be done in
/// immediate response to a notification that the Path MTU has changed").
/// Waiting for the retransmission timeout costs a second per PMTU step,
/// and a user timeout under a second gives up first (DST round 4: seeds
/// 175117, 291794, 222721).
#[test]
fn too_big_segment_goes_again_at_once() {
    let (mut a, _b) = pair(false, 16384);
    a.rows[0].send(&[5; 1460]).unwrap();
    let mut out = vec![0u8; 1600];
    let (n, _) = a.pull(&mut out, 2).unwrap();
    assert_eq!(n, 20 + 1460);
    let seq = seq_of(&out[..n]);
    assert_eq!(
        a.rows[0].icmp_error(too_big_v4(576), false, seq),
        Effect::Kept
    );
    let mut sent = Vec::new();
    while let Some((n, _)) = a.pull(&mut out, 3) {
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
    a.rows[0].send(&[5; 1460]).unwrap();
    let max = a.rows[0].incarnation.send.max;
    let (len, _) = a.choose(2).unwrap();
    assert_eq!(len, 20 + 1460);
    a.too_large_chosen(2, 576);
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

/// RFC 8200 section 8.1: the IPv6 pseudo-header is the source and
/// destination addresses, the 32-bit upper-layer length and the next
/// header, three zero octets before it. A segment the stack sends over
/// IPv6 checks under that sum computed here independently.
#[test]
fn ipv6_segments_carry_the_rfc_8200_pseudo_header_checksum() {
    let (mut a, mut b) = pair(true, 4096);
    a.rows[0].send(&[0xab; 333]).unwrap();
    let mut out = vec![0u8; 1600];
    let (n, network) = a.pull(&mut out, 2).unwrap();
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
    c.rows[0].send(&[0xab; 10]).unwrap();
    let (n, _) = c.pull(&mut out, 2).unwrap();
    let _ = d.take(&wrong, &out[..n], Syns::Taken, 2);
    let (x, y) = d.rows[0].readable();
    assert_eq!(x.len() + y.len(), 0);
}

/// RFC 9293 sections 3.10.4 and 3.10.7.4 with RFC 1122 4.2.3.9: after the
/// user has called CLOSE in a passive SYN-RECEIVED, a hard ICMP error does
/// not send the row back to LISTEN; it is CLOSED and the user told, as in
/// an active SYN-RECEIVED. DST seed group A: the row went back to LISTEN
/// with the CLOSE forgotten.
#[test]
fn hard_error_after_close_in_passive_syn_received_closes() {
    let mut a = made(4096, 1000);
    let mut b = made(4096, 900_000);
    b.rows[0]
        .open_passive(80, fictionet_layer_tcp::Bound::Any)
        .unwrap();
    a.connect(0, ends(false), 1).unwrap();
    let mut out = [0; 1600];
    let (n, _) = a.pull(&mut out, 1).expect("send SYN");
    let _ = b.take(&net(false, true), &out[..n], Syns::Taken, 1);
    let (n, _) = b.pull(&mut out, 1).expect("send SYN and ACK");
    let syn_ack_seq = seq_of(&out[..n]);
    assert_eq!(b.rows[0].send(&[7u8; 300]), Ok(300));
    assert_eq!(b.rows[0].close(), Ok(()));
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    let icmp_bytes = make_v4_icmp_bytes(3, 3, [0; 4], B4, A4, 44, 80, 10000, syn_ack_seq);
    b.report(Errored {
        packet: &icmp_bytes,
        start: 0,
        upper: 28,
        end: 36,
        protocol: 6,
        hop_limit: 64,
        fragment_header: false,
        specific: Specific::Destination,
    });
    assert_eq!(b.rows[0].incarnation.state, State::Closed);
    assert!(b.reports_owed);
    assert!(b.rows[0].reports.icmp.active);
    assert_eq!(b.rows[0].reports.icmp.code, 3);
}

/// DST round 4 (seeds 2108301, 2100354, 1003087): a fast retransmission
/// of SND.UNA's segment leaves the retransmission timer where it was, so
/// the timer resends the same segment a fraction of a millisecond later.
/// Linux rearms the timer when it retransmits the head
/// (tcp_xmit_retransmit_queue: `if (skb == rtx_head ...)
/// tcp_reset_xmit_timer(sk, ICSK_TIME_RETRANS, ...)`).
/// (In this file for its two-host helpers.)
#[test]
fn a_fast_retransmission_of_the_first_segment_rearms_the_retransmission_timer() {
    let (mut a, mut b) = pair(false, 65536);
    a.rows[0].send(&[5; 12 * 1460]).unwrap();
    let mut out = vec![0u8; 70_000];
    let (n, _) = a.pull(&mut out, 2).unwrap();
    let first = seq_of(&out[..n]);
    let mut resent_at = None;
    let mut queue: Vec<Vec<u8>> = Vec::new();
    while let Some((n, _)) = a.pull(&mut out, 2) {
        queue.push(out[..n].to_vec());
    }
    let mut now = 2;
    for _ in 0..200 {
        now += 1;
        let mut acks = Vec::new();
        for s in queue.drain(..) {
            let _ = b.take(&net(false, true), &s, Syns::Taken, now);
            while let Some((n, _)) = b.pull(&mut out, now) {
                acks.push(out[..n].to_vec());
            }
        }
        now += 1;
        for k in acks {
            let _ = a.take(&net(false, false), &k, Syns::Taken, now);
            while let Some((n, _)) = a.pull(&mut out, now) {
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

/// DST round 7, stress seed 6104473 (ours>ours, conn 0): a Packet Too Big
/// that lowers the SMSS rewinds SND.NXT to the quoted segment, so every
/// segment from it is sent again at once, also those that fit the new
/// SMSS (here a 123-octet segment: resent at the instant of a Fragmentation
/// Needed naming 1492, between two timer resends). Linux sends again only
/// what no longer fits: `tcp_simple_retransmit` marks lost the skbs whose
/// length is above the new MSS; a segment that fits waits for its timer or
/// its ACK.
#[test]
fn too_big_does_not_resend_a_segment_that_fits_the_new_size() {
    let (mut a, _b) = pair(false, 16384);
    a.rows[0].send(&[5; 123]).unwrap();
    let mut out = vec![0u8; 1600];
    let (n, _) = a.pull(&mut out, 2).unwrap();
    assert_eq!(n, 20 + 123);
    let seq = seq_of(&out[..n]);
    assert_eq!(
        a.rows[0].icmp_error(too_big_v4(576), false, seq),
        Effect::Kept
    );
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 536);
    let mut sent = Vec::new();
    while let Some((n, _)) = a.pull(&mut out, 3) {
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
    a.rows[0].send(&[0; 1460]).unwrap();
    settle(&mut a, &mut b, false, 2);
    settle(&mut a, &mut b, false, 250);
    assert_eq!(
        a.rows[0].incarnation.send.una,
        a.rows[0].incarnation.send.max
    );
    a.rows[0].set_nagle_off();
    let mut out = [0; 1600];
    let mut flight = Vec::new();
    for len in [123, 1200, 181, 900] {
        a.rows[0].send(&[5; 1200][..len]).unwrap();
        let (n, _) = a.pull(&mut out, 251).unwrap();
        assert_eq!(n, 20 + len);
        flight.push((seq_of(&out[..n]), len));
    }

    assert_eq!(
        a.rows[0].icmp_error(too_big_v4(576), false, flight[1].0),
        Effect::Kept
    );
    let mut resent = Vec::new();
    while let Some((n, _)) = a.pull(&mut out, 252) {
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
fn a_second_path_reduction_leaves_already_fitting_fragments_in_flight() {
    let (mut a, _b) = pair(false, 16384);
    a.rows[0].send(&[5; 1460]).unwrap();
    let mut out = [0; 1600];
    let (n, _) = a.pull(&mut out, 2).unwrap();
    assert_eq!(n, 20 + 1460);
    let seq = seq_of(&out[..n]);
    assert_eq!(
        a.rows[0].icmp_error(too_big_v4(1000), false, seq),
        Effect::Kept
    );
    assert_eq!(a.pull(&mut out, 3).unwrap().0, 20 + 960);
    assert_eq!(a.pull(&mut out, 3).unwrap().0, 20 + 500);
    assert!(a.pull(&mut out, 3).is_none());

    assert_eq!(
        a.rows[0].icmp_error(too_big_v4(900), false, seq),
        Effect::Kept
    );
    let (n, _) = a.pull(&mut out, 4).unwrap();
    assert_eq!(seq_of(&out[..n]), seq);
    assert_eq!(n, 20 + 860);
    let (n, _) = a.pull(&mut out, 4).unwrap();
    assert_eq!(seq_of(&out[..n]), seq.wrapping_add(860));
    assert_eq!(n, 20 + 100);
    assert!(a.pull(&mut out, 4).is_none());
}

/// A valid low IPv4 MTU report cannot reduce the connection's SMSS
/// below the IP layer's path MTU floor less the IPv4 and TCP headers.
#[test]
fn fragmentation_needed_below_552_lowers_the_smss_only_to_512() {
    let (mut a, _b) = pair(false, 16384);
    a.rows[0].send(&[5; 1460]).unwrap();
    let mut out = vec![0u8; 1600];
    let (n, _) = a.pull(&mut out, 2).unwrap();
    assert_eq!(n, 20 + 1460);
    let seq = seq_of(&out[..n]);
    assert_eq!(
        a.rows[0].icmp_error(too_big_v4(68), false, seq),
        Effect::Kept
    );
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 552 - 20 - 20);
    let mut sent = Vec::new();
    while let Some((n, _)) = a.pull(&mut out, 3) {
        sent.push(n);
    }
    assert!(
        sent.first().is_some_and(|&n| n == 20 + 512),
        "segments sent 1 ms after the notice (octets with the TCP header): {sent:?}"
    );
}

/// DST round 10 (seed 9106399, round 9 no-v6 stress batch, ours>lwip):
/// after a retransmission timeout the stack resent its unacknowledged
/// octets cut differently from their first send (an 8-octet segment and a
/// 940-octet one went first; the timeout resent 940 from SND.UNA, then 8;
/// here 948 in one segment). The link refused the resend from SND.UNA and
/// sent a Fragmentation Needed quoting it; the stack then resent at once
/// only the 940-octet packet of the first send (from SND.UNA + 8), whose
/// boundaries it recorded, not the refused one, so the 8 octets at SND.UNA
/// wait for the next timeout. Linux resends what it last sent:
/// `tcp_simple_retransmit` marks lost every skb in the retransmit queue
/// longer than the new MSS, and the queue holds the octets as last sent
/// (`tcp_retrans_try_collapse` joins skbs at a retransmission), so the
/// refused octets go again from SND.UNA.
#[test]
fn too_big_for_a_timer_resend_resends_the_refused_octets_from_snd_una() {
    let (mut a, mut b) = pair(false, 16384);
    a.rows[0].send(&[0; 1460]).unwrap();
    settle(&mut a, &mut b, false, 2);
    settle(&mut a, &mut b, false, 250);
    a.rows[0].set_nagle_off();
    let una = a.rows[0].incarnation.send.una;
    assert_eq!(una, a.rows[0].incarnation.send.max);
    let mut out = [0; 1600];
    for len in [8, 940] {
        a.rows[0].send(&[5; 940][..len]).unwrap();
        let (n, _) = a.pull(&mut out, 251).unwrap();
        assert_eq!(n, 20 + len);
    }
    // No ACK: the retransmission timer resends from SND.UNA.
    let mut timer_resend = None;
    for t in (300..10_000).step_by(10) {
        a.tick(t);
        if let Some((n, _)) = a.pull(&mut out, t) {
            timer_resend = Some((t, seq_of(&out[..n]), n - 20));
            while a.pull(&mut out, t).is_some() {}
            break;
        }
    }
    let (t, seq, len) = timer_resend.expect("the retransmission timer resent");
    assert!(len > 536, "the timer resent {len} octets at once");
    // The link refuses that resend: a Fragmentation Needed of 576 quoting it.
    assert_eq!(
        a.rows[0].icmp_error(too_big_v4(576), false, seq),
        Effect::Kept
    );
    let mut resent = Vec::new();
    while let Some((n, _)) = a.pull(&mut out, t + 1) {
        resent.push((seq_of(&out[..n]), n - 20));
    }
    assert!(
        resent.first().is_some_and(|&(s, _)| s == seq),
        "the timer resent {len} octets at {seq} (refused); sent at once after the notice (seq, octets): {resent:?}"
    );
}

#[test]
fn a_lower_ipv4_path_mtu_floor_repairs_a_shorter_segment() {
    let mut a = made_with_ipv4_floor(2048, 1000, 400);
    let mut b = made(2048, 900_000);
    b.rows[0]
        .open_passive(80, fictionet_layer_tcp::Bound::Any)
        .unwrap();
    a.connect(0, ends(false), 1).unwrap();
    settle(&mut a, &mut b, false, 1);
    a.rows[0].send(&[0; 440]).unwrap();
    let mut segment = [0; 512];
    let (sent, _) = a.pull(&mut segment, 2).unwrap();
    assert_eq!(sent, 460);
    let seq = seq_of(&segment[..sent]);

    assert_eq!(
        a.rows[0].icmp_error(too_big_v4(296), false, seq),
        Effect::Kept
    );
    let (resent, _) = a
        .pull(&mut segment, 3)
        .expect("oversized segment is repaired");
    assert_eq!(seq_of(&segment[..resent]), seq);
    assert_eq!(resent, 380);
}
