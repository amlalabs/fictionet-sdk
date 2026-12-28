//! R1 (RFC 9293 section 3.8.3 (b)): once R1 is reached for SND.UNA, negative advice
//! goes to IP before each later transmission of it. The row log records advice only
//! at an expiry, so SND.UNA must not go again before the next expiry.
#![allow(
    missing_docs,
    clippy::pedantic,
    clippy::nursery,
    clippy::too_many_arguments
)]

use crate::common::FireTimers;
use crate::common::Opens;
use fictionet_core::layer::Layer;
use fictionet_layer_tcp::{
    ACK, Arenas, Bound, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, Run, Sack, State, Syns,
    Tcp, layout, runs_for, wire,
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
    make_host_bytes(rows, resets, seed, 1024, 8)
}

fn make_host_bytes(rows: usize, resets: usize, seed: u32, bytes: usize, runs: usize) -> Host {
    let config = Config {
        connections: rows,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs,
        early_runs: runs,
        resets,
    };
    let need = layout(&config);
    let rows_vec = (0..need.rows)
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

/// The sequence number of a pulled TCP segment (no IP header).
fn seq_of(out: &[u8]) -> u32 {
    u32::from_be_bytes([out[4], out[5], out[6], out[7]])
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
    let _ = crate::common::row_send(&mut a, 0, b"x").expect("warmup send");
    settle(&mut a, &mut b, 105);

    let _ = crate::common::row_send(&mut a, 0, b"hello world").expect("send");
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
    assert!(crate::common::take_advice(&mut a), "advice at R1");
    a.unblocked();
    let mut buf = [0u8; 256];
    let t = a.rows[0].now;
    let (n, _) = crate::common::pull(&mut a, &mut buf, t).expect("first wire send");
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
    assert!(
        t + 3 < expiry,
        "no expiry between the wire send and the duplicates"
    );
    assert_eq!(a.rows[0].incarnation.send.una, una);
    while let Some((n, _)) = crate::common::pull(&mut a, &mut buf, t + 3) {
        assert_ne!(
            seq_of(&buf[..n]),
            wire(una),
            "SND.UNA sent again at R1 with no negative advice since its last send"
        );
    }
}

/// The same with SACK: R1 reached while the first segment is held; after its wire
/// send the first segment is lost and the peer's duplicate ACKs SACK the rest. The
/// scoreboard must not send SND.UNA again before an expiry logs negative advice.
#[test]
fn r1_reached_while_held_then_sack_loss() {
    let bytes = 1 << 16;
    let mut a = make_host_bytes(1, RESETS, 63, bytes, runs_for(bytes));
    let mut b = make_host_bytes(1, RESETS, 64, bytes, runs_for(bytes));
    establish_pair(&mut a, &mut b, 0, 19032, 80, 100);
    assert_eq!(a.rows[0].incarnation.agreed.sack, Sack::On);
    // Warm up: slow start opens cwnd past three segments.
    for _ in 0..12 {
        let _ = crate::common::row_send(&mut a, 0, &vec![1u8; 4000]).expect("warmup send");
        settle(&mut a, &mut b, 105);
        let ready = {
            let (x, y) = b.rows[0].readable();
            x.len() + y.len()
        };
        b.rows[0].consume(ready);
        settle(&mut a, &mut b, 105);
    }
    assert!(a.rows[0].incarnation.congestion.cwnd >= 8 * 1460);

    let text = vec![7u8; 12000];
    let _ = crate::common::row_send(&mut a, 0, &text).expect("send");
    a.prepare(110).expect("first segment offered");
    a.deferred(110);
    let una = a.rows[0].incarnation.send.una;
    assert_eq!(a.rows[0].incarnation.send.max, una);
    for k in 1..=fictionet_layer_tcp::R1_RETRANSMISSIONS {
        let at = a.rows[0].incarnation.timers.retransmit;
        a.prepare(at).expect("held segment offered again");
        a.deferred(at);
        assert_eq!(a.rows[0].incarnation.retrans.retransmissions, k);
    }
    assert!(crate::common::take_advice(&mut a), "advice at R1");
    a.unblocked();
    let mut out = vec![0u8; 1600];
    let t = a.rows[0].now;
    let mut sent = Vec::new();
    while let Some((n, net)) = crate::common::pull(&mut a, &mut out, t) {
        sent.push((out[..n].to_vec(), net));
    }
    assert!(sent.len() >= 2, "several segments in flight");
    assert_eq!(seq_of(&sent[0].0), wire(una));
    let expiry = a.rows[0].incarnation.timers.retransmit;
    // Every segment but the first reaches B; B's duplicate ACKs (with SACK) reach A,
    // and what A sends in answer (limited transmit) reaches B, until nothing moves.
    let mut queue: Vec<(Vec<u8>, Network)> = sent.into_iter().skip(1).collect();
    while !queue.is_empty() {
        for (seg, net) in std::mem::take(&mut queue) {
            let _ = b.take(&net, &seg, Syns::Taken, t + 1);
            while let Some((n, back)) = crate::common::pull(&mut b, &mut out, t + 1) {
                let ack = out[..n].to_vec();
                let _ = a.take(&back, &ack, Syns::Taken, t + 1);
                while let Some((m, fwd)) = crate::common::pull(&mut a, &mut out, t + 1) {
                    assert_ne!(
                        seq_of(&out[..m]),
                        wire(una),
                        "SND.UNA sent again at R1 with no negative advice since its last send"
                    );
                    queue.push((out[..m].to_vec(), fwd));
                }
            }
        }
    }
    let c = a.rows[0].incarnation.congestion;
    assert!(
        c.duplicate_acks >= 3,
        "three duplicate ACKs reached A: dup {} recovery {:?} recover {} una {}",
        c.duplicate_acks,
        c.recovery,
        c.recover,
        una
    );
    assert!(
        t + 2 < expiry,
        "no expiry between the wire send and the duplicates"
    );
    assert_eq!(a.rows[0].incarnation.send.una, una);
    while let Some((n, _)) = crate::common::pull(&mut a, &mut out, t + 2) {
        assert_ne!(
            seq_of(&out[..n]),
            wire(una),
            "SND.UNA sent again at R1 with no negative advice since its last send"
        );
    }
}

/// R1's report (RFC 9293 section 3.8.3 (e)) across the first wire send of a held
/// data segment: R1 is reached while the link holds the segment and the report
/// goes then. The timeouts counted while it was held carry across the wire send,
/// so the stall is one: the next expiry sends SND.UNA again with negative advice
/// and no second report.
#[test]
fn r1_reported_while_held_then_resent_after_the_wire_send() {
    use fictionet_core::layer::{Pulled, Takes};
    use fictionet_interface_streams::Notice;
    use fictionet_interface_streams::tcp::TcpReport;
    let mut a = make_host(1, RESETS, 65);
    let mut b = make_host(1, RESETS, 66);
    establish_pair(&mut a, &mut b, 0, 19033, 80, 100);
    let _ = crate::common::row_send(&mut a, 0, b"x").expect("warmup send");
    settle(&mut a, &mut b, 105);

    let _ = crate::common::row_send(&mut a, 0, b"hello world").expect("send");
    a.prepare(110).expect("first segment offered");
    a.deferred(110);
    let una = a.rows[0].incarnation.send.una;
    assert_eq!(a.rows[0].incarnation.send.max, una);
    let mut held_reports = 0;
    for k in 1..=fictionet_layer_tcp::R1_RETRANSMISSIONS {
        let at = a.rows[0].incarnation.timers.retransmit;
        a.prepare(at).expect("held segment offered again");
        a.deferred(at);
        assert_eq!(a.rows[0].incarnation.retrans.retransmissions, k);
        assert_eq!(a.rows[0].incarnation.send.max, una);
        let now = a.rows[0].now;
        while let Pulled::Up(Notice::Report(ev)) = Takes::pull(&mut a, now) {
            if matches!(ev.report, TcpReport::ExcessiveRetransmission) {
                held_reports += 1;
            }
        }
    }
    assert_eq!(
        held_reports, 1,
        "R1 reported once while the segment was held"
    );
    assert!(crate::common::take_advice(&mut a), "advice at R1");
    a.unblocked();
    let mut buf = [0u8; 256];
    let t = a.rows[0].now;
    let (n, _) = crate::common::pull(&mut a, &mut buf, t).expect("first wire send");
    assert_eq!(seq_of(&buf[..n]), wire(una));
    assert_eq!(a.rows[0].incarnation.send.max, una + 11);
    let expiry = a.rows[0].incarnation.timers.retransmit;
    assert!(t < expiry);
    a.fire_timers(expiry);
    let mut sent_reports = 0;
    while let Pulled::Up(Notice::Report(ev)) = Takes::pull(&mut a, expiry) {
        if matches!(ev.report, TcpReport::ExcessiveRetransmission) {
            sent_reports += 1;
        }
    }
    assert!(
        crate::common::take_advice(&mut a),
        "advice at the expiry after the wire send"
    );
    let (n, _) = crate::common::pull(&mut a, &mut buf, expiry).expect("the resend at the expiry");
    assert_eq!(seq_of(&buf[..n]), wire(una));
    assert_eq!(
        a.rows[0].incarnation.retrans.retransmissions,
        fictionet_layer_tcp::R1_RETRANSMISSIONS + 1
    );
    assert_eq!(
        sent_reports, 0,
        "one excessive-retransmission report for the stall, made while the segment was held"
    );
}

/// R1's advice (RFC 9293 section 3.8.3 (b), "transmissions of the same segment")
/// at a simultaneous open: R1 is reached for our SYN, the SYN goes again after the
/// advice, and then the peer's SYN crosses it. The SYN,ACK that answers is not a
/// transmission of the SYN: it goes at once, at our SYN's sequence number, with
/// no new negative advice.
#[test]
fn r1_reached_for_the_syn_then_a_crossing_syn() {
    let mut a = make_host(1, RESETS, 67);
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 19034,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    let mut buf = [0u8; 256];
    let (n, _) = crate::common::pull(&mut a, &mut buf, 100).expect("the SYN");
    let iss = seq_of(&buf[..n]);
    let mut now = 100;
    for k in 1..=fictionet_layer_tcp::R1_RETRANSMISSIONS {
        now = a.rows[0].incarnation.timers.retransmit;
        a.fire_timers(now);
        assert_eq!(a.rows[0].incarnation.retrans.retransmissions, k);
        if k == fictionet_layer_tcp::R1_RETRANSMISSIONS {
            assert!(crate::common::take_advice(&mut a), "advice at R1");
        }
        let (n, _) = crate::common::pull(&mut a, &mut buf, now).expect("the SYN again");
        assert_eq!(seq_of(&buf[..n]), iss);
    }
    assert_eq!(a.rows[0].incarnation.state, State::SynSent);
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let syn = build_seg(
        &peer_net,
        80,
        19034,
        7000,
        0,
        fictionet_layer_tcp::SYN,
        1000,
        &[],
    );
    assert!(now + 1 < a.rows[0].incarnation.timers.retransmit);
    let _ = a.take(&peer_net, &syn, Syns::Taken, now + 1);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(
        a.rows[0].incarnation.retrans.retransmissions,
        fictionet_layer_tcp::R1_RETRANSMISSIONS
    );
    let advised = crate::common::take_advice(&mut a);
    let (n, _) = crate::common::pull(&mut a, &mut buf, now + 1).expect("the SYN,ACK");
    assert_eq!(
        seq_of(&buf[..n]),
        iss,
        "the SYN,ACK carries the SYN's sequence number"
    );
    assert_eq!(buf[13] & 0x12, 0x12, "SYN and ACK set");
    assert!(
        !advised,
        "the first SYN,ACK is not a transmission of the SYN: no new negative advice"
    );
}

/// The zero window ends an R1 stall only once our SYN is acknowledged
/// (`sameDeferredSynStall`, `zeroWindowRegime`). R1 is reached and reported while
/// the link holds our SYN; the SYN goes, the peer's SYN crosses it, and CLOSE
/// takes the row to FIN-WAIT-1 with our SYN still unacknowledged. An ACK of ISS
/// with a zero window is refused and keeps the stall: the R1 mark and the count stay,
/// and the next expiry sends no second report.
#[test]
fn r1_held_syn_report_kept_across_a_zero_window_ack_before_syn_acked() {
    use fictionet_core::layer::{Pulled, Takes};
    use fictionet_interface_streams::Notice;
    use fictionet_interface_streams::tcp::TcpReport;
    let mut a = make_host(1, RESETS, 69);
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 19035,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    a.prepare(100).expect("the SYN offered");
    a.deferred(100);
    let iss = a.rows[0].incarnation.send.iss;
    let mut reports = 0;
    for k in 1..=fictionet_layer_tcp::R1_RETRANSMISSIONS {
        let at = a.rows[0].incarnation.timers.retransmit;
        a.prepare(at).expect("held SYN offered again");
        a.deferred(at);
        assert_eq!(a.rows[0].incarnation.retrans.retransmissions, k);
        let now = a.rows[0].now;
        while let Pulled::Up(Notice::Report(ev)) = Takes::pull(&mut a, now) {
            if matches!(ev.report, TcpReport::ExcessiveRetransmission) {
                reports += 1;
            }
        }
    }
    assert_eq!(reports, 1, "R1 reported once while the SYN was held");
    assert!(
        a.rows[0].incarnation.retrans.r1_advised,
        "the R1 mark is set"
    );
    let _ = crate::common::take_advice(&mut a);
    a.unblocked();
    let mut buf = [0u8; 256];
    let t = a.rows[0].now;
    let (n, _) = crate::common::pull(&mut a, &mut buf, t).expect("the SYN on the wire");
    assert_eq!(seq_of(&buf[..n]), wire(iss));
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let syn = build_seg(
        &peer_net,
        80,
        19035,
        7000,
        0,
        fictionet_layer_tcp::SYN,
        1000,
        &[],
    );
    let _ = a.take(&peer_net, &syn, Syns::Taken, t + 1);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    while crate::common::pull(&mut a, &mut buf, t + 1).is_some() {}
    a.rows[0].close().expect("close");
    while crate::common::pull(&mut a, &mut buf, t + 1).is_some() {}
    assert_eq!(a.rows[0].incarnation.state, State::FinWait1);
    assert_eq!(
        a.rows[0].incarnation.send.una, iss,
        "our SYN is not acknowledged"
    );
    let count = a.rows[0].incarnation.retrans.retransmissions;
    let zero = build_seg(&peer_net, 80, 19035, 7001, wire(iss), ACK, 0, &[]);
    let _ = a.take(&peer_net, &zero, Syns::Taken, t + 2);
    assert_eq!(a.rows[0].incarnation.state, State::FinWait1);
    assert_eq!(a.rows[0].incarnation.send.una, iss);
    assert_eq!(
        a.rows[0].incarnation.send.window, 1000,
        "an ACK that does not cover our SYN gives no window"
    );
    assert_eq!(
        a.rows[0].incarnation.retrans.retransmissions, count,
        "the count stays: no zero-window regime before our SYN is acknowledged"
    );
    assert!(
        a.rows[0].incarnation.retrans.r1_advised,
        "the R1 mark stays"
    );
    let expiry = a.rows[0].incarnation.timers.retransmit;
    a.fire_timers(expiry);
    let mut later = 0;
    while let Pulled::Up(Notice::Report(ev)) = Takes::pull(&mut a, expiry) {
        if matches!(ev.report, TcpReport::ExcessiveRetransmission) {
            later += 1;
        }
    }
    assert_eq!(
        a.rows[0].incarnation.retrans.retransmissions,
        count + 1,
        "the expiry counts on in the same stall"
    );
    assert_eq!(
        later, 0,
        "one report for the stall, made while the SYN was held"
    );
}

/// The zero window that ends an R1 stall is the usable one (`zeroWindowRegime`),
/// not the window the peer last advertised. A repacketized segment that starts
/// before the last window update acknowledges new data without updating the
/// window: the usable window drops to zero while the advertised one stays open.
/// Probes then reach R1 and are reported. A duplicate ACK in that state answers
/// the probes: the count restarts and the R1 mark clears, so the stall ended.
#[test]
fn r1_stall_ends_at_an_ack_while_the_usable_window_is_zero() {
    use fictionet_core::layer::{Pulled, Takes};
    use fictionet_interface_streams::Notice;
    use fictionet_interface_streams::tcp::TcpReport;
    let mut a = make_host(1, RESETS, 71);
    let mut b = make_host(1, RESETS, 72);
    establish_pair(&mut a, &mut b, 0, 19036, 80, 100);
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let shift = a.rows[0].incarnation.agreed.send_shift;
    let raw: u16 = 20;
    let open = (raw as u64) << shift;
    let n0 = a.rows[0].incarnation.recv.next;
    let u0 = a.rows[0].incarnation.send.una;
    let mut buf = [0u8; 1600];
    // The peer sends ten octets, then shrinks its window to `open` octets.
    let data = build_seg(
        &peer_net,
        80,
        19036,
        wire(n0),
        wire(u0),
        ACK,
        1000,
        &[5u8; 10],
    );
    let _ = a.take(&peer_net, &data, Syns::Taken, 101);
    while crate::common::pull(&mut a, &mut buf, 101).is_some() {}
    assert_eq!(a.rows[0].incarnation.recv.next, n0 + 10);
    let shrink = build_seg(&peer_net, 80, 19036, wire(n0 + 10), wire(u0), ACK, raw, &[]);
    let _ = a.take(&peer_net, &shrink, Syns::Taken, 102);
    assert_eq!(a.rows[0].incarnation.send.window, open);
    assert_eq!(a.rows[0].incarnation.send.wl1, n0 + 10);
    // We fill the window and keep more queued.
    let _ = crate::common::row_send(&mut a, 0, &vec![1u8; open as usize + 100]).expect("send");
    // The sender's silly-window avoidance holds the small window until its override.
    let mut t = 103;
    while crate::common::pull(&mut a, &mut buf, t).is_some() {}
    let mut waits = 0;
    while a.rows[0].incarnation.send.max < u0 + open {
        waits += 1;
        assert!(waits < 16, "the window fills");
        t = a.rows[0].incarnation.timers.wake.max(t + 1);
        a.fire_timers(t);
        while crate::common::pull(&mut a, &mut buf, t).is_some() {}
    }
    assert_eq!(a.rows[0].incarnation.send.max, u0 + open);
    // A repacketized segment from before the window update acknowledges it all.
    let repack = build_seg(
        &peer_net,
        80,
        19036,
        wire(n0 + 5),
        wire(u0 + open),
        ACK,
        raw,
        &[5u8; 10],
    );
    let _ = a.take(&peer_net, &repack, Syns::Taken, t + 1);
    assert_eq!(a.rows[0].incarnation.send.una, u0 + open);
    assert_eq!(
        a.rows[0].incarnation.send.wl1,
        n0 + 10,
        "the window was not updated"
    );
    assert_eq!(
        a.rows[0].incarnation.send.window, 0,
        "the usable window is zero"
    );
    while crate::common::pull(&mut a, &mut buf, t + 1).is_some() {}
    // Probes into the zero window time out until R1 is reached and reported.
    let mut now = t + 1;
    let mut reports = 0;
    let mut steps = 0;
    while a.rows[0].incarnation.retrans.retransmissions < fictionet_layer_tcp::R1_RETRANSMISSIONS {
        steps += 1;
        assert!(steps < 64, "probes reach R1");
        now = a.rows[0].incarnation.timers.wake.max(now + 1);
        a.fire_timers(now);
        while crate::common::pull(&mut a, &mut buf, now).is_some() {}
        while let Pulled::Up(Notice::Report(ev)) = Takes::pull(&mut a, now) {
            if matches!(ev.report, TcpReport::ExcessiveRetransmission) {
                reports += 1;
            }
        }
        let _ = crate::common::take_advice(&mut a);
    }
    assert_eq!(reports, 1, "R1 reported for the probe stall");
    assert!(a.rows[0].incarnation.retrans.r1_advised);
    let una = a.rows[0].incarnation.send.una;
    assert!(
        una < a.rows[0].incarnation.send.max,
        "the probe is outstanding"
    );
    // A duplicate ACK, newer than the last update, with the same open window.
    let dup = build_seg(
        &peer_net,
        80,
        19036,
        wire(n0 + 15),
        wire(una),
        ACK,
        raw,
        &[],
    );
    let _ = a.take(&peer_net, &dup, Syns::Taken, now + 1);
    assert_eq!(a.rows[0].incarnation.send.una, una, "the ACK moves nothing");
    assert_eq!(
        a.rows[0].incarnation.retrans.retransmissions, 0,
        "the stall ended: the count restarts"
    );
    assert!(
        !a.rows[0].incarnation.retrans.r1_advised,
        "the stall ended: the R1 mark clears"
    );
}

/// R1's zero-window clock (`R1Clock`): once a zero-window probe is answered, the
/// retransmission timeouts of the stall are not counted, so R1 is never reached for an
/// answered probe (RFC 9293 section 3.8.6.1, MUST-37: answered probes are no delivery
/// failure).
#[test]
fn r1_answered_zero_window_probes_count_no_timeouts() {
    let mut a = make_host(1, RESETS, 73);
    let mut b = make_host(1, RESETS, 74);
    establish_pair(&mut a, &mut b, 0, 19037, 80, 100);
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let n0 = a.rows[0].incarnation.recv.next;
    let u0 = a.rows[0].incarnation.send.una;
    let mut buf = [0u8; 1600];
    // The peer closes its window.
    let close = build_seg(&peer_net, 80, 19037, wire(n0), wire(u0), ACK, 0, &[]);
    let _ = a.take(&peer_net, &close, Syns::Taken, 101);
    assert_eq!(a.rows[0].incarnation.send.window, 0);
    let _ = crate::common::row_send(&mut a, 0, b"hello").expect("send");
    let mut now = 101;
    while crate::common::pull(&mut a, &mut buf, now).is_some() {}
    // Run until a probe is outstanding.
    let mut steps = 0;
    while a.rows[0].incarnation.send.max == u0 {
        steps += 1;
        assert!(
            steps < 16,
            "a probe goes: wake {}",
            a.rows[0].incarnation.timers.wake
        );
        now = a.rows[0].incarnation.timers.wake.max(now + 1);
        a.fire_timers(now);
        while crate::common::pull(&mut a, &mut buf, now).is_some() {}
    }
    // The peer answers the probe without taking it: the window stays closed.
    let answer = build_seg(&peer_net, 80, 19037, wire(n0), wire(u0), ACK, 0, &[]);
    let _ = a.take(&peer_net, &answer, Syns::Taken, now + 1);
    assert_eq!(a.rows[0].incarnation.send.una, u0);
    assert!(matches!(
        a.rows[0].incarnation.probe_answered,
        fictionet_layer_tcp::Answered::Yes
    ));
    now += 1;
    // Each expiry while the probes are answered is not counted; the peer answers the
    // next probe the same way.
    for _ in 0..8 {
        assert!(matches!(
            a.rows[0].incarnation.probe_answered,
            fictionet_layer_tcp::Answered::Yes
        ));
        now = a.rows[0].incarnation.timers.wake.max(now + 1);
        a.fire_timers(now);
        while crate::common::pull(&mut a, &mut buf, now).is_some() {}
        assert_eq!(
            a.rows[0].incarnation.retrans.retransmissions, 0,
            "no timeout counted while the probes are answered"
        );
        now += 1;
        let _ = a.take(&peer_net, &answer, Syns::Taken, now);
    }
    assert!(
        !crate::common::take_advice(&mut a),
        "no R1 for answered probes"
    );
}

/// A general arrival on an ESTABLISHED row (a duplicate ACK in the window) leaves the
/// row's negative-advice-owed bit as the tick left it: not owed before R1, owed once
/// R1 is reached. Only a timeout and the passive SYN retry set it.
#[test]
fn general_arrival_keeps_the_advice_bit() {
    let mut a = make_host(1, RESETS, 71);
    let mut b = make_host(1, RESETS, 72);
    establish_pair(&mut a, &mut b, 0, 19041, 80, 100);
    let _ = crate::common::row_send(&mut a, 0, b"hello").expect("send");
    let mut buf = [0u8; 256];
    let _ = crate::common::pull(&mut a, &mut buf, 105).expect("first send");
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let dup = |a: &Host| {
        let r = &a.rows[0].incarnation;
        let wnd = (r.send.window >> r.agreed.send_shift) as u16;
        build_seg(
            &peer_net,
            80,
            19041,
            wire(r.recv.next),
            wire(r.send.una),
            ACK,
            wnd,
            &[],
        )
    };
    assert!(!a.rows[0].incarnation.retrans.negative_advice_owed);
    let _ = a.take(&peer_net, &dup(&a), Syns::Taken, 106);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert!(
        !a.rows[0].incarnation.retrans.negative_advice_owed,
        "a general arrival before R1 owes no advice"
    );
    for k in 1..=fictionet_layer_tcp::R1_RETRANSMISSIONS {
        let at = a.rows[0].incarnation.timers.retransmit;
        let _ = crate::common::pull(&mut a, &mut buf, at).expect("resend");
        assert_eq!(a.rows[0].incarnation.retrans.retransmissions, k);
    }
    assert!(
        a.rows[0].incarnation.retrans.negative_advice_owed,
        "advice owed at R1"
    );
    let t = a.rows[0].now;
    let _ = a.take(&peer_net, &dup(&a), Syns::Taken, t);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert!(
        a.rows[0].incarnation.retrans.negative_advice_owed,
        "a general arrival keeps the advice owed"
    );
}
