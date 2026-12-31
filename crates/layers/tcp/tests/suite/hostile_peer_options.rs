//! Options, timestamps, RST and RFC 5961 behaviour under a hostile peer,
//! with hostile-segment and PAWS regressions.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::FireTimers;
use crate::common::Opens;
use fictionet_layer_tcp::{
    Arenas, Arrived, Bound, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, Run, State, Syns,
    Tcp, runs_for, wire,
};
use fictionet_proto_tcp::segment::{
    self, Network, Outgoing, Permitted, SackBlock, Summary, Timestamps,
};

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

fn made(connections: usize, bytes: usize, seed: u32) -> Host {
    let config = Config {
        connections,
        resets: RESETS,
    };
    let rows = (0..config.connections)
        .map(|_| {
            Conn::closed(
                vec![0; bytes],
                vec![0; bytes],
                vec![Run::EMPTY; runs_for(bytes)],
                vec![Run::EMPTY; runs_for(bytes)],
            )
        })
        .collect();
    let arenas = Arenas {
        rows,
        owed: vec![NO_RESET; config.resets],
    };
    let mut key = [0; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(&config, arenas, key).expect("the arenas fit")
}

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;
const A_TO_B: Network = Network::V4 {
    source: A,
    destination: B,
};
const B_TO_A: Network = Network::V4 {
    source: B,
    destination: A,
};

fn settle(a: &mut Host, b: &mut Host, now: u64) -> usize {
    let mut out = vec![0u8; 70000];
    let mut count = 0;
    loop {
        let mut moved = false;
        while let Some(w) = crate::common::pull(a, &mut out, now) {
            let _ = b.take(&A_TO_B, &out[..w.0], Syns::Taken, 0, now, 0);
            moved = true;
            count += 1;
        }
        while let Some(w) = crate::common::pull(b, &mut out, now) {
            let _ = a.take(&B_TO_A, &out[..w.0], Syns::Taken, 0, now, 0);
            moved = true;
            count += 1;
        }
        if !moved || count > 10_000 {
            return count;
        }
    }
}

/// A (active, port 10000) and B (passive, port 80), established at `now`,
/// both offering Timestamps when `stamps`.
fn pair_at(stamps: bool, now: u64) -> (Host, Host) {
    let mut a = made(1, 65536, 1000);
    let mut b = made(1, 65536, 900_000);
    b.listen(0, 80, Bound::Any).unwrap();
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, now).unwrap();
    a.rows[0].set_timestamps(stamps);
    b.rows[0].set_timestamps(stamps);
    settle(&mut a, &mut b, now);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    assert_eq!(
        a.rows[0].incarnation.agreed.stamps == fictionet_layer_tcp::Stamps::On,
        stamps
    );
    (a, b)
}

fn seg_bytes(net: &Network, out: &Outgoing, payload: &[u8]) -> Vec<u8> {
    let header = segment::encode(net, out, payload).expect("fits");
    let mut v = header.bytes[..header.len as usize].to_vec();
    v.extend_from_slice(payload);
    v
}

fn outgoing(seq: u32, ack: u32, flags: u8, window: u16, options: Summary) -> Outgoing {
    Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window,
        urgent: 0,
        options,
    }
}

fn stamps(value: u32, echo: u32) -> Summary {
    let mut s = Summary::absent();
    s.timestamps = Some(Timestamps { value, echo });
    s
}

fn drain(b: &mut Host, now: u64) -> Vec<segment::Decoded> {
    let mut out = vec![0u8; 70000];
    let mut got = Vec::new();
    while let Some((n, net)) = crate::common::pull(b, &mut out, now) {
        got.push(segment::decode(&net, &out[..n]).expect("B's own segment decodes"));
    }
    got
}

const F_SYN: u8 = 0x02;
const F_RST: u8 = 0x04;
const F_PSH: u8 = 0x08;
const F_ACK: u8 = 0x10;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// Hostile segments of every shape against an established row, with
/// time jumps and user calls between them: nothing may panic.
#[test]
fn hostile_segments_never_panic() {
    let mut total = 0u64;
    for seed in 1..=10u64 {
        let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
        let stamps_on = seed % 2 == 0;
        let (mut a, mut b) = pair_at(stamps_on, 1);
        let mut now = 1u64;
        let data = vec![7u8; 3000];
        let _ = crate::common::row_send(&mut b, 0, &data[..2000]);
        let _ = crate::common::row_send(&mut a, 0, &data[..2000]);
        settle(&mut a, &mut b, now);
        for step in 0..2000 {
            let r = &b.rows[0];
            let rn = wire(r.incarnation.recv.next);
            let su = wire(r.incarnation.send.una);
            let sm = wire(r.incarnation.send.max);
            let seq = match rng.below(6) {
                0 => rn,
                1 => rn.wrapping_add(rng.below(70000) as u32),
                2 => rn.wrapping_sub(rng.below(70000) as u32),
                3 => rng.next() as u32,
                4 => rn.wrapping_add(0x7fff_ffff),
                _ => rn.wrapping_add(rng.below(3) as u32),
            };
            let ack = match rng.below(6) {
                0 => su,
                1 => sm,
                2 => su.wrapping_add(rng.below(4000) as u32),
                3 => rng.next() as u32,
                4 => su.wrapping_sub(rng.below(1u64 << 31) as u32),
                _ => sm.wrapping_add(rng.below(3) as u32),
            };
            let mut flags = (rng.next() & 0xff) as u8;
            if rng.below(20) != 0 {
                flags &= !(F_SYN | F_RST);
                flags |= F_ACK;
            }
            let mut opts = Summary::absent();
            if rng.below(2) == 0 {
                let tv =
                    wire(r.incarnation.ts_recent as u64).wrapping_add(rng.below(1 << 20) as u32);
                let tv = if rng.below(5) == 0 {
                    rng.next() as u32
                } else {
                    tv
                };
                opts.timestamps = Some(Timestamps {
                    value: tv,
                    echo: rng.next() as u32,
                });
            }
            if rng.below(3) == 0 {
                let n = 1 + rng.below(3) as usize;
                for block in opts.sack.iter_mut().take(n) {
                    let l = su.wrapping_add(rng.below(5000) as u32);
                    let rgt = if rng.below(4) == 0 {
                        rng.next() as u32
                    } else {
                        l.wrapping_add(rng.below(3000) as u32)
                    };
                    *block = SackBlock {
                        left: l,
                        right: rgt,
                    };
                }
                opts.sack_len = n as u8;
            }
            if flags & F_SYN != 0 {
                if rng.below(2) == 0 {
                    opts.mss = Some(rng.next() as u16);
                }
                if rng.below(2) == 0 {
                    opts.window_scale = Some(rng.next() as u8);
                }
                if rng.below(2) == 0 {
                    opts.sack_permitted = Permitted::Yes;
                }
                opts.sack_len = 0;
            }
            let len = match rng.below(4) {
                0 => 0,
                1 => 1,
                2 => rng.below(1460) as usize,
                _ => rng.below(9000) as usize,
            };
            let payload = vec![(step & 0xff) as u8; len];
            let mut o = outgoing(seq, ack, flags, rng.next() as u16, opts);
            o.urgent = rng.next() as u16;
            if segment::encode(&A_TO_B, &o, &payload).is_none() {
                continue;
            }
            let bytes = seg_bytes(&A_TO_B, &o, &payload);
            now += match rng.below(400) {
                0 => rng.below(1 << 32),
                1..=3 => rng.below(4000),
                _ => 0,
            };
            let _ = b.take(&A_TO_B, &bytes, Syns::Taken, 0, now, 0);
            match rng.below(8) {
                0 => {
                    let _ = crate::common::row_send(&mut b, 0, &data[..rng.below(3000) as usize]);
                }
                1 => {
                    let n = b.rows[0].recv_buffer.len;
                    b.rows[0].consume(n);
                }
                2 => {
                    let _ = drain(&mut b, now);
                }
                3 => {
                    b.fire_timers(now);
                }
                _ => {}
            }
            total += 1;
            if b.rows[0].incarnation.state == State::Closed
                || b.rows[0].incarnation.state == State::Listen
            {
                let (na, nb) = pair_at(stamps_on, now);
                a = na;
                b = nb;
                let _ = crate::common::row_send(&mut b, 0, &data[..2000]);
                let _ = crate::common::row_send(&mut a, 0, &data[..2000]);
                settle(&mut a, &mut b, now);
            }
        }
        let _ = drain(&mut b, now);
        b.fire_timers(now.saturating_add(1 << 40));
        let _ = drain(&mut b, now.saturating_add(1 << 40));
    }
    assert!(total > 10_000, "{total} segments");
}

fn forged_timestamp_then_text(flags: u8) -> (u32, u32, usize) {
    let (mut a, mut b) = pair_at(true, 1);
    let _ = crate::common::row_send(&mut a, 0, b"warm up");
    settle(&mut a, &mut b, 10);
    let n = b.rows[0].recv_buffer.len;
    b.rows[0].consume(n);
    let before = b.rows[0].incarnation.ts_recent;
    let r = &b.rows[0];
    let forged = outgoing(
        wire(r.incarnation.recv.next).wrapping_sub(100),
        wire(r.incarnation.send.max).wrapping_add(1_000_000),
        flags,
        1000,
        stamps(before.wrapping_add(0x4000_0000), 0),
    );
    let payload = vec![0xee; 200];
    let bytes = seg_bytes(&A_TO_B, &forged, &payload);
    let _ = b.take(&A_TO_B, &bytes, Syns::Taken, 0, 20, 0);
    let after_forged = b.rows[0].incarnation.ts_recent;
    let _ = drain(&mut b, 20);
    let _ = crate::common::row_send(&mut a, 0, b"hello");
    for t in [30u64, 2_000, 6_000, 14_000, 30_000] {
        a.fire_timers(t);
        b.fire_timers(t);
        settle(&mut a, &mut b, t);
    }
    (before, after_forged, b.rows[0].recv_buffer.len)
}

/// RFC 5961 §5.2 bad-ACK drop must not poison TS.Recent.
#[test]
fn a_segment_dropped_by_the_ack_check_does_not_move_ts_recent() {
    let (before, after, got) = forged_timestamp_then_text(F_ACK | F_PSH);
    assert_eq!(
        after, before,
        "TS.Recent moved by a segment the ACK check discarded"
    );
    assert_eq!(
        got, 5,
        "the peer's text after the forged segment never arrived"
    );
}

/// Segment without ACK bit must not poison TS.Recent.
#[test]
fn a_segment_without_ack_does_not_move_ts_recent() {
    let (before, after, got) = forged_timestamp_then_text(F_PSH);
    assert_eq!(
        after, before,
        "TS.Recent moved by a segment with no ACK bit"
    );
    assert_eq!(
        got, 5,
        "the peer's text after the forged segment never arrived"
    );
}

/// Challenged SYN in synchronized state must not poison TS.Recent.
#[test]
fn a_challenged_syn_does_not_move_ts_recent() {
    let (before, after, got) = forged_timestamp_then_text(F_SYN);
    assert_eq!(
        after, before,
        "TS.Recent moved by a SYN answered with a challenge ACK"
    );
    assert_eq!(got, 5, "the peer's text after the forged SYN never arrived");
}

fn warm_pair() -> (Host, Host) {
    let (mut a, mut b) = pair_at(false, 1);
    let data = vec![1u8; 40000];
    let mut at = 0;
    let mut t = 2;
    while at < data.len() {
        at += crate::common::row_send(&mut a, 0, &data[at..]).unwrap();
        settle(&mut a, &mut b, t);
        let n = b.rows[0].recv_buffer.len;
        b.rows[0].consume(n);
        settle(&mut a, &mut b, t);
        t += 1;
    }
    a.fire_timers(t + 500);
    b.fire_timers(t + 500);
    settle(&mut a, &mut b, t + 500);
    assert!(
        a.rows[0].incarnation.congestion.cwnd >= 9 * 1460,
        "cwnd {}",
        a.rows[0].incarnation.congestion.cwnd
    );
    (a, b)
}

/// Unacceptable segments must not overwrite `last_rx_ack_window` and
/// suppress fast retransmit.
#[test]
fn unacceptable_segments_do_not_reset_duplicate_ack_counting() {
    let (mut a, mut b) = warm_pair();
    let data = vec![5u8; 8 * 1460];
    let sent = crate::common::row_send(&mut a, 0, &data).unwrap();
    assert_eq!(sent, data.len());
    let mut out = vec![0u8; 70000];
    let mut segs = Vec::new();
    while let Some((n, _)) = crate::common::pull(&mut a, &mut out, 1000) {
        segs.push(out[..n].to_vec());
    }
    assert!(
        segs.len() >= 5,
        "initial window sends at least five segments"
    );
    let first_seq = u32::from_be_bytes([segs[0][4], segs[0][5], segs[0][6], segs[0][7]]);
    let mut dupacks = Vec::new();
    for s in &segs[1..] {
        let _ = b.take(&A_TO_B, s, Syns::Taken, 0, 1010, 0);
        while let Some((n, _)) = crate::common::pull(&mut b, &mut out, 1010) {
            dupacks.push(out[..n].to_vec());
        }
    }
    assert!(
        dupacks.len() >= 3,
        "B sends a duplicate ACK per early segment"
    );
    let window = u16::from_be_bytes([dupacks[0][14], dupacks[0][15]]);
    for d in &dupacks {
        let r = &a.rows[0];
        let forged = Outgoing {
            source_port: 80,
            destination_port: 10000,
            sequence: wire(r.incarnation.recv.next).wrapping_add(0x4000_0000),
            acknowledgment: wire(r.incarnation.send.una),
            flags: F_ACK,
            window: window ^ 1,
            urgent: 0,
            options: Summary::absent(),
        };
        let bytes = seg_bytes(&B_TO_A, &forged, &[]);
        let _ = a.take(&B_TO_A, &bytes, Syns::Taken, 0, 1020, 0);
        let _ = a.take(&B_TO_A, d, Syns::Taken, 0, 1020, 0);
    }
    let mut resent_at_once = false;
    while let Some((n, _)) = crate::common::pull(&mut a, &mut out, 1020) {
        let seq = u32::from_be_bytes([out[4], out[5], out[6], out[7]]);
        let text = n - 4 * (out[12] >> 4) as usize;
        if seq == first_seq && text > 0 {
            resent_at_once = true;
        }
    }
    assert!(
        resent_at_once,
        "three duplicate ACKs did not trigger a fast retransmit (cwnd {}, dupacks {})",
        a.rows[0].incarnation.congestion.cwnd, a.rows[0].incarnation.congestion.duplicate_acks
    );
}

#[test]
fn duplicate_acks_alone_trigger_a_fast_retransmit() {
    let (mut a, mut b) = warm_pair();
    let data = vec![5u8; 8 * 1460];
    crate::common::row_send(&mut a, 0, &data).unwrap();
    let mut out = vec![0u8; 70000];
    let mut segs = Vec::new();
    while let Some((n, _)) = crate::common::pull(&mut a, &mut out, 1000) {
        segs.push(out[..n].to_vec());
    }
    let first_seq = u32::from_be_bytes([segs[0][4], segs[0][5], segs[0][6], segs[0][7]]);
    let mut dupacks = Vec::new();
    for s in &segs[1..] {
        let _ = b.take(&A_TO_B, s, Syns::Taken, 0, 1010, 0);
        while let Some((n, _)) = crate::common::pull(&mut b, &mut out, 1010) {
            dupacks.push(out[..n].to_vec());
        }
    }
    for d in &dupacks {
        let _ = a.take(&B_TO_A, d, Syns::Taken, 0, 1020, 0);
    }
    let mut resent_at_once = false;
    while let Some((n, _)) = crate::common::pull(&mut a, &mut out, 1020) {
        let seq = u32::from_be_bytes([out[4], out[5], out[6], out[7]]);
        if seq == first_seq && n > 4 * (out[12] >> 4) as usize {
            resent_at_once = true;
        }
    }
    assert!(resent_at_once);
}

/// Keep-alive: an out-of-window forged segment must not reset
/// `last_heard` or `probes_unanswered` to keep a dead connection alive.
#[test]
fn unacceptable_segments_do_not_reset_keep_alive_heard() {
    let (mut a, _b) = pair_at(false, 1);
    a.rows[0].set_keep_alive(1_000);
    a.rows[0].set_user_timeout(5_000);
    let heard_before = a.rows[0].incarnation.last_heard;
    let r = &a.rows[0];
    let forged = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: wire(r.incarnation.recv.next).wrapping_add(0x4000_0000),
        acknowledgment: wire(r.incarnation.send.una),
        flags: F_ACK,
        window: 1000,
        urgent: 0,
        options: Summary::absent(),
    };
    let bytes = seg_bytes(&B_TO_A, &forged, &[]);
    let _ = a.take(&B_TO_A, &bytes, Syns::Taken, 0, 900, 0);
    assert_eq!(
        a.rows[0].incarnation.last_heard, heard_before,
        "forged out-of-window segment moved last_heard"
    );
}

/// ABORT RST carries Timestamps when agreed (RFC 7323 §§3.2, 5.2).
#[test]
fn an_abort_reset_carries_timestamps_when_agreed() {
    let (mut a, _b) = pair_at(true, 1);
    a.rows[0].abort().unwrap();
    let mut out = vec![0u8; 100];
    let (n, net) = crate::common::pull(&mut a, &mut out, 5).expect("the abort's reset");
    let rst = segment::decode(&net, &out[..n]).unwrap();
    assert_eq!(rst.fields.flags & F_RST, F_RST);
    assert!(
        rst.options.timestamps.is_some(),
        "the abort's RST has no TSopt"
    );
}

/// RST for closed port echoes the triggering segment's TSval with TSval=0.
#[test]
fn a_reset_for_no_connection_echoes_the_segments_tsval() {
    let mut b = made(1, 4096, 7);
    let o = outgoing(1000, 2000, F_ACK, 100, stamps(0x1234_5678, 9));
    let bytes = seg_bytes(&A_TO_B, &o, &[]);
    assert_eq!(
        b.take(&A_TO_B, &bytes, Syns::Taken, 0, 1, 0),
        Arrived::Closed
    );
    let mut out = vec![0u8; 100];
    let (n, net) = crate::common::pull(&mut b, &mut out, 1).expect("the reset");
    let rst = segment::decode(&net, &out[..n]).unwrap();
    assert_eq!(
        rst.options.timestamps,
        Some(Timestamps {
            value: 0,
            echo: 0x1234_5678
        }),
        "the RST does not echo the segment's TSval"
    );
}

/// TSval carries a per-connection offset (RFC 7323 §7.1).
#[test]
fn tsvals_carry_a_per_connection_offset() {
    let mut a = made(2, 4096, 1000);
    let mut tsvals = Vec::new();
    for (row, port) in [(0usize, 10000u16), (1, 10001)] {
        let ends = Ends {
            network: A_TO_B,
            local_port: port,
            remote_port: 80,
        };
        let name = a.connect(row, ends, 5_000).unwrap();
        let _ = a.host_call(
            5_000,
            fictionet_interface_streams::tcp::TcpHostCall::Set {
                name,
                setting: fictionet_interface_streams::tcp::TcpSetting::Timestamps(true),
            },
        );
    }
    let mut out = vec![0u8; 100];
    while let Some((n, net)) = crate::common::pull(&mut a, &mut out, 5_000) {
        let syn = segment::decode(&net, &out[..n]).unwrap();
        tsvals.push(syn.options.timestamps.unwrap().value);
    }
    assert_eq!(tsvals.len(), 2);
    assert!(
        tsvals[0] != 5_000 || tsvals[1] != 5_000,
        "both SYNs carry TSval = the host clock in ms: {tsvals:?}"
    );
    assert_ne!(
        tsvals[0], tsvals[1],
        "distinct connections share the same TSval offset"
    );
}

/// A full reset queue does not drop an ACK for a row whose RTO is due
/// when R2 is not reached.
#[test]
fn a_full_reset_queue_does_not_drop_an_ack_that_owes_no_reset() {
    let (mut a, mut b) = pair_at(false, 1);
    crate::common::row_send(&mut a, 0, &[3u8; 100]).unwrap();
    let mut out = vec![0u8; 2000];
    let (n, _) = crate::common::pull(&mut a, &mut out, 10).unwrap();
    let _ = b.take(&A_TO_B, &out[..n], Syns::Taken, 0, 10, 0);
    let (m, _) = crate::common::pull(&mut b, &mut out, 10).expect("B's ACK");
    let ack = out[..m].to_vec();
    let due = a.rows[0].incarnation.timers.retransmit;
    assert!(due < u64::MAX);
    for port in 0..4u16 {
        let o = Outgoing {
            source_port: 7000 + port,
            destination_port: 9,
            ..outgoing(1, 1, F_ACK, 0, Summary::absent())
        };
        let bytes = seg_bytes(&B_TO_A, &o, &[]);
        assert_eq!(
            a.take(&B_TO_A, &bytes, Syns::Taken, 0, due, 0),
            Arrived::Closed
        );
    }
    let got = a.take(&B_TO_A, &ack, Syns::Taken, 0, due, 0);
    assert_eq!(got, Arrived::Row(0), "the ACK was not taken");
}

/// Challenge-ACK interval is tunable (RFC 5961 §7).
#[test]
fn challenge_ack_interval_is_tunable() {
    let (mut a, _b) = pair_at(false, 1);
    a.rows[0].set_challenge_ack_limit(1);
    a.rows[0].set_challenge_ack_interval(5_000);
    let r = &a.rows[0];
    let syn = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: wire(r.incarnation.recv.next),
        acknowledgment: wire(r.incarnation.send.una),
        flags: F_SYN,
        window: 1000,
        urgent: 0,
        options: Summary::absent(),
    };
    let bytes = seg_bytes(&B_TO_A, &syn, &[]);
    let _ = a.take(&B_TO_A, &bytes, Syns::Taken, 0, 100, 0);
    assert_eq!(drain(&mut a, 100).len(), 1);
    // At t = 2000 (< 100 + 5000), still throttled even though > 1000 ms elapsed.
    let _ = a.take(&B_TO_A, &bytes, Syns::Taken, 0, 2_000, 0);
    assert_eq!(drain(&mut a, 2_000).len(), 0);
    // At t = 5100 (>= 100 + 5000), new window opens.
    let _ = a.take(&B_TO_A, &bytes, Syns::Taken, 0, 5_100, 0);
    assert_eq!(drain(&mut a, 5_100).len(), 1);
}

/// Tolerant receiver option parsing accepts non-zero padding after EOL
/// and skips known options with a wrong length (RFC 9293 §3.1 MUST-7/MUST-69).
#[test]
fn tolerant_option_decode_accepts_nonzero_eol_padding_and_skips_wrong_length() {
    let (mut a, mut b) = pair_at(false, 1);
    crate::common::row_send(&mut a, 0, b"hello").unwrap();
    let mut out = vec![0u8; 2000];
    let _ = crate::common::pull(&mut a, &mut out, 10).unwrap();
    // Build a segment with wrong-length MSS (kind=2, len=3, 1 byte data),
    // then EOL=0 followed by non-zero padding, carrying "hi".
    let r = &b.rows[0];
    let mut raw = [0u8; 28 + 2];
    raw[0..2].copy_from_slice(&10000u16.to_be_bytes());
    raw[2..4].copy_from_slice(&80u16.to_be_bytes());
    raw[4..8].copy_from_slice(&wire(r.incarnation.recv.next).to_be_bytes());
    raw[8..12].copy_from_slice(&wire(r.incarnation.send.una).to_be_bytes());
    raw[12] = 7 << 4; // 28-byte header (8 bytes of options)
    raw[13] = F_ACK;
    raw[14..16].copy_from_slice(&1000u16.to_be_bytes());
    raw[20..28].copy_from_slice(&[2, 3, 0xaa, 0, 0xff, 0xde, 0xad, 0xbe]);
    raw[28..30].copy_from_slice(b"hi");
    // Compute checksum over A_TO_B.
    let csum = fictionet_codec::checksum::Internet::of_total(
        segment::pseudo_const(&A_TO_B)
            + (raw.len() as u64)
            + u64::from(!fictionet_codec::checksum::internet(&raw)),
    )
    .value();
    raw[16..18].copy_from_slice(&csum.to_be_bytes());
    // Strict decode rejects; tolerant decode_received accepts and delivers "hi".
    assert!(segment::decode(&A_TO_B, &raw).is_err());
    assert!(segment::decode_received(&A_TO_B, &raw).is_ok());
    assert_eq!(
        b.take(&A_TO_B, &raw, Syns::Taken, 0, 20, 0),
        Arrived::Row(0)
    );
    assert_eq!(b.rows[0].recv_buffer.len, 2);
}

/// PAWS across 32-bit wrap and RFC 7323 §5.5 24-day invalidation.
#[test]
fn paws_wraps_and_invalidates_after_24_days() {
    let day = 24 * 60 * 60 * 1000u64;
    for (idle, tsval_back, taken) in [
        (1_000u64, true, false),
        (23 * day, true, false),
        (25 * day, true, true),
        (1_000, false, true),
    ] {
        let (mut a, mut b) = pair_at(true, 1);
        let _ = crate::common::row_send(&mut a, 0, b"x");
        settle(&mut a, &mut b, 5);
        let n = b.rows[0].recv_buffer.len;
        b.rows[0].consume(n);
        b.rows[0].incarnation.ts_recent = 0xffff_fff0;
        let now = 5 + idle;
        let r = &b.rows[0];
        let tsval = if tsval_back { 0x8000_0000 } else { 0x0000_0005 };
        let o = outgoing(
            wire(r.incarnation.recv.next),
            wire(r.incarnation.send.una),
            F_ACK | F_PSH,
            1000,
            stamps(tsval, wire(now)),
        );
        let bytes = seg_bytes(&A_TO_B, &o, b"abc");
        let _ = b.take(&A_TO_B, &bytes, Syns::Taken, 0, now, 0);
        assert_eq!(
            b.rows[0].recv_buffer.len == 3,
            taken,
            "idle {idle} tsval {tsval:#x}: taken {}",
            b.rows[0].recv_buffer.len
        );
        if taken {
            assert_eq!(b.rows[0].incarnation.ts_recent, tsval);
        }
    }
}

/// The first of four segments of 100 octets is lost, and the other three
/// arrive: whether their duplicate ACKs had it resent at once. `sent`
/// octets arrived before them.
fn small_segment_lost_after(sent: usize) -> bool {
    let (mut a, mut b) = (made(1, 65536, 1000), made(1, 65536, 900_000));
    // An MSS under 1,095 octets: the initial window is four segments.
    a.set_device_mtu(1000);
    b.set_device_mtu(1000);
    b.listen(0, 80, Bound::Any).unwrap();
    let (local_address, remote_address) = fictionet_layer_tcp::addresses_of(&A_TO_B);
    let open = fictionet_interface_streams::tcp::TcpHostCall::OpenActive {
        row: 0,
        local_address,
        local_port: 10000,
        remote_address,
        remote_port: 80,
    };
    let _ = a.host_call(1, open);
    a.rows[0].set_nagle(false);
    settle(&mut a, &mut b, 1);
    // The peer's scaled window is known, so its next ACK is a duplicate.
    crate::common::row_send(&mut b, 0, &[9]).unwrap();
    crate::common::row_send(&mut a, 0, &vec![4; sent]).unwrap();
    settle(&mut a, &mut b, 2);
    let n = b.rows[0].recv_buffer.len;
    b.rows[0].consume(n);
    a.fire_timers(500);
    b.fire_timers(500);
    settle(&mut a, &mut b, 500);

    let mut out = vec![0u8; 2000];
    let mut segments = Vec::new();
    for k in 0..4u8 {
        crate::common::row_send(&mut a, 0, &[k; 100]).unwrap();
        let (n, _) = crate::common::pull(&mut a, &mut out, 1000).expect("a segment");
        segments.push(out[..n].to_vec());
    }
    for segment in &segments[1..] {
        let _ = b.take(&A_TO_B, segment, Syns::Taken, 0, 1010, 0);
        let (n, _) = crate::common::pull(&mut b, &mut out, 1010).expect("a duplicate ACK");
        let _ = a.take(&B_TO_A, &out[..n], Syns::Taken, 0, 1020, 0);
    }
    let congestion = a.rows[0].incarnation.congestion;
    assert_eq!(congestion.duplicate_acks, 3, "after {sent}");
    let mut resent = false;
    while let Some((n, _)) = crate::common::pull(&mut a, &mut out, 1020) {
        resent |= out[4..8] == segments[0][4..8] && n > 4 * (out[12] >> 4) as usize;
    }
    resent
}

/// The third duplicate ACK resends the segment at SND.UNA (RFC 6675 section
/// 5 step 1), also when it is the connection's first segment and less than
/// two segments' octets are SACKed above it.
#[test]
fn a_third_duplicate_ack_resends_the_first_data_segment() {
    assert!(small_segment_lost_after(1), "a later segment");
    assert!(small_segment_lost_after(0), "the first segment");
}
