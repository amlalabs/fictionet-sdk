//! The first SACK block and the newest segment (RFC 2018 sections 4 and 8, `sackTrigger` as
//! call 21 restates it): an out-of-order segment wholly past a kept FIN names no octets, and the
//! ACK it draws reports the old run first; a segment at the kept FIN, one straddling it, and one
//! past a FIN the run table forgot; and, over random arrivals with full-table eviction and FIN
//! cuts, the run at `early_last` holds every octet of the newest segment at or past RCV.NXT
//! (`RowMatchesInc.early_last_newest`).
#![allow(
    missing_docs,
    clippy::pedantic,
    clippy::nursery,
    dead_code,
    unused_imports
)]

use crate::common::Opens;
use fictionet_layer_tcp::{
    Arenas, Arrived, Bound, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, Run, State, Syns,
    Tcp, layout, runs_for, wire,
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
        receive_bytes: bytes,
        send_bytes: bytes,
        runs: runs_for(bytes),
        resets: RESETS,
    };
    let need = layout(&config);
    let rows = (0..need.rows)
        .map(|_| {
            Conn::closed(
                vec![0; need.receive_bytes],
                vec![0; need.send_bytes],
                vec![Run::EMPTY; need.runs],
                vec![Run::EMPTY; need.runs],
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
        while let Some(w) = a.pull(&mut out, now) {
            let _ = b.take(&A_TO_B, &out[..w.0], Syns::Taken, now);
            moved = true;
            count += 1;
        }
        while let Some(w) = b.pull(&mut out, now) {
            let _ = a.take(&B_TO_A, &out[..w.0], Syns::Taken, now);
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
    while let Some((n, net)) = b.pull(&mut out, now) {
        got.push(segment::decode(&net, &out[..n]).expect("B's own segment decodes"));
    }
    got
}

const F_FIN: u8 = 0x01;
#[allow(dead_code)]
const F_SYN: u8 = 0x02;
const F_RST: u8 = 0x04;
const F_PSH: u8 = 0x08;
const F_ACK: u8 = 0x10;

#[test]
fn sack_first_block_misses_newest_segment_past_kept_fin() {
    let (a, mut b) = pair_at(false, 1);
    assert_eq!(
        b.rows[0].incarnation.agreed.sack,
        fictionet_layer_tcp::Sack::On
    );
    let _ = a;
    let now = 1u64;
    let rn = wire(b.rows[0].incarnation.recv.next);
    let sn = wire(b.rows[0].incarnation.send.next);
    // 1. Five octets at RCV.NXT+10 with FIN: held, FIN kept at RCV.NXT+15.
    let s1 = seg_bytes(
        &A_TO_B,
        &outgoing(
            rn.wrapping_add(10),
            sn,
            F_ACK | F_FIN,
            65535,
            Summary::absent(),
        ),
        &[1u8; 5],
    );
    let _ = b.take(&A_TO_B, &s1, Syns::Taken, now);
    let first = drain(&mut b, now);
    for d in &first {
        println!(
            "after 1: seq={} ack={} flags={:#x} sack={:?}",
            d.fields.sequence,
            d.fields.acknowledgment,
            d.fields.flags,
            &d.options.sack[..d.options.sack_len as usize]
        );
    }
    println!(
        "early_fin-next={} early_last={} early.len={}",
        b.rows[0]
            .incarnation
            .recv_cold
            .early_fin
            .wrapping_sub(b.rows[0].incarnation.recv.next),
        b.rows[0].incarnation.recv_cold.early_last,
        b.rows[0].early.len
    );
    // 2. Five octets at RCV.NXT+20, inside the window, past the kept FIN.
    let s2 = seg_bytes(
        &A_TO_B,
        &outgoing(rn.wrapping_add(20), sn, F_ACK, 65535, Summary::absent()),
        &[2u8; 5],
    );
    let _ = b.take(&A_TO_B, &s2, Syns::Taken, now);
    println!(
        "window edge-next={}",
        b.rows[0].incarnation.recv.edge - b.rows[0].incarnation.recv.next
    );
    let second = drain(&mut b, now);
    assert!(!second.is_empty(), "segment 2 draws an ACK");
    for d in &second {
        let blocks = &d.options.sack[..d.options.sack_len as usize];
        println!(
            "after 2: seq={} ack={} flags={:#x} sack={:?}",
            d.fields.sequence, d.fields.acknowledgment, d.fields.flags, blocks
        );
        assert_eq!(d.fields.acknowledgment, rn);
        let first = blocks[0];
        let off_l = first.left.wrapping_sub(rn);
        let off_r = first.right.wrapping_sub(rn);
        println!("first block, offsets from RCV.NXT: [{off_l}, {off_r})");
        // SackOptionOk's first-block rule for the trigger (segment 2, not
        // advancing the ACK) needs RCV.NXT+20 in the first block.
        assert!(
            !(off_l <= 20 && 20 < off_r),
            "first block covers the newest segment"
        );
    }
}

// Checks for call 21 (rulings 2026-12-03): `sackTrigger` leaves out octets at or past a FIN kept
// before the arrival. Each prints the first block of the ACK drawn by the newest segment.

fn first_block_after(
    b: &mut Host,
    rn: u32,
    sn: u32,
    seq_off: u32,
    len: usize,
    now: u64,
) -> (u32, u32) {
    let s = seg_bytes(
        &A_TO_B,
        &outgoing(
            rn.wrapping_add(seq_off),
            sn,
            F_ACK,
            65535,
            Summary::absent(),
        ),
        &vec![3u8; len],
    );
    let _ = b.take(&A_TO_B, &s, Syns::Taken, now);
    let out = drain(b, now);
    assert!(!out.is_empty(), "the segment draws an ACK");
    let d = &out[0];
    let blocks = &d.options.sack[..d.options.sack_len as usize];
    println!(
        "seg +{seq_off}..+{}: ack-rn={} blocks={:?}",
        seq_off as usize + len,
        d.fields.acknowledgment.wrapping_sub(rn),
        blocks
            .iter()
            .map(|k| (k.left.wrapping_sub(rn), k.right.wrapping_sub(rn)))
            .collect::<Vec<_>>()
    );
    assert_eq!(d.fields.acknowledgment, rn);
    (
        blocks[0].left.wrapping_sub(rn),
        blocks[0].right.wrapping_sub(rn),
    )
}

fn kept_fin_at_15() -> (Host, u32, u32) {
    let (_a, mut b) = pair_at(false, 1);
    let rn = wire(b.rows[0].incarnation.recv.next);
    let sn = wire(b.rows[0].incarnation.send.next);
    let s1 = seg_bytes(
        &A_TO_B,
        &outgoing(
            rn.wrapping_add(10),
            sn,
            F_ACK | F_FIN,
            65535,
            Summary::absent(),
        ),
        &[1u8; 5],
    );
    let _ = b.take(&A_TO_B, &s1, Syns::Taken, 1);
    let _ = drain(&mut b, 1);
    assert_eq!(
        b.rows[0].incarnation.recv_cold.early_fin - b.rows[0].incarnation.recv.next,
        15
    );
    (b, rn, sn)
}

#[test]
fn sack_segment_at_kept_fin() {
    // +15..+20, starting exactly at the kept FIN: nothing of it is before the FIN (len 0 under
    // the restated trigger); native holds nothing and reports the old run.
    let (mut b, rn, sn) = kept_fin_at_15();
    let first = first_block_after(&mut b, rn, sn, 15, 5, 1);
    assert_eq!(first, (10, 15));
    assert_eq!(b.rows[0].early.len, 1);
}

#[test]
fn sack_segment_straddling_kept_fin() {
    // +12..+20 with the FIN at +15: the restated trigger is +12..+15 (len 3); native holds
    // [+12, +15) and its first block [+10, +15) contains the trigger.
    let (mut b, rn, sn) = kept_fin_at_15();
    let first = first_block_after(&mut b, rn, sn, 12, 8, 1);
    assert!(
        first.0 <= 12 && 15 <= first.1,
        "first block contains +12..+15"
    );
    assert_eq!(first, (10, 15));
    assert_eq!(b.rows[0].early.len, 1);
    assert_eq!(
        b.rows[0].incarnation.recv_cold.early_fin - b.rows[0].incarnation.recv.next,
        15
    );
}

#[test]
fn sack_segment_past_forgotten_fin() {
    // A FIN kept at +1005; then one-octet runs below it fill the run table, and one more evicts
    // the highest run, the FIN's (`evict_highest_run` forgets the FIN). A segment past the old
    // FIN is then held, and the first block reports it.
    let (_a, mut b) = pair_at(false, 1);
    let rn = wire(b.rows[0].incarnation.recv.next);
    let sn = wire(b.rows[0].incarnation.send.next);
    let s1 = seg_bytes(
        &A_TO_B,
        &outgoing(
            rn.wrapping_add(1000),
            sn,
            F_ACK | F_FIN,
            65535,
            Summary::absent(),
        ),
        &[1u8; 5],
    );
    let _ = b.take(&A_TO_B, &s1, Syns::Taken, 1);
    let _ = drain(&mut b, 1);
    let cap = runs_for(65536);
    let mut off = 10u32;
    while b.rows[0].early.len < cap {
        let s = seg_bytes(
            &A_TO_B,
            &outgoing(rn.wrapping_add(off), sn, F_ACK, 65535, Summary::absent()),
            &[2u8; 1],
        );
        let _ = b.take(&A_TO_B, &s, Syns::Taken, 1);
        let _ = drain(&mut b, 1);
        off += 2;
    }
    assert!(b.rows[0].incarnation.recv_cold.early_fin != fictionet_layer_tcp::FAR);
    let s = seg_bytes(
        &A_TO_B,
        &outgoing(rn.wrapping_add(off), sn, F_ACK, 65535, Summary::absent()),
        &[2u8; 1],
    );
    let _ = b.take(&A_TO_B, &s, Syns::Taken, 1);
    let _ = drain(&mut b, 1);
    println!(
        "runs={} early_fin={}",
        b.rows[0].early.len, b.rows[0].incarnation.recv_cold.early_fin
    );
    assert_eq!(
        b.rows[0].incarnation.recv_cold.early_fin,
        fictionet_layer_tcp::FAR,
        "the FIN is forgotten"
    );
    let first = first_block_after(&mut b, rn, sn, 2000, 5, 1);
    println!("first block after the forgotten FIN: {first:?}");
}

// Check for call 21's row clause (rulings 2026-12-03, call 24 item 3): after every arrival, when
// the newest segment did not advance RCV.NXT, the run at `early_last` holds every octet of the
// restated trigger (in the window, at or past RCV.NXT, before a FIN kept before the arrival), and
// the first SACK block of the ACK it draws is that run. Random segments, FINs and reads against
// run tables of three, four and 62 places, so `evict_highest_run` and `hold_fin` both run.

fn pair_sized(bytes: usize, seed: u32) -> (Host, Host) {
    let mut a = made(1, bytes, 1000 + seed);
    let mut b = made(1, bytes, 900_000 + seed);
    b.listen(0, 80, Bound::Any).unwrap();
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
    a.rows[0].set_timestamps(false);
    b.rows[0].set_timestamps(false);
    settle(&mut a, &mut b, 1);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    (a, b)
}

struct Lcg(u64);

impl Lcg {
    fn below(&mut self, n: u64) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 33) % n
    }
}

#[test]
fn early_last_run_holds_the_newest_segment() {
    let mut rng = Lcg(21);
    let mut held = 0u32;
    let mut evicted = 0u32;
    let mut cut = 0u32;
    for trial in 0..600u32 {
        let bytes = [2144usize, 4096, 65536][(trial % 3) as usize];
        let (_a, mut b) = pair_sized(bytes, trial);
        let sn = wire(b.rows[0].incarnation.send.next);
        for _ in 0..40 {
            let row = &b.rows[0];
            if row.incarnation.recv.fin {
                break;
            }
            let next = row.incarnation.recv.next;
            let edge = row.incarnation.recv.edge;
            let kept = row.incarnation.recv_cold.early_fin;
            let kept_fin = if next <= kept && kept < edge {
                kept
            } else {
                u64::MAX
            };
            let runs_before = row.early.len;
            let window = edge - next;
            let pick = rng.below(10);
            let offset = if pick == 0 { 0 } else { rng.below(window + 40) };
            let len = rng.below(if bytes == 65536 { 400 } else { 60 }) as usize;
            let flags = if rng.below(6) == 0 {
                F_ACK | F_FIN
            } else {
                F_ACK
            };
            if pick == 1 {
                let readable = b.rows[0].recv_buffer.len;
                let _ = b.rows[0].receive_read(readable);
                let _ = drain(&mut b, 1);
                continue;
            }
            let position = next + offset;
            let s = seg_bytes(
                &A_TO_B,
                &outgoing(wire(position), sn, flags, 65535, Summary::absent()),
                &vec![7u8; len],
            );
            let _ = b.take(&A_TO_B, &s, Syns::Taken, 1);
            let row = &b.rows[0];
            let advanced = position <= next && next < position + len as u64;
            let lo = position.max(next);
            let hi = (position + len as u64).min(edge).min(kept_fin);
            if advanced || lo >= hi {
                let _ = drain(&mut b, 1);
                continue;
            }
            held += 1;
            if runs_before == row.early.rows.len() {
                evicted += 1;
            }
            if flags & F_FIN != 0 && row.incarnation.recv_cold.early_fin != kept {
                cut += 1;
            }
            assert!(
                row.early.len > 0,
                "trial {trial}: [{lo}, {hi}) taken and no run held"
            );
            let at = row.incarnation.recv_cold.early_last;
            assert!(
                at < row.early.len,
                "trial {trial}: early_last {at} past {} runs",
                row.early.len
            );
            let run = row.early.rows[at];
            assert!(
                run.start <= lo && hi <= run.end,
                "trial {trial}: run {at} [{}, {}) misses the newest segment [{lo}, {hi})",
                run.start,
                run.end
            );
            let rn = wire(row.incarnation.recv.next);
            let out = drain(&mut b, 1);
            assert!(
                !out.is_empty(),
                "trial {trial}: the newest segment draws an ACK"
            );
            let d = &out[0];
            assert_eq!(d.fields.acknowledgment, rn);
            assert!(
                d.options.sack_len > 0,
                "trial {trial}: the ACK carries SACK blocks"
            );
            let first = d.options.sack[0];
            assert_eq!(
                (first.left, first.right),
                (wire(run.start), wire(run.end)),
                "trial {trial}: the first block is the run at early_last"
            );
        }
    }
    println!("newest segments checked: {held}, with the table full: {evicted}, FIN cuts: {cut}");
    assert!(held > 1000 && evicted > 0 && cut > 0);
}
