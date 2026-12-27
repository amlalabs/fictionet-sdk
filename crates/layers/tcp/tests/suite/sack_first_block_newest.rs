//! The first SACK block and the newest segment (RFC 2018 sections 4 and 8,
//! `sackTrigger`): an out-of-order segment wholly past a kept FIN names no octets, and the
//! ACK it draws reports the old run first; a segment at the kept FIN, one straddling it, and one
//! against a full run table, which is not held and leaves the kept FIN in place; and, over
//! random arrivals with full tables and FIN cuts, the run at `early_last` holds every octet of
//! the newest segment at or past RCV.NXT that was held, and a segment the full table refused
//! changes no run and is not reported (`RowMatchesInc.early_last_newest`).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::Opens;
use crate::common::row_receive;
use fictionet_layer_tcp::{
    Arenas, Bound, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, Run, State, Syns, Tcp,
    layout, runs_for, wire,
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

fn made(connections: usize, bytes: usize, seed: u32) -> Host {
    let config = Config {
        connections,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs: runs_for(bytes),
        early_runs: runs_for(bytes),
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
        while let Some(w) = crate::common::pull(a, &mut out, now) {
            let _ = b.take(&A_TO_B, &out[..w.0], Syns::Taken, now);
            moved = true;
            count += 1;
        }
        while let Some(w) = crate::common::pull(b, &mut out, now) {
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

fn drain(b: &mut Host, now: u64) -> Vec<segment::Decoded> {
    let mut out = vec![0u8; 70000];
    let mut got = Vec::new();
    while let Some((n, net)) = crate::common::pull(b, &mut out, now) {
        got.push(segment::decode(&net, &out[..n]).expect("B's own segment decodes"));
    }
    got
}

const F_FIN: u8 = 0x01;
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

// `sackTrigger` leaves out octets at or past a FIN kept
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

/// A segment above a gap whose ACK fails the fifth
/// check (RFC 9293 3.10.7.4; RFC 5961 5.2: outside [SND.UNA - MAX.SND.WND,
/// SND.NXT]) is discarded and an ACK sent back. Its data is not received, so
/// no SACK block reports it, and the first block stays the run of the last
/// segment taken. The same segment with a good ACK merges with that run, and
/// the merged run is the first block; a duplicate inside it keeps it first
/// (RFC 2018 4).
#[test]
fn sack_first_block_after_a_segment_dropped_for_its_ack() {
    let (_a, mut b) = pair_at(false, 1);
    let rn = wire(b.rows[0].incarnation.recv.next);
    let sn = wire(b.rows[0].incarnation.send.next);
    assert_eq!(first_block_after(&mut b, rn, sn, 10, 5, 1), (10, 15));
    let held: Vec<Run> = b.rows[0].early.rows[..b.rows[0].early.len].to_vec();
    // ACK of octets never sent: past SND.NXT.
    let bad = seg_bytes(
        &A_TO_B,
        &outgoing(
            rn.wrapping_add(15),
            sn.wrapping_add(1000),
            F_ACK,
            65535,
            Summary::absent(),
        ),
        &[4u8; 5],
    );
    let _ = b.take(&A_TO_B, &bad, Syns::Taken, 1);
    assert_eq!(
        &b.rows[0].early.rows[..b.rows[0].early.len],
        &held[..],
        "the segment is not held"
    );
    let out = drain(&mut b, 1);
    assert!(!out.is_empty(), "an ACK is sent back");
    let d = &out[0];
    assert_eq!(d.fields.acknowledgment, rn);
    let blocks = &d.options.sack[..d.options.sack_len as usize];
    assert_eq!(
        (
            blocks[0].left.wrapping_sub(rn),
            blocks[0].right.wrapping_sub(rn)
        ),
        (10, 15),
        "the first block is the last run taken"
    );
    let dropped = rn.wrapping_add(15);
    assert!(
        blocks
            .iter()
            .all(|k| dropped.wrapping_sub(k.left) >= k.right.wrapping_sub(k.left)),
        "the discarded segment is not reported"
    );
    assert_eq!(
        first_block_after(&mut b, rn, sn, 15, 5, 1),
        (10, 20),
        "taken, it merges and is first"
    );
    assert_eq!(
        first_block_after(&mut b, rn, sn, 12, 2, 1),
        (10, 20),
        "a duplicate keeps its run first"
    );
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
fn sack_segment_against_a_full_table_keeps_the_fin() {
    // A FIN kept at +1005; then one-octet runs below it fill the run table. One more is not
    // held: nothing held is dropped, the FIN stays kept, and the segment is not reported. A
    // segment past the kept FIN holds nothing, and the first block is the latest run held.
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
    let full: Vec<Run> = b.rows[0].early.rows[..cap].to_vec();
    let _ = b.take(&A_TO_B, &s, Syns::Taken, 1);
    let out = drain(&mut b, 1);
    assert_eq!(
        &b.rows[0].early.rows[..b.rows[0].early.len],
        &full[..],
        "nothing held is dropped"
    );
    assert_eq!(
        b.rows[0].incarnation.recv_cold.early_fin - b.rows[0].incarnation.recv.next,
        1005,
        "the FIN stays kept"
    );
    let refused = rn.wrapping_add(off);
    for d in &out {
        for k in &d.options.sack[..d.options.sack_len as usize] {
            assert!(
                !(k.left <= refused && refused < k.right),
                "the segment not held is not reported"
            );
        }
    }
    let first = first_block_after(&mut b, rn, sn, 2000, 5, 1);
    assert_eq!(first, (off - 2, off - 1), "the latest run held");
}

// The row clause: after every arrival, when
// the newest segment did not advance RCV.NXT, the run at `early_last` holds every octet of the
// restated trigger (in the window, at or past RCV.NXT, before a FIN kept before the arrival), and
// the first SACK block of the ACK it draws is that run. Random segments, FINs and reads against
// run tables of three, four and 62 places, so full tables refuse segments and `hold_fin` cuts.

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
    let mut refused = 0u32;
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
            let rows_before: Vec<Run> = row.early.rows[..row.early.len].to_vec();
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
                let _ = row_receive(&mut b, 0, readable);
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
            if flags & F_FIN != 0 && row.incarnation.recv_cold.early_fin != kept {
                cut += 1;
            }
            let holds = row.early.rows[..row.early.len]
                .iter()
                .any(|r| r.start <= lo && hi <= r.end);
            if !holds {
                // Refused: the table was full and the segment touched no run.
                assert_eq!(
                    runs_before,
                    row.early.rows.len(),
                    "trial {trial}: [{lo}, {hi}) not held with a place free"
                );
                assert!(
                    rows_before.iter().all(|r| hi < r.start || r.end < lo),
                    "trial {trial}: [{lo}, {hi}) touches a held run and was not held"
                );
                if flags & F_FIN == 0 {
                    assert_eq!(
                        &row.early.rows[..row.early.len],
                        &rows_before[..],
                        "trial {trial}: nothing held is dropped"
                    );
                }
                let out = drain(&mut b, 1);
                for d in &out {
                    for k in &d.options.sack[..d.options.sack_len as usize] {
                        assert!(
                            !(k.left <= wire(lo) && wire(lo) < k.right),
                            "trial {trial}: the refused segment is reported"
                        );
                    }
                }
                refused += 1;
                continue;
            }
            held += 1;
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
    println!(
        "newest segments checked: {held}, refused by a full table: {refused}, FIN cuts: {cut}"
    );
    assert!(held > 1000 && refused > 0 && cut > 0);
}
