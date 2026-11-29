//! Out-of-order text held in at most `Config::early_runs` runs (smoltcp's
//! assembler shape, `ASSEMBLER_MAX_SEGMENT_COUNT`): a segment that would
//! open a run past the cap is not held and never selectively acknowledged,
//! nothing held is evicted for it, and the sender's retransmission fills
//! the hole.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_layer_tcp::{
    Arenas, Bound, Config, Conn, EARLY_RUNS, Ends, Memory, NO_RESET, Owed, RESETS, Run, Sack,
    State, Syns, Tcp, layout, runs_for, wire,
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

fn made(bytes: usize, early_runs: usize, seed: u32) -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs: runs_for(bytes),
        early_runs,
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
const F_ACK: u8 = 0x10;
const F_FIN: u8 = 0x01;

fn settle(a: &mut Host, b: &mut Host, now: u64) {
    let mut out = vec![0u8; 70000];
    for _ in 0..10_000 {
        let mut moved = false;
        while let Some(w) = a.pull(&mut out, now) {
            let _ = b.take(&A_TO_B, &out[..w.0], Syns::Taken, now);
            moved = true;
        }
        while let Some(w) = b.pull(&mut out, now) {
            let _ = a.take(&B_TO_A, &out[..w.0], Syns::Taken, now);
            moved = true;
        }
        if !moved {
            return;
        }
    }
}

/// A (active, port 10000) and B (passive, port 80, `early_runs` held runs
/// at most), 64 KiB buffers, no Timestamps, established at `now`.
fn pair(early_runs: usize, now: u64) -> (Host, Host) {
    let mut a = made(65536, EARLY_RUNS, 1000);
    let mut b = made(65536, early_runs, 900_000);
    b.listen(0, 80, Bound::Any).unwrap();
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, now).unwrap();
    a.rows[0].set_timestamps(false);
    b.rows[0].set_timestamps(false);
    settle(&mut a, &mut b, now);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    assert_eq!(b.rows[0].incarnation.agreed.sack, Sack::On);
    (a, b)
}

/// The octet A's stream holds at offset `k`.
fn octet(k: u32) -> u8 {
    (k % 251) as u8
}

/// A segment from A to B with the stream's octets `offset..offset + len`
/// past B's RCV.NXT at the pair's start (`next`), acknowledging `ack`.
fn text(next: u32, ack: u32, offset: u32, len: u32, flags: u8) -> Vec<u8> {
    let payload: Vec<u8> = (offset..offset + len).map(octet).collect();
    let out = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: next.wrapping_add(offset),
        acknowledgment: ack,
        flags,
        window: 65535,
        urgent: 0,
        options: Summary::absent(),
    };
    let header = segment::encode(&A_TO_B, &out, &payload).expect("fits");
    let mut v = header.bytes[..header.len as usize].to_vec();
    v.extend_from_slice(&payload);
    v
}

/// The SACK blocks of a segment B sent.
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

/// B takes `seg` at `now`; answers the SACK blocks of every segment B
/// sends after it.
fn deliver(b: &mut Host, seg: &[u8], now: u64) -> Vec<Vec<(u32, u32)>> {
    let _ = b.take(&A_TO_B, seg, Syns::Taken, now);
    let mut out = vec![0u8; 70000];
    let mut got = Vec::new();
    while let Some((n, _)) = b.pull(&mut out, now) {
        got.push(sack_blocks(&out[..n]));
    }
    got
}

/// The runs B holds, as offsets past `next`.
fn held(b: &Host, next: u64) -> Vec<(u64, u64)> {
    let early = &b.rows[0].early;
    early.rows[..early.len]
        .iter()
        .map(|r| (r.start - next, r.end - next))
        .collect()
}

/// With the cap reached, a segment that would open one more run is not
/// held and not selectively acknowledged, and the runs held stay as they
/// were (no reneging, RFC 2018 section 8). A segment that joins a held run
/// is still taken. Once RCV.NXT passes the held runs, the sender's
/// retransmission of the refused segment is held, and the stream is whole.
#[test]
fn a_segment_past_the_run_cap_is_not_held_and_nothing_is_evicted() {
    let (_a, mut b) = pair(4, 1_000);
    let next = b.rows[0].incarnation.recv.next;
    let n = wire(next);
    let ack = wire(b.rows[0].incarnation.send.next);
    // Runs at 100..200, 300..400, 500..600, 700..800: the cap of 4.
    for k in 0..4 {
        deliver(&mut b, &text(n, ack, 100 + 200 * k, 100, F_ACK), 1_001);
    }
    let four = vec![(100, 200), (300, 400), (500, 600), (700, 800)];
    assert_eq!(held(&b, next), four);
    // 900..1000 would open a fifth run: not held, not reported.
    let acks = deliver(&mut b, &text(n, ack, 900, 100, F_ACK), 1_002);
    assert_eq!(held(&b, next), four, "nothing held is evicted");
    assert!(!acks.is_empty(), "the segment is answered at once");
    for blocks in &acks {
        assert!(
            !blocks.contains(&(n.wrapping_add(900), n.wrapping_add(1000))),
            "the refused segment is never selectively acknowledged: {blocks:?}"
        );
        assert!(!blocks.is_empty());
    }
    // 800..850 joins the fourth run, so it is taken with the table full.
    deliver(&mut b, &text(n, ack, 800, 50, F_ACK), 1_003);
    assert_eq!(
        held(&b, next),
        vec![(100, 200), (300, 400), (500, 600), (700, 850)]
    );
    // The holes fill; RCV.NXT reaches 850.
    for k in 0..4 {
        deliver(&mut b, &text(n, ack, 200 * k, 100, F_ACK), 1_004);
    }
    assert_eq!(b.rows[0].incarnation.recv.next, next + 850);
    assert_eq!(b.rows[0].early.len, 0);
    // The sender sends 900..1000 again: held now, and reported.
    let acks = deliver(&mut b, &text(n, ack, 900, 100, F_ACK), 1_005);
    assert_eq!(held(&b, next), vec![(900, 1000)]);
    assert_eq!(
        acks.last().unwrap().first(),
        Some(&(n.wrapping_add(900), n.wrapping_add(1000)))
    );
    deliver(&mut b, &text(n, ack, 850, 50, F_ACK), 1_006);
    assert_eq!(b.rows[0].receive_queue(), 1000);
    let (x, y) = b.rows[0].readable();
    let got: Vec<u8> = x.iter().chain(y).copied().collect();
    let want: Vec<u8> = (0..1000).map(octet).collect();
    assert_eq!(got, want, "the stream is whole and in order");
}

/// A FIN past the cap is no different: a segment with text and FIN that
/// would open a run past the cap is not held, and no FIN is kept for it.
#[test]
fn a_fin_past_the_run_cap_is_not_kept() {
    let (_a, mut b) = pair(2, 1_000);
    let next = b.rows[0].incarnation.recv.next;
    let n = wire(next);
    let ack = wire(b.rows[0].incarnation.send.next);
    deliver(&mut b, &text(n, ack, 100, 100, F_ACK), 1_001);
    deliver(&mut b, &text(n, ack, 300, 100, F_ACK), 1_001);
    deliver(&mut b, &text(n, ack, 500, 100, F_ACK | F_FIN), 1_002);
    assert_eq!(held(&b, next), vec![(100, 200), (300, 400)]);
    assert_eq!(
        b.rows[0].incarnation.recv_cold.early_fin,
        fictionet_layer_tcp::FAR
    );
}

/// End to end: B holds at most 4 runs. Once A's window has grown, every
/// other segment A sends for the first time, from the 40th to the 80th,
/// is lost on the way, so more holes open than B holds runs and B refuses
/// segments. A's recovery and
/// retransmission timer resend what B did not hold, and B's stream ends
/// whole and in order.
#[test]
fn the_senders_retransmissions_fill_what_the_cap_refused() {
    let (mut a, mut b) = pair(4, 1_000);
    let total = 200_000u32;
    let data: Vec<u8> = (0..total).map(octet).collect();
    let mut sent = 0usize;
    let mut first_sends = std::collections::BTreeSet::new();
    let mut refused = 0;
    let mut got = Vec::new();
    let mut out = vec![0u8; 70000];
    let mut now = 1_000;
    for _ in 0..20_000 {
        if sent < data.len() {
            sent += a.rows[0].send(&data[sent..]).unwrap();
        }
        let mut moved = true;
        while moved {
            moved = false;
            while let Some((n, _)) = a.pull(&mut out, now) {
                moved = true;
                let seg = &out[..n];
                let seq = u32::from_be_bytes([seg[4], seg[5], seg[6], seg[7]]);
                let len = n - usize::from(seg[12] >> 4) * 4;
                if len > 0 && first_sends.insert(seq) {
                    let k = first_sends.len();
                    if (40..=80).contains(&k) && k % 2 == 0 {
                        continue;
                    }
                }
                let next = b.rows[0].incarnation.recv.next;
                let at = next + u64::from(seq.wrapping_sub(wire(next)));
                let _ = b.take(&A_TO_B, seg, Syns::Taken, now);
                let early = &b.rows[0].early;
                let kept = early.rows[..early.len]
                    .iter()
                    .any(|r| r.start <= at && at < r.end);
                if len > 0 && at > next && at < next + 65536 && !kept {
                    assert_eq!(early.len, 4, "a segment is refused only at the cap");
                    refused += 1;
                }
            }
            while let Some((n, _)) = b.pull(&mut out, now) {
                moved = true;
                let _ = a.take(&B_TO_A, &out[..n], Syns::Taken, now);
            }
        }
        let (x, y) = b.rows[0].readable();
        let read = x.len() + y.len();
        got.extend_from_slice(x);
        got.extend_from_slice(y);
        b.rows[0].consume(read);
        if got.len() == data.len() {
            break;
        }
        now += 10;
        a.tick(now);
        b.tick(now);
    }
    assert!(refused > 0, "B refused segments past its cap");
    assert_eq!(got.len(), data.len(), "every octet arrives");
    assert!(got == data, "the stream is whole and in order");
}

/// B sends one octet at `now`; answers the SACK blocks it carries.
fn sack_on_next_segment(b: &mut Host, now: u64) -> Vec<(u32, u32)> {
    b.rows[0].send(b"x").unwrap();
    let mut out = vec![0u8; 70000];
    let (n, _) = b.pull(&mut out, now).expect("B sends its octet");
    let blocks = sack_blocks(&out[..n]);
    while b.pull(&mut out, now).is_some() {}
    blocks
}

/// Held runs are dropped once no segment is heard for 6 RTOs (lwIP's
/// TCP_OOSEQ_TIMEOUT, `tcp_slowtmr`: "dropping OOSEQ queued data" when
/// `tcp_ticks - pcb->tmr >= pcb->rto * TCP_OOSEQ_TIMEOUT`, `tmr` the time
/// of the last segment), with a FIN kept after them.
#[test]
fn held_runs_are_dropped_after_six_rtos_with_nothing_heard() {
    let (_a, mut b) = pair(EARLY_RUNS, 1_000);
    let next = b.rows[0].incarnation.recv.next;
    let n = wire(next);
    let ack = wire(b.rows[0].incarnation.send.next);
    let rto = b.rows[0].rto_ms();
    deliver(&mut b, &text(n, ack, 100, 100, F_ACK), 2_000);
    deliver(&mut b, &text(n, ack, 300, 100, F_ACK | F_FIN), 2_000);
    assert_eq!(held(&b, next), vec![(100, 200), (300, 400)]);
    assert_eq!(b.rows[0].incarnation.recv_cold.early_fin, next + 400);
    b.tick(2_000 + 6 * rto - 1);
    assert_eq!(held(&b, next), vec![(100, 200), (300, 400)], "still held");
    b.tick(2_000 + 6 * rto);
    assert_eq!(held(&b, next), vec![], "dropped after 6 RTOs");
    assert_eq!(
        b.rows[0].incarnation.recv_cold.early_fin,
        fictionet_layer_tcp::FAR,
        "the kept FIN goes with its text"
    );
    assert_eq!(b.rows[0].incarnation.recv.next, next);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
}

/// Every segment heard while runs are held starts the 6 RTOs again, as
/// lwIP's `pcb->tmr` is set on each segment taken.
#[test]
fn a_segment_heard_starts_the_held_wait_again() {
    let (_a, mut b) = pair(EARLY_RUNS, 1_000);
    let next = b.rows[0].incarnation.recv.next;
    let n = wire(next);
    let ack = wire(b.rows[0].incarnation.send.next);
    let rto = b.rows[0].rto_ms();
    deliver(&mut b, &text(n, ack, 100, 100, F_ACK), 2_000);
    let later = 2_000 + 5 * rto;
    b.tick(later);
    deliver(&mut b, &text(n, ack, 300, 100, F_ACK), later);
    b.tick(2_000 + 6 * rto);
    assert_eq!(held(&b, next), vec![(100, 200), (300, 400)]);
    b.tick(later + 6 * rto - 1);
    assert_eq!(held(&b, next), vec![(100, 200), (300, 400)]);
    b.tick(later + 6 * rto);
    assert_eq!(held(&b, next), vec![]);
}

/// Once the held runs are dropped, B's segments carry no SACK blocks for
/// them; the text sent again is held and reported anew, and the stream
/// arrives whole.
#[test]
fn sack_blocks_stop_once_held_runs_are_dropped() {
    let (_a, mut b) = pair(EARLY_RUNS, 1_000);
    let next = b.rows[0].incarnation.recv.next;
    let n = wire(next);
    let ack = wire(b.rows[0].incarnation.send.next);
    let rto = b.rows[0].rto_ms();
    deliver(&mut b, &text(n, ack, 100, 100, F_ACK), 2_000);
    deliver(&mut b, &text(n, ack, 300, 100, F_ACK), 2_000);
    let before = sack_on_next_segment(&mut b, 2_001);
    assert!(before.contains(&(n.wrapping_add(300), n.wrapping_add(400))));
    assert!(before.contains(&(n.wrapping_add(100), n.wrapping_add(200))));
    b.tick(2_001 + 6 * rto);
    assert_eq!(b.rows[0].early.len, 0);
    let after = sack_on_next_segment(&mut b, 2_002 + 6 * rto);
    assert_eq!(after, vec![], "no SACK block for the dropped runs");
    let now = 2_003 + 6 * rto;
    let acks = deliver(&mut b, &text(n, ack, 300, 100, F_ACK), now);
    assert_eq!(
        acks.last().unwrap(),
        &vec![(n.wrapping_add(300), n.wrapping_add(400))],
        "only the run held again is reported"
    );
    deliver(&mut b, &text(n, ack, 0, 300, F_ACK), now);
    assert_eq!(b.rows[0].receive_queue(), 400);
    let (x, y) = b.rows[0].readable();
    let got: Vec<u8> = x.iter().chain(y).copied().collect();
    let want: Vec<u8> = (0..400).map(octet).collect();
    assert_eq!(got, want);
}

/// Nanoseconds per one-octet segment past every held run, at a receiver
/// whose table of `cap` runs is full (each refused), the best of three
/// passes of 4000.
fn refused_cost(cap: usize) -> f64 {
    let mut best = f64::MAX;
    for _ in 0..3 {
        let (_a, mut b) = pair(cap, 1_000);
        let n = wire(b.rows[0].incarnation.recv.next);
        let ack = wire(b.rows[0].incarnation.send.next);
        let mut out = vec![0u8; 70000];
        for k in 0..cap as u32 {
            let _ = b.take(
                &A_TO_B,
                &text(n, ack, 4 + 4 * k, 1, F_ACK),
                Syns::Taken,
                1_001,
            );
            while b.pull(&mut out, 1_001).is_some() {}
        }
        assert_eq!(b.rows[0].early.len, cap);
        let top = 4 + 4 * cap as u32;
        let measured: Vec<Vec<u8>> = (0..4_000)
            .map(|k| text(n, ack, top + 2 + 2 * (k % 4_000), 1, F_ACK))
            .collect();
        let t = std::time::Instant::now();
        for s in &measured {
            let _ = b.take(&A_TO_B, s, Syns::Taken, 1_002);
            while b.pull(&mut out, 1_002).is_some() {}
        }
        best = best.min(t.elapsed().as_nanos() as f64 / measured.len() as f64);
    }
    best
}

/// A segment's cost grows slowly with the cap, not in step with it: the
/// runs the SACK blocks of its answer report are found by halving, and
/// merging stops at the first run apart, so a full table of the default
/// 256 runs costs little more per segment than one of 8 (the scan for
/// the segment's place is the one walk left, a compare per run).
#[test]
fn a_segment_against_a_full_table_costs_little_more_at_a_larger_cap() {
    let small = refused_cost(8);
    let large = refused_cost(EARLY_RUNS);
    assert!(
        large < 3.0 * small,
        "a segment past {EARLY_RUNS} held runs costs {large:.0} ns, past 8 runs {small:.0} ns: \
         {:.1} times as much",
        large / small
    );
}
