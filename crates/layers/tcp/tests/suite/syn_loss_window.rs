//! RFC 5681 section 3.1: "if the SYN or SYN/ACK is lost, the initial
//! window used by a sender after a correctly transmitted SYN MUST be one
//! segment consisting of at most SMSS bytes." Two hosts on a wire with a
//! one-way delay; the handshake loses a SYN or a SYN,ACK, then the
//! application writes four full segments and the sender's burst before
//! any ACK of new data is counted.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::Opens;
use fictionet_layer_tcp::{
    Arenas, Config, Conn, Ends, FAR, Memory, NO_RESET, Owed, RESETS, Run, State, Syns, Tcp, layout,
    runs_for,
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

const BYTES: usize = 65_536;

fn made(seed: u32) -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: BYTES,
        send_bytes: BYTES,
        runs: runs_for(BYTES),
        early_runs: runs_for(BYTES),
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
const AB: Network = Network::V4 {
    source: A,
    destination: B,
};
const BA: Network = Network::V4 {
    source: B,
    destination: A,
};
const DELAY: u64 = 10;

/// The initial window for SMSS `mss` (RFC 5681 section 3.1, equation 1).
fn initial_window(mss: u64) -> u64 {
    if mss > 2190 {
        2 * mss
    } else if mss > 1095 {
        3 * mss
    } else {
        4 * mss
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Dir {
    AtoB,
    BtoA,
}

/// The flags of a segment and its text length.
fn shape(bytes: &[u8]) -> (u8, usize) {
    let off = (bytes[12] >> 4) as usize * 4;
    (bytes[13], bytes.len() - off)
}

const SYN: u8 = 0x02;
const ACK: u8 = 0x10;

struct World {
    a: Host,
    b: Host,
    now: u64,
    flight: Vec<(u64, Dir, Vec<u8>)>,
}

impl World {
    fn new() -> Self {
        Self {
            a: made(1000),
            b: made(900_000),
            now: 1000,
            flight: Vec::new(),
        }
    }

    /// Pulls what both hosts owe, dropping what `drop` says is lost, and
    /// delivers what is due, until nothing moves at `now`.
    fn pass(&mut self, drop: &mut dyn FnMut(Dir, u8) -> bool) {
        let mut out = vec![0u8; 70_000];
        loop {
            let mut any = false;
            let now = self.now;
            let mut i = 0;
            while i < self.flight.len() {
                if self.flight[i].0 <= now {
                    let (_, dir, bytes) = self.flight.remove(i);
                    match dir {
                        Dir::AtoB => {
                            let _ = self.b.take(&AB, &bytes, Syns::Taken, now);
                        }
                        Dir::BtoA => {
                            let _ = self.a.take(&BA, &bytes, Syns::Taken, now);
                        }
                    }
                    any = true;
                } else {
                    i += 1;
                }
            }
            while let Some((n, _)) = crate::common::pull(&mut self.a, &mut out, now) {
                if !drop(Dir::AtoB, shape(&out[..n]).0) {
                    self.flight
                        .push((now + DELAY, Dir::AtoB, out[..n].to_vec()));
                }
                any = true;
            }
            while let Some((n, _)) = crate::common::pull(&mut self.b, &mut out, now) {
                if !drop(Dir::BtoA, shape(&out[..n]).0) {
                    self.flight
                        .push((now + DELAY, Dir::BtoA, out[..n].to_vec()));
                }
                any = true;
            }
            if !any {
                return;
            }
        }
    }

    /// Runs until both rows are ESTABLISHED and nothing is in flight.
    fn handshake(&mut self, drop: &mut dyn FnMut(Dir, u8) -> bool) {
        for _ in 0..10_000 {
            self.pass(drop);
            let done = self.a.rows[0].incarnation.state == State::Established
                && self.b.rows[0].incarnation.state == State::Established
                && self.flight.is_empty();
            if done {
                return;
            }
            let wf = self.flight.iter().map(|f| f.0).min().unwrap_or(FAR);
            let w = self.a.earliest().min(self.b.earliest()).min(wf);
            assert!(w < FAR, "the handshake stalled");
            self.now = w.max(self.now + 1);
        }
        panic!("the handshake did not finish");
    }
}

fn active_open(w: &mut World) {
    w.b.rows[0]
        .open_passive(80, fictionet_layer_tcp::Bound::Any, 1)
        .unwrap();
    let ends = Ends {
        network: AB,
        local_port: 10000,
        remote_port: 80,
    };
    w.a.connect(0, ends, w.now).unwrap();
}

fn simultaneous_open(w: &mut World) {
    let ea = Ends {
        network: AB,
        local_port: 10000,
        remote_port: 20000,
    };
    let eb = Ends {
        network: BA,
        local_port: 20000,
        remote_port: 10000,
    };
    w.a.connect(0, ea, w.now).unwrap();
    w.b.connect(0, eb, w.now).unwrap();
}

/// The first segment that matches `first` going `way` is lost; nothing else.
fn lose_first(way: Dir, first: fn(u8) -> bool) -> impl FnMut(Dir, u8) -> bool {
    let mut lost = false;
    move |dir, flags| {
        if !lost && dir == way && first(flags) {
            lost = true;
            return true;
        }
        false
    }
}

fn initial_syn(flags: u8) -> bool {
    flags & (SYN | ACK) == SYN
}

fn syn_ack(flags: u8) -> bool {
    flags & (SYN | ACK) == SYN | ACK
}

/// The application on `host` writes four full segments; answers the text
/// lengths of the segments it sends before any ACK reaches it.
fn burst(host: &mut Host, now: u64) -> (u64, Vec<usize>) {
    let smss = host.rows[0].incarnation.agreed.send_mss;
    let data = vec![7u8; 4 * smss as usize];
    assert_eq!(crate::common::row_send(host, 0, &data).unwrap(), data.len());
    let mut out = vec![0u8; 70_000];
    let mut sizes = Vec::new();
    while let Some((n, _)) = crate::common::pull(host, &mut out, now) {
        let (_, len) = shape(&out[..n]);
        if len > 0 {
            sizes.push(len);
        }
    }
    (smss, sizes)
}

/// The application on `host`, Nagle as `nagle` says, makes `writes`
/// writes of 100 octets; answers the text segments sent before any ACK
/// reaches it.
fn small_writes(host: &mut Host, now: u64, writes: usize, nagle: bool) -> Vec<usize> {
    host.rows[0].set_nagle(nagle);
    let mut out = vec![0u8; 70_000];
    let mut sizes = Vec::new();
    for _ in 0..writes {
        assert_eq!(crate::common::row_send(host, 0, &[9u8; 100]).unwrap(), 100);
        while let Some((n, _)) = crate::common::pull(host, &mut out, now) {
            let (_, len) = shape(&out[..n]);
            if len > 0 {
                sizes.push(len);
            }
        }
    }
    sizes
}

fn assert_one_segment(who: &str, smss: u64, sizes: &[usize]) {
    assert_eq!(
        sizes.len(),
        1,
        "{who}: after a lost SYN or SYN,ACK the initial window is one segment; sent {sizes:?}"
    );
    assert!(
        sizes[0] as u64 <= smss,
        "{who}: the one segment is at most SMSS {smss}; sent {sizes:?}"
    );
}

/// The active side's first SYN is lost and sent again: A's initial window
/// is one segment of at most SMSS octets.
#[test]
fn lost_syn_active_side_sends_one_segment() {
    let mut w = World::new();
    active_open(&mut w);
    w.handshake(&mut lose_first(Dir::AtoB, initial_syn));
    let now = w.now;
    let (smss, sizes) = burst(&mut w.a, now);
    assert_one_segment("A", smss, &sizes);
}

/// The passive side's first SYN,ACK is lost and sent again: B's initial
/// window is one segment of at most SMSS octets.
#[test]
fn lost_syn_ack_passive_side_sends_one_segment() {
    let mut w = World::new();
    active_open(&mut w);
    w.handshake(&mut lose_first(Dir::BtoA, syn_ack));
    let now = w.now;
    let (smss, sizes) = burst(&mut w.b, now);
    assert_one_segment("B", smss, &sizes);
}

/// The passive side's SYN,ACK is lost, so the active side sends its SYN
/// again too: A's initial window is one segment.
#[test]
fn lost_syn_ack_active_side_sends_one_segment() {
    let mut w = World::new();
    active_open(&mut w);
    w.handshake(&mut lose_first(Dir::BtoA, syn_ack));
    let now = w.now;
    let (smss, sizes) = burst(&mut w.a, now);
    assert_one_segment("A", smss, &sizes);
}

/// Simultaneous open with each side's first SYN lost: both send their
/// SYN again, so each side's initial window is one segment. (With only
/// A's SYN lost, A's SYN,ACK answers B's SYN and carries A's SYN; nothing
/// is sent twice and neither side can see the loss.)
#[test]
fn lost_syns_simultaneous_open_send_one_segment() {
    let mut w = World::new();
    simultaneous_open(&mut w);
    let mut a_lost = lose_first(Dir::AtoB, initial_syn);
    let mut b_lost = lose_first(Dir::BtoA, initial_syn);
    w.handshake(&mut |dir, flags| a_lost(dir, flags) | b_lost(dir, flags));
    let now = w.now;
    let (smss, sizes) = burst(&mut w.a, now);
    assert_one_segment("A", smss, &sizes);
    let (smss, sizes) = burst(&mut w.b, now);
    assert_one_segment("B", smss, &sizes);
}

/// Control: no SYN or SYN,ACK lost. Both sides keep the full initial
/// window of equation (1), all of it sent at once.
#[test]
fn no_syn_loss_keeps_the_initial_window() {
    for side in [Dir::AtoB, Dir::BtoA] {
        let mut w = World::new();
        active_open(&mut w);
        w.handshake(&mut |_, _| false);
        let now = w.now;
        let host = match side {
            Dir::AtoB => &mut w.a,
            Dir::BtoA => &mut w.b,
        };
        assert_eq!(
            host.rows[0].incarnation.congestion.cwnd,
            initial_window(host.rows[0].incarnation.agreed.send_mss)
        );
        let (smss, sizes) = burst(host, now);
        let segments = (initial_window(smss) / smss) as usize;
        assert!(segments == 3 || segments == 4, "SMSS {smss}");
        assert_eq!(sizes, vec![smss as usize; segments], "{side:?}");
    }
}

/// Control: the active side's SYN is lost, but the passive side sent its
/// SYN,ACK once and saw the SYN once: B keeps the full initial window.
#[test]
fn lost_syn_leaves_the_passive_side_window() {
    let mut w = World::new();
    active_open(&mut w);
    w.handshake(&mut lose_first(Dir::AtoB, initial_syn));
    let now = w.now;
    let (smss, sizes) = burst(&mut w.b, now);
    let segments = (initial_window(smss) / smss) as usize;
    assert_eq!(sizes, vec![smss as usize; segments]);
}

/// Writes smaller than SMSS with Nagle on: the first goes, the rest wait
/// for its ACK, so the octet limit gives one segment.
#[test]
fn lost_syn_small_writes_with_nagle_send_one_segment() {
    let mut w = World::new();
    active_open(&mut w);
    w.handshake(&mut lose_first(Dir::AtoB, initial_syn));
    let now = w.now;
    let smss = w.a.rows[0].incarnation.agreed.send_mss;
    let sizes = small_writes(&mut w.a, now, 4, true);
    assert_one_segment("A", smss, &sizes);
}

/// The one-segment limit for writes smaller than SMSS. With cwnd at one
/// SMSS, Nagle off, each 100-octet write fits the octet limit, so the
/// count of segments sent before the first ACK of new data gives the
/// one-segment limit.
#[test]
fn lost_syn_small_writes_send_one_segment() {
    let mut w = World::new();
    active_open(&mut w);
    w.handshake(&mut lose_first(Dir::AtoB, initial_syn));
    let now = w.now;
    let smss = w.a.rows[0].incarnation.agreed.send_mss;
    let sizes = small_writes(&mut w.a, now, 4, false);
    assert_one_segment("A", smss, &sizes);
}

/// As [`lost_syn_small_writes_send_one_segment`], on the passive side after
/// its SYN,ACK was lost.
#[test]
fn lost_syn_ack_small_writes_send_one_segment() {
    let mut w = World::new();
    active_open(&mut w);
    w.handshake(&mut lose_first(Dir::BtoA, syn_ack));
    let now = w.now;
    let smss = w.b.rows[0].incarnation.agreed.send_mss;
    let sizes = small_writes(&mut w.b, now, 4, false);
    assert_one_segment("B", smss, &sizes);
}

/// A Packet Too Big after a lost SYN: the path MSS falls while SND.UNA =
/// ISS + 1, and the initial window is still one segment (RFC 5681 section
/// 3.1). A sends one small segment, the path then shrinks to 576, and the
/// application writes more: nothing new goes before an ACK of new data.
#[test]
fn lost_syn_then_packet_too_big_keeps_one_segment() {
    let mut w = World::new();
    active_open(&mut w);
    w.handshake(&mut lose_first(Dir::AtoB, initial_syn));
    let now = w.now;
    let mut out = vec![0u8; 70_000];
    assert_eq!(
        crate::common::row_send(&mut w.a, 0, &[9u8; 100]).unwrap(),
        100
    );
    let (n, _) = crate::common::pull(&mut w.a, &mut out, now).expect("the first segment");
    assert_eq!(shape(&out[..n]).1, 100);
    let seq = u32::from_be_bytes([out[4], out[5], out[6], out[7]]);
    let m = 576u16.to_be_bytes();
    let too_big = fictionet_interface_datagrams::IcmpMessage {
        kind: 3,
        code: 4,
        rest: [0, 0, m[0], m[1]],
    };
    let _ = crate::common::icmp_error(&mut w.a, 0, too_big, seq);
    assert_eq!(w.a.rows[0].incarnation.congestion.mss, 536);
    let r = &w.a.rows[0].incarnation.congestion;
    assert!(
        r.cwnd <= r.mss,
        "the lost SYN's one-segment window follows the new SMSS: cwnd {} mss {}",
        r.cwnd,
        r.mss
    );
    let data = vec![7u8; 4000];
    assert_eq!(
        crate::common::row_send(&mut w.a, 0, &data).unwrap(),
        data.len()
    );
    let mut sizes = Vec::new();
    while let Some((n, _)) = crate::common::pull(&mut w.a, &mut out, now) {
        let (_, len) = shape(&out[..n]);
        if len > 0 {
            sizes.push(len);
        }
    }
    let c = w.a.rows[0].incarnation.congestion;
    assert!(
        sizes.is_empty(),
        "after a lost SYN the initial window is one segment, already sent; then sent {sizes:?} (cwnd {} mss {})",
        c.cwnd,
        c.mss
    );
}

/// After a lost SYN the initial window is one segment (RFC 5681 section
/// 3.1). When IP refuses the first segment as larger than the path to the
/// destination (a path MTU IP learned from another connection's Packet
/// Too Big, RFC 1191 section 6.4), the SMSS drops to the path's and the
/// window stays one segment of the new SMSS, as it does when the
/// connection's own Packet Too Big lowers it.
#[test]
fn lost_syn_then_path_refusal_sends_one_segment() {
    let mut w = World::new();
    active_open(&mut w);
    w.handshake(&mut lose_first(Dir::AtoB, initial_syn));
    let now = w.now;
    let smss = w.a.rows[0].incarnation.agreed.send_mss;
    let data = vec![7u8; 4 * smss as usize];
    assert_eq!(
        crate::common::row_send(&mut w.a, 0, &data).unwrap(),
        data.len()
    );
    let (len, _) = crate::common::prepare(&mut w.a, now).unwrap();
    assert!(len as u64 > 576 - 20, "the first segment is {len} octets");
    w.a.too_large_chosen(now, crate::icmp::Limit::PathMtu(576));
    let smss = w.a.rows[0].incarnation.agreed.send_mss;
    assert!(smss <= 536, "SMSS {smss} after the refusal");
    let mut out = vec![0u8; 70_000];
    let mut sizes = Vec::new();
    while let Some((n, _)) = crate::common::pull(&mut w.a, &mut out, now) {
        let (_, len) = shape(&out[..n]);
        if len > 0 {
            sizes.push(len);
        }
    }
    assert_one_segment("A", smss, &sizes);
}

/// As [`lost_syn_then_path_refusal_sends_one_segment`] with no SYN lost:
/// after the refusal the first flight stays within the initial window of
/// the new SMSS (RFC 5681 section 3.1, equation 1: 4 * 536 = 2144 octets).
#[test]
fn path_refusal_keeps_the_initial_window_of_the_new_smss() {
    let mut w = World::new();
    active_open(&mut w);
    w.handshake(&mut |_, _| false);
    let now = w.now;
    let smss = w.a.rows[0].incarnation.agreed.send_mss;
    let data = vec![7u8; 8 * smss as usize];
    assert_eq!(
        crate::common::row_send(&mut w.a, 0, &data).unwrap(),
        data.len()
    );
    let (len, _) = crate::common::prepare(&mut w.a, now).unwrap();
    assert!(len as u64 > 576 - 20, "the first segment is {len} octets");
    w.a.too_large_chosen(now, crate::icmp::Limit::PathMtu(576));
    let smss = w.a.rows[0].incarnation.agreed.send_mss;
    let mut out = vec![0u8; 70_000];
    let mut sizes = Vec::new();
    while let Some((n, _)) = crate::common::pull(&mut w.a, &mut out, now) {
        let (_, len) = shape(&out[..n]);
        if len > 0 {
            sizes.push(len);
        }
    }
    let sent: u64 = sizes.iter().map(|&n| n as u64).sum();
    assert!(
        sent <= initial_window(smss),
        "{sent} octets in the first flight for SMSS {smss}: {sizes:?}"
    );
}

/// The host on the `way` side sends 40 segments' worth of text and the other
/// host acknowledges it. Answers the segments outstanding on the wire before
/// the first ACK of text and after each of the first `acks` of them.
fn outstanding_after_each_ack(w: &mut World, way: Dir, acks: usize) -> Vec<u32> {
    let mut now = w.now;
    let (from, to, there, back) = match way {
        Dir::AtoB => (&mut w.a, &mut w.b, &AB, &BA),
        Dir::BtoA => (&mut w.b, &mut w.a, &BA, &AB),
    };
    let word = |p: &[u8], at: usize| u32::from_be_bytes([p[at], p[at + 1], p[at + 2], p[at + 3]]);
    let mut out = vec![0u8; 70_000];
    crate::common::row_send(from, 0, &vec![7u8; 58_400]).unwrap();
    let (mut end, mut full) = (0, 0);
    let mut acked = None;
    let mut counts = Vec::new();
    let mut on_the_way = std::collections::VecDeque::new();
    loop {
        while let Some((n, _)) = crate::common::pull(from, &mut out, now) {
            let len = shape(&out[..n]).1 as u32;
            assert!(len > 0, "only text goes");
            full = full.max(len);
            acked.get_or_insert_with(|| word(&out, 4));
            end = word(&out, 4).wrapping_add(len);
            on_the_way.push_back(out[..n].to_vec());
        }
        let una = acked.expect("the first text went");
        counts.push(end.wrapping_sub(una).div_ceil(full));
        if counts.len() > acks {
            return counts;
        }
        // The peer takes one segment at a time until it answers; when it has
        // them all and owes nothing yet, its delayed ACK comes.
        now += DELAY;
        let n = loop {
            if let Some((n, _)) = crate::common::pull(to, &mut out, now) {
                break n;
            }
            if let Some(bytes) = on_the_way.pop_front() {
                let _ = to.take(there, &bytes, Syns::Taken, now);
            } else {
                now = to.earliest();
                assert!(now < FAR, "no ACK comes: {counts:?}");
            }
        };
        assert!(word(&out, 8) != una, "an ACK of new text");
        acked = Some(word(&out, 8));
        now += DELAY;
        let _ = from.take(back, &out[..n], Syns::Taken, now);
    }
}

/// RFC 5681 section 3.1: "The initial value of ssthresh SHOULD be set
/// arbitrarily high". A lost SYN or SYN,ACK makes the initial window one
/// segment and says nothing of ssthresh, so the connection still opens in
/// slow start: cwnd grows by one segment with every ACK of new data, and one
/// more segment is outstanding after each. Linux puts ssthresh back when the
/// connection opens (`tcp_init_metrics`).
#[test]
fn after_a_lost_syn_or_syn_ack_the_connection_opens_in_slow_start() {
    let check = |who: &str, w: &mut World, way: Dir, first: u32| {
        let counts = outstanding_after_each_ack(w, way, 10);
        let slow_start: Vec<u32> = (first..=first + 10).collect();
        assert_eq!(counts, slow_start, "{who}: segments outstanding");
    };
    for way in [Dir::AtoB, Dir::BtoA] {
        let mut w = World::new();
        active_open(&mut w);
        w.handshake(&mut lose_first(Dir::BtoA, syn_ack));
        check(&format!("SYN,ACK lost, {way:?}"), &mut w, way, 1);

        let mut w = World::new();
        simultaneous_open(&mut w);
        let mut a_lost = lose_first(Dir::AtoB, initial_syn);
        let mut b_lost = lose_first(Dir::BtoA, initial_syn);
        w.handshake(&mut |dir, flags| a_lost(dir, flags) | b_lost(dir, flags));
        check(&format!("both SYNs lost, {way:?}"), &mut w, way, 1);
    }
    let mut w = World::new();
    active_open(&mut w);
    w.handshake(&mut lose_first(Dir::AtoB, initial_syn));
    check("SYN lost, the active side", &mut w, Dir::AtoB, 1);
}
