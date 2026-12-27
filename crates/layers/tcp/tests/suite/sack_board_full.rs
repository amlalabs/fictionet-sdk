//! Loss detection from a full SACK scoreboard, with ACKs written by hand
//! and sent to a real sender.
//!
//! The scoreboard holds as many runs as its storage has places; a block
//! that would open one more is not recorded. RFC 6675 section 4, `IsLost`:
//! a position is lost when "`DupThresh` discontiguous `SACKed` sequences
//! have arrived above" it, or more than (`DupThresh` - 1) * SMSS octets
//! above it were `SACKed`. A block the board did not record can later be
//! joined on both sides by blocks it did, so the board keeps a gap the
//! receiver never reported. Such a gap must not count as one between
//! discontiguous sequences: losing information may make the sender slower
//! to declare loss, never quicker (RFC 6675 section 5, the entry to loss
//! recovery).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::FireTimers;
use crate::common::Opens;
use fictionet_layer_tcp::{
    ACK, Algorithm, Arenas, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, Recovery, Repair,
    Run, Runs, Sack, State, Syns, Tcp, layout, runs_for, wire,
};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, SackBlock, Summary};

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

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

/// The places of the sender's scoreboard.
const PLACES: usize = 4;

fn host(bytes: usize, runs: usize, seed: u32) -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: bytes,
        send_bytes: bytes,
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
    let mut key = [0u8; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(
        &config,
        Arenas {
            rows,
            owed: vec![NO_RESET; need.owed],
        },
        key,
    )
    .expect("arenas fit")
}

fn text_of(p: &[u8]) -> usize {
    p.len() - usize::from(p[12] >> 4) * 4
}

/// A sender A, its scoreboard of [`PLACES`] places, with an established
/// connection to B. B is used only for the handshake: every later segment
/// of A is lost, and B's ACKs are written by hand.
struct Link {
    a: Host,
    out: Vec<u8>,
    now: u64,
}

impl Link {
    fn open() -> Self {
        let bytes = 1 << 20;
        let mut a = host(bytes, PLACES, 31);
        let mut b = host(bytes, runs_for(bytes), 47);
        b.rows[0]
            .open_passive(80, fictionet_layer_tcp::Bound::Any, 1)
            .unwrap();
        b.rows[0].set_timestamps(false);
        b.rows[0].set_congestion_control(Algorithm::Reno);
        let ends = Ends {
            network: AB,
            local_port: 10000,
            remote_port: 80,
        };
        a.connect(0, ends, 1).unwrap();
        a.rows[0].set_timestamps(false);
        a.rows[0].set_congestion_control(Algorithm::Reno);
        let mut out = vec![0u8; 70000];
        let mut now = 1;
        while a.rows[0].incarnation.state != State::Established
            || b.rows[0].incarnation.state != State::Established
        {
            a.fire_timers(now);
            b.fire_timers(now);
            while let Some((n, _)) = crate::common::pull(&mut a, &mut out, now) {
                b.take(&AB, &out[..n], Syns::Taken, now);
            }
            while let Some((n, _)) = crate::common::pull(&mut b, &mut out, now) {
                a.take(&BA, &out[..n], Syns::Taken, now);
            }
            now += 1;
            assert!(now < 100, "handshake");
        }
        assert_eq!(a.rows[0].incarnation.agreed.sack, Sack::On);
        assert_eq!(a.rows[0].sacked.capacity(), PLACES);
        Self { a, out, now }
    }

    fn mss(&self) -> u64 {
        self.a.rows[0].incarnation.congestion.mss
    }

    fn una(&self) -> u64 {
        self.a.rows[0].incarnation.send.una
    }

    fn max(&self) -> u64 {
        self.a.rows[0].incarnation.send.max
    }

    fn recovery(&self) -> Recovery {
        self.a.rows[0].incarnation.congestion.recovery
    }

    fn board(&self) -> Vec<(u64, u64)> {
        let s = &self.a.rows[0].sacked;
        s.rows[..s.len].iter().map(|r| (r.start, r.end)).collect()
    }

    /// Queues `segments` full segments of data.
    fn write(&mut self, segments: u64) {
        let n = (segments * self.mss()) as usize;
        let data = vec![0x5a; n];
        assert_eq!(crate::common::row_send(&mut self.a, 0, &data).unwrap(), n);
    }

    /// Everything A sends now, all lost; answers the text segments.
    fn drain(&mut self) -> u64 {
        let mut segments = 0;
        while let Some((n, _)) = crate::common::pull(&mut self.a, &mut self.out, self.now) {
            if text_of(&self.out[..n]) > 0 {
                segments += 1;
            }
        }
        segments
    }

    /// Slow start (RFC 5681 section 3.1) until cwnd is at least
    /// `segments` full segments: each flight is ACKed one segment at a
    /// time. Ends with nothing outstanding.
    fn grow(&mut self, segments: u64) {
        let mss = self.mss();
        while self.a.rows[0].incarnation.congestion.cwnd < segments * mss {
            let cwnd = self.a.rows[0].incarnation.congestion.cwnd;
            self.write(cwnd / mss);
            self.drain();
            let max = self.max();
            while self.una() < max {
                let next = (self.una() + mss).min(max);
                self.ack(next, &[]);
            }
            assert!(self.now < 10_000);
        }
        assert_eq!(self.una(), self.max());
    }

    /// An ACK of `ack` from B, with SACK blocks `sack` (absolute ranges),
    /// in the window B last offered.
    fn ack(&mut self, ack: u64, sack: &[(u64, u64)]) {
        let row = &self.a.rows[0];
        let mut options = Summary::absent();
        for (i, &(left, right)) in sack.iter().enumerate() {
            options.sack[i] = SackBlock {
                left: wire(left),
                right: wire(right),
            };
        }
        options.sack_len = sack.len() as u8;
        let seg = Outgoing {
            source_port: 80,
            destination_port: 10000,
            sequence: wire(row.incarnation.recv.next),
            acknowledgment: wire(ack),
            flags: ACK,
            window: row.incarnation.last_rx_ack_window,
            urgent: 0,
            options,
        };
        let n = segment::header_len(&BA, &seg, 0, 0).expect("header");
        assert!(segment::write(&BA, &seg, &[], n, &mut self.out[..n]));
        self.now += 1;
        self.a.take(&BA, &self.out[..n], Syns::Taken, self.now);
    }

    /// A first flight, all lost, and a SACK loss recovery over it; during
    /// the recovery the sender sends new data past the recovery point `v`,
    /// all lost too. Answers `v`.
    fn recovering_past(&mut self) -> u64 {
        let mss = self.mss();
        self.grow(10);
        self.write(64);
        let sent = self.drain();
        assert!(sent >= 8, "first flight of {sent} segments");
        let una = self.una();
        let v = self.max();
        self.ack(una, &[(una + mss, una + 4 * mss)]);
        assert_eq!(self.recovery(), Recovery::Fast);
        assert_eq!(self.a.rows[0].incarnation.congestion.recover, v - 1);
        // Every segment but the first SACKed: the pipe empties and the
        // sender repairs SND.UNA and sends new data.
        self.ack(una, &[(una + mss, v)]);
        self.drain();
        // Each further ACK inflates cwnd by one segment (RFC 5681 section
        // 3.2 step 4) until it lets new data go.
        let mut acks = 0;
        while self.max() < v + 3 * mss {
            self.ack(una, &[(una + mss, v)]);
            self.drain();
            acks += 1;
            assert!(acks < 32, "no new data during the recovery");
        }
        assert!(
            self.max() >= v + 3 * mss,
            "new data past the recovery point"
        );
        assert_eq!(self.board(), vec![(una + mss, v)]);
        v
    }

    /// From [`recovering_past`](Self::recovering_past): one-octet blocks
    /// past `v` that fill the board, one-octet blocks the full board drops,
    /// then blocks that join the kept runs on both sides of the dropped
    /// ones. The receiver has reported every octet of `v + 1..v + 10`; the
    /// board shows the runs `v + 1..v + 3`, `v + 4..v + 7`, `v + 8..v + 10`.
    fn fill_drop_and_join(&mut self, v: u64) {
        let una = self.una();
        let o = |k: u64| (v + k, v + k + 1);
        // Three new runs: with the run below `v`, the board is full.
        self.ack(una, &[o(1), o(5), o(9)]);
        assert_eq!(self.board().len(), PLACES);
        // Each would open a new run: dropped.
        self.ack(una, &[o(3), o(7)]);
        assert_eq!(self.board().len(), PLACES);
        // Each joins a kept run at its end or its start.
        self.ack(una, &[o(2), o(6), o(4), o(8)]);
        assert_eq!(
            self.board()[1..],
            [(v + 1, v + 3), (v + 4, v + 7), (v + 8, v + 10)]
        );
        assert_eq!(self.recovery(), Recovery::Fast);
    }
}

/// The ACK of `v` ends the recovery (it passes the recovery point `v - 1`,
/// RFC 6675 section 5) and prunes the run below `v`. Above SND.UNA = `v`
/// the receiver has reported the one sequence `v + 1..v + 10`, nine
/// octets: no position is lost and no recovery starts. The board shows
/// three runs above `v`, two of its gaps covered by the blocks it dropped.
#[test]
fn a_gap_left_by_a_dropped_block_does_not_start_recovery() {
    let mut l = Link::open();
    let v = l.recovering_past();
    l.fill_drop_and_join(v);
    l.ack(v, &[(v + 1, v + 2)]);
    assert_eq!(l.una(), v);
    assert_eq!(
        l.board(),
        vec![(v + 1, v + 3), (v + 4, v + 7), (v + 8, v + 10)]
    );
    assert_eq!(
        l.recovery(),
        Recovery::None,
        "SACK recovery started from gaps the receiver never reported"
    );
}

/// After the drops, SACKed octets above a position still mark it lost:
/// a block of three segments past the joined runs starts recovery.
#[test]
fn bytes_above_still_start_recovery_after_a_drop() {
    let mut l = Link::open();
    let mss = l.mss();
    let v = l.recovering_past();
    l.fill_drop_and_join(v);
    l.ack(v, &[(v + 1, v + 2)]);
    assert_eq!(l.recovery(), Recovery::None);
    let max = l.max();
    assert!(max > v + 20 + 2 * mss, "data past the joined runs");
    l.ack(v, &[(v + 20, v + 20 + 2 * mss + 1)]);
    assert_eq!(l.board().len(), PLACES);
    assert_eq!(l.recovery(), Recovery::Fast);
}

/// Once a cumulative ACK passes every block the board dropped, its runs
/// count again: three discontiguous runs above SND.UNA start recovery.
#[test]
fn runs_count_again_once_the_ack_passes_the_drops() {
    let mut l = Link::open();
    let v = l.recovering_past();
    l.fill_drop_and_join(v);
    l.ack(v + 10, &[]);
    assert_eq!(l.una(), v + 10);
    assert_eq!(l.board(), vec![]);
    assert_eq!(l.recovery(), Recovery::None);
    l.ack(
        v + 10,
        &[(v + 11, v + 12), (v + 13, v + 14), (v + 15, v + 16)],
    );
    assert_eq!(l.board().len(), 3);
    assert_eq!(l.recovery(), Recovery::Fast);
}

/// With nothing dropped, three discontiguous one-octet runs above
/// SND.UNA start recovery, though they hold far less than 2 * SMSS.
#[test]
fn three_runs_start_recovery() {
    let mut l = Link::open();
    l.write(16);
    assert!(l.drain() > 0);
    let u = l.una();
    l.ack(u, &[(u + 1, u + 2), (u + 3, u + 4), (u + 5, u + 6)]);
    assert_eq!(l.recovery(), Recovery::Fast);
}

/// Clearing the board (as at a retransmission timeout) forgets the drops:
/// three runs below the end of an earlier dropped block count again.
#[test]
fn clearing_forgets_the_drops() {
    let mut runs = Runs::new([Run::EMPTY; 3]);
    let mss = 1460;
    assert!(runs.add(10, 11));
    assert!(runs.add(20, 21));
    assert!(runs.add(30, 31));
    assert_eq!(runs.lost_edge(mss), 10);
    assert!(!runs.add(40, 41));
    // A gap below the end of a dropped block may be one the receiver
    // reported: runs that start there are not counted.
    assert!(runs.add(31, 40));
    assert_eq!(runs.len, 3);
    assert_eq!(runs.lost_edge(mss), 0);
    runs.clear();
    assert!(runs.add(10, 11));
    assert!(runs.add(20, 21));
    assert!(runs.add(30, 31));
    assert_eq!(runs.lost_edge(mss), 10);
}

/// RFC 6675 section 4, `IsLost`: the octet rule (more than
/// (`DupThresh` - 1) times SMSS octets) counts only with a positive SMSS.
/// With SMSS zero, one run above SND.UNA marks no loss; three runs still do.
#[test]
fn zero_mss_octet_rule_marks_no_loss() {
    let mut runs = Runs::new([Run::EMPTY; 3]);
    assert!(runs.add(10, 20));
    assert_eq!(runs.lost_edge(0), 0);
    assert_eq!(runs.lost_edge(4), 10);
    assert!(runs.add(30, 31));
    assert!(runs.add(40, 41));
    assert_eq!(runs.lost_edge(0), 10);
}

/// The fast-recovery cwnd bounds the TCP proof reads (`PartialAck`'s cwnd
/// conjunct and `FullAck`, `adv_reaction_ok_fast`) with SACK repair: each
/// partial ACK raises cwnd by at most SMSS (RFC 6675; RFC 5681 section 3.1)
/// and keeps fast recovery, and the full ACK leaves cwnd at ssthresh.
#[test]
fn sack_partial_acks_raise_cwnd_by_at_most_smss_and_the_full_ack_deflates() {
    let mut l = Link::open();
    let mss = l.mss();
    l.grow(10);
    l.write(12);
    let sent = l.drain();
    assert!(sent >= 8, "first flight of {sent} segments");
    let una = l.una();
    let v = l.max();
    l.ack(una, &[(una + mss, una + 4 * mss)]);
    assert_eq!(l.recovery(), Recovery::Fast);
    assert_eq!(l.a.rows[0].incarnation.congestion.repair, Repair::Sack);
    let mut ack = una;
    while ack + 2 * mss < v {
        ack += mss;
        let before = l.a.rows[0].incarnation.congestion;
        l.ack(ack, &[(ack + mss, v)]);
        let after = l.a.rows[0].incarnation.congestion;
        assert_eq!(after.recovery, Recovery::Fast, "partial ACK of {ack}");
        assert!(
            after.cwnd <= before.cwnd + before.mss,
            "partial ACK of {ack}: cwnd {} after {}",
            after.cwnd,
            before.cwnd
        );
        assert!(after.ssthresh <= before.ssthresh);
        l.drain();
    }
    let recover = l.a.rows[0].incarnation.congestion.recover;
    l.ack(recover + 1, &[]);
    let done = l.a.rows[0].incarnation.congestion;
    assert_ne!(done.recovery, Recovery::Fast);
    assert_eq!(done.cwnd, done.ssthresh);
}
