//! A SACK block that starts below SND.UNA marks nothing as `SACKed`
//! (RFC 2883: a block below the cumulative ACK reports duplicates, not new
//! SACK information): after an ACK that lands inside a `SACKed` run, the
//! first segment sent again starts at SND.UNA.
//!
//! Reduced from `hostile_peer_options::hostile_segments_never_panic`, where the
//! peer's block straddled SND.UNA and the resend skipped past it.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::FireTimers;
use crate::common::Opens;
use fictionet_layer_tcp::{
    ACK, Algorithm, Arenas, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, Recovery, Run,
    Sack, State, Syns, Tcp, layout, runs_for, wire,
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

    fn resend(&self) -> String {
        format!("{:?}", self.a.rows[0].incarnation.resend)
    }

    /// The sequence number of the first text segment A sends now.
    fn first_text_seq(&mut self) -> Option<u32> {
        let mut first = None;
        while let Some((n, _)) = crate::common::pull(&mut self.a, &mut self.out, self.now) {
            if first.is_none() && text_of(&self.out[..n]) > 0 {
                first = Some(u32::from_be_bytes(self.out[4..8].try_into().unwrap()));
            }
        }
        first
    }

    /// Ten segments sent and lost, three SACKed past the first: SACK loss
    /// recovery starts, the fast retransmit of SND.UNA owed and not yet sent.
    fn in_recovery(&mut self) -> u64 {
        let mss = self.mss();
        self.grow(10);
        self.write(10);
        assert!(self.drain() >= 8);
        let una = self.una();
        self.ack(una, &[(una + 3 * mss, una + 6 * mss)]);
        assert_eq!(self.recovery(), Recovery::Fast);
        assert_eq!(self.resend(), "First");
        una
    }
}

/// A partial ACK that lands inside a run SACKed before: the run starts
/// below the new SND.UNA, so none of it counts as `SACKed`, and the
/// segment sent again starts at SND.UNA.
#[test]
fn partial_ack_inside_a_sacked_run_resends_from_snd_una() {
    let mut l = Link::open();
    let mss = l.mss();
    let u = l.in_recovery();
    l.ack(u + 4 * mss, &[]);
    assert_eq!(l.una(), u + 4 * mss);
    assert_eq!(l.recovery(), Recovery::Fast, "a partial ACK");
    let resend = l.resend();
    let una = l.una();
    assert_eq!(
        l.first_text_seq(),
        Some(wire(una)),
        "resend {resend:?}: the first segment sent again starts at SND.UNA"
    );
    assert!(
        l.board().iter().all(|&(s, _)| s > l.una()),
        "board {:?} has a run at or below SND.UNA {}",
        l.board(),
        l.una()
    );
}

/// The witness's shape: one ACK whose cumulative ACK lands inside the block
/// it carries. The block starts below the new SND.UNA and marks nothing.
#[test]
fn block_straddling_the_new_snd_una_marks_nothing() {
    let mut l = Link::open();
    let mss = l.mss();
    let u = l.in_recovery();
    l.ack(u + 2 * mss, &[(u + mss, u + 3 * mss)]);
    assert_eq!(l.una(), u + 2 * mss);
    assert_eq!(l.recovery(), Recovery::Fast, "a partial ACK");
    let resend = l.resend();
    let una = l.una();
    assert_eq!(
        l.first_text_seq(),
        Some(wire(una)),
        "resend {resend:?}: the first segment sent again starts at SND.UNA"
    );
    assert!(
        l.board().iter().all(|&(s, _)| s > l.una()),
        "board {:?} has a run at or below SND.UNA {}",
        l.board(),
        l.una()
    );
}
