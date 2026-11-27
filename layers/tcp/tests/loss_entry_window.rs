//! cwnd and ssthresh when a loss recovery starts, with ACKs written by
//! hand and sent to a real sender.
//!
//! - RFC 5681 section 3.2 step 2 with RFC 3042: data sent under Limited
//!   Transmit is not counted in FlightSize when ssthresh is set, also when
//!   a third duplicate ACK did not start fast retransmit (RFC 6582 section
//!   3.2: it did not cover more than `recover`) and SACK starts the
//!   recovery (RFC 6675 section 5).
//! - RFC 5681 section 3.2, RFC 6675 section 5, RFC 3168 section 6.1.2 and
//!   RFC 9438 section 4.6: a SACK loss entry leaves cwnd at most ssthresh,
//!   also with ECN-Echo inside the window of an earlier loss.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_layer_tcp::{
    ACK, Algorithm, Arenas, Config, Conn, ECE, Ecn, Ends, Memory, NO_RESET, Owed, RESETS, Recovery,
    Run, Sack, State, Syns, Tcp, layout, runs_for, wire,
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

fn host(bytes: usize, seed: u32) -> Host {
    let config = Config {
        connections: 1,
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

/// A sender A with an established connection to B. B is used only for
/// the handshake: every later segment of A is lost, and B's ACKs are
/// written by hand.
struct Link {
    a: Host,
    out: Vec<u8>,
    now: u64,
}

impl Link {
    fn open(algorithm: Algorithm, ecn: bool) -> Self {
        let bytes = 1 << 20;
        let mut a = host(bytes, 31);
        let mut b = host(bytes, 47);
        b.rows[0]
            .open_passive(80, fictionet_layer_tcp::Bound::Any)
            .unwrap();
        b.rows[0].set_timestamps(false);
        b.rows[0].set_ecn(ecn);
        b.rows[0].set_congestion_control(algorithm);
        let ends = Ends {
            network: AB,
            local_port: 10000,
            remote_port: 80,
        };
        a.connect(0, ends, 1).unwrap();
        a.rows[0].set_timestamps(false);
        a.rows[0].set_ecn(ecn);
        a.rows[0].set_congestion_control(algorithm);
        let mut out = vec![0u8; 70000];
        let mut now = 1;
        while a.rows[0].incarnation.state != State::Established
            || b.rows[0].incarnation.state != State::Established
        {
            a.tick(now);
            b.tick(now);
            while let Some((n, _)) = a.pull(&mut out, now) {
                b.take(&AB, &out[..n], Syns::Taken, now);
            }
            while let Some((n, _)) = b.pull(&mut out, now) {
                a.take(&BA, &out[..n], Syns::Taken, now);
            }
            now += 1;
            assert!(now < 100, "handshake");
        }
        let row = &a.rows[0];
        assert_eq!(row.incarnation.agreed.sack, Sack::On);
        assert_eq!(
            row.incarnation.agreed.ecn,
            if ecn { Ecn::On } else { Ecn::Off }
        );
        Self { a, out, now }
    }

    fn mss(&self) -> u64 {
        self.a.rows[0].incarnation.congestion.mss
    }

    fn una(&self) -> u64 {
        self.a.rows[0].incarnation.send.una
    }

    fn flight(&self) -> u64 {
        let send = &self.a.rows[0].incarnation.send;
        send.max - send.una
    }

    /// Queues `segments` full segments of data.
    fn write(&mut self, segments: u64) {
        let n = (segments * self.mss()) as usize;
        let data = vec![0x5a; n];
        assert_eq!(self.a.rows[0].send(&data).unwrap(), n);
    }

    /// Everything A sends now, all lost; answers the text segments.
    fn drain(&mut self) -> u64 {
        let mut segments = 0;
        while let Some((n, _)) = self.a.pull(&mut self.out, self.now) {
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
            let max = self.a.rows[0].incarnation.send.max;
            while self.una() < max {
                let next = (self.una() + mss).min(max);
                self.ack(next, &[], false);
            }
            assert!(self.now < 10_000);
        }
        assert_eq!(self.flight(), 0);
    }

    /// An ACK of `ack` from B, with SACK blocks `sack` (absolute ranges)
    /// and ECN-Echo when `ece`, in the window B last offered.
    fn ack(&mut self, ack: u64, sack: &[(u64, u64)], ece: bool) {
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
            flags: if ece { ACK | ECE } else { ACK },
            window: row.incarnation.last_rx_ack_window,
            urgent: 0,
            options,
        };
        let n = segment::header_len(&BA, &seg, 0, 0).expect("header");
        assert!(segment::write(&BA, &seg, &[], n, &mut self.out[..n]));
        self.now += 1;
        self.a.take(&BA, &self.out[..n], Syns::Taken, self.now);
    }
}

/// CUBIC, an ACK with ECN-Echo and SACK that marks SND.UNA lost inside the
/// window of an earlier loss, while ssthresh is below 2 * SMSS. The
/// successive-loss cap raises the floor to 2 * SMSS and the ECN-Echo
/// response keeps ssthresh at its earlier value: cwnd must end at most
/// ssthresh (RFC 5681 section 3.2, RFC 6675 section 5, RFC 3168 section
/// 6.1.2, RFC 9438 section 4.6).
#[cfg(feature = "cubic")]
#[test]
fn cubic_sack_entry_under_ece_keeps_cwnd_within_ssthresh() {
    let mut l = Link::open(Algorithm::Cubic, true);
    let mss = l.mss();
    // CUBIC grows cwnd only while the sender is not application limited.
    l.write(64);
    l.grow(10);
    let initial = l.a.rows[0].incarnation.congestion.cwnd / mss;
    assert_eq!(l.drain(), initial);
    let una = l.una();
    let max = l.a.rows[0].incarnation.send.max;
    {
        let row = &mut l.a.rows[0].incarnation;
        // ssthresh below 2 * SMSS (a Reno ECN-Echo response at
        // cwnd <= SMSS sets ssthresh to at most cwnd, RFC 3168 section
        // 6.1.2, before the switch to CUBIC).
        row.congestion.ssthresh = mss;
        // SND.UNA inside the window of an earlier loss (RFC 5681 section
        // 4.3).
        row.send_cold.prev_loss_start = una;
        row.send_cold.prev_loss_end = max + 1;
        // This window was already reduced for ECN-Echo.
        row.ecn.reduced_until = max;
    }
    let before = l.a.rows[0].incarnation.congestion;
    assert!(before.cwnd > before.ssthresh);
    l.ack(una, &[(una + mss, una + 4 * mss)], true);
    let c = l.a.rows[0].incarnation.congestion;
    assert_eq!(c.recovery, Recovery::Fast);
    assert!(c.ssthresh <= before.ssthresh);
    assert!(
        c.cwnd <= c.ssthresh,
        "cwnd {} above ssthresh {} after entering recovery",
        c.cwnd,
        c.ssthresh
    );
}
