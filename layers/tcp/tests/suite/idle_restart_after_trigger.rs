//! Restart after idle (RFC 5681 section 4.1) right after an event the
//! endpoint log counts as a trigger, with no other call in between.
//!
//! The restart is its own record in the endpoint log (`Entry.idleRestart`),
//! so it answers none of these triggers: an ICMP Source Quench that the row
//! discards (RFC 9293 section 3.9.2.2, MUST-55), a zero-window timeout that
//! keeps cwnd, and a repair ACK that sets cwnd to ssthresh.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::FireTimers;
use crate::common::Opens;
use fictionet_interface_datagrams::{Errored, Specific};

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
    /// Milliseconds between a flight and its ACKs in `grow`.
    rtt: u64,
    /// Milliseconds before each hand-written ACK arrives.
    step: u64,
}

impl Link {
    fn open(algorithm: Algorithm, ecn: bool) -> Self {
        let bytes = 1 << 20;
        let mut a = host(bytes, 31);
        let mut b = host(bytes, 47);
        b.rows[0]
            .open_passive(80, fictionet_layer_tcp::Bound::Any, 1)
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
        let row = &a.rows[0];
        assert_eq!(row.incarnation.agreed.sack, Sack::On);
        assert_eq!(
            row.incarnation.agreed.ecn,
            if ecn { Ecn::On } else { Ecn::Off }
        );
        Self {
            a,
            out,
            now,
            rtt: 0,
            step: 1,
        }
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
            self.now += self.rtt;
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
        let window = self.a.rows[0].incarnation.last_rx_ack_window;
        self.ack_with_window(ack, sack, ece, window);
    }

    fn ack_with_window(&mut self, ack: u64, sack: &[(u64, u64)], ece: bool, window: u16) {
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
            window,
            urgent: 0,
            options,
        };
        let n = segment::header_len(&BA, &seg, 0, 0).expect("header");
        assert!(segment::write(&BA, &seg, &[], n, &mut self.out[..n]));
        self.now += self.step;
        self.a.take(&BA, &self.out[..n], Syns::Taken, self.now);
    }
}

/// RFC 5681 section 3.1 equation 1, the restart window of section 4.1.
fn restart_window(mss: u64) -> u64 {
    if mss > 2190 {
        2 * mss
    } else if mss > 1095 {
        3 * mss
    } else {
        4 * mss
    }
}

/// An IPv4 ICMP Source Quench (type 4, code 0) quoting A's segment at `seq`.
fn quench_bytes(seq: u32) -> Vec<u8> {
    let mut buf = vec![0u8; 8 + 20 + 8];
    buf[0] = 4;
    buf[8] = 0x45;
    buf[10..12].copy_from_slice(&40u16.to_be_bytes());
    buf[17] = 6;
    buf[20..24].copy_from_slice(&A.to_be_bytes());
    buf[24..28].copy_from_slice(&B.to_be_bytes());
    buf[28..30].copy_from_slice(&10000u16.to_be_bytes());
    buf[30..32].copy_from_slice(&80u16.to_be_bytes());
    buf[32..36].copy_from_slice(&seq.to_be_bytes());
    buf
}

/// A grows cwnd past the restart window and goes idle with nothing
/// outstanding. After more than its RTO the user SENDs, then a Source
/// Quench for the connection arrives, then the next segment is chosen. The
/// quench changes nothing in the row; the choice restarts cwnd at the
/// restart window. In the endpoint log the restart's congestion record
/// follows the `.icmp` entry with no other entry between them.
#[test]
fn idle_restart_right_after_a_discarded_source_quench() {
    let mut l = Link::open(Algorithm::Reno, false);
    let mss = l.mss();
    let window = restart_window(mss);
    l.write(64);
    l.grow(8);
    let grown = l.a.rows[0].incarnation.congestion.cwnd;
    let ssthresh = l.a.rows[0].incarnation.congestion.ssthresh;
    assert!(
        grown > window,
        "cwnd {grown} above the restart window {window}"
    );
    assert_eq!(l.flight(), 0);

    let rto = l.a.rows[0].rto_ms();
    let last_send = l.a.rows[0].incarnation.last_send;
    l.now = last_send + rto + 1;
    l.write(grown / mss);

    let before = l.a.rows[0].incarnation.congestion;
    let packet = quench_bytes(wire(l.una()));
    l.a.report(Errored {
        packet: &packet[..],
        start: 0,
        upper: 28,
        end: 36,
        protocol: 6,
        hop_limit: 64,
        fragment_header: false,
        specific: Specific::Destination,
    });
    let kept = l.a.rows[0].incarnation.congestion;
    assert_eq!(
        (kept.cwnd, kept.ssthresh),
        (before.cwnd, before.ssthresh),
        "the Source Quench is discarded"
    );
    assert!(!l.a.rows[0].reports.icmp.active, "and not reported");

    let (len, _) = crate::common::prepare(&mut l.a, l.now).expect("a segment is chosen");
    let after = l.a.rows[0].incarnation.congestion;
    assert_eq!(
        after.cwnd, window,
        "the restart lowers cwnd to the restart window"
    );
    assert!(after.cwnd < grown);
    assert_eq!(after.ssthresh, ssthresh, "and keeps ssthresh");
    l.a.write_chosen(l.now, &mut l.out[..len]);
    assert!(text_of(&l.out[..len]) > 0, "the segment carries text");
}

/// Scenario (a), the zero-window probe. B closes its window while A has
/// data queued; A probes, the probe is lost, and the retransmission timer
/// expires with the probe outstanding. That timeout leaves cwnd and ssthresh
/// as they were (the zero-window branch of `retransmit_timeout`). When the
/// probe goes again more than an RTO after the last send, the choice
/// restarts cwnd at the restart window. No call on A comes between the
/// timer expiry and that choice.
#[test]
fn idle_restart_after_a_zero_window_probe_timeout() {
    let mut l = Link::open(Algorithm::Reno, false);
    let mss = l.mss();
    let window = restart_window(mss);
    l.write(64);
    l.grow(8);
    let grown = l.a.rows[0].incarnation.congestion.cwnd;
    assert!(grown > window);
    assert_eq!(l.flight(), 0);

    let una = l.una();
    l.ack_with_window(una, &[], false, 0);
    assert_eq!(l.a.rows[0].incarnation.send.window, 0);
    l.write(4);
    assert_eq!(l.drain(), 0, "nothing fits a zero window");

    let mut probes = 0;
    while probes == 0 {
        l.now += 1;
        l.a.fire_timers(l.now);
        probes += l.drain();
        assert!(l.now < 100_000, "the probe goes");
    }
    assert_eq!(l.flight(), 1, "one octet probes the window");
    let probe_at = l.a.rows[0].incarnation.last_send;

    let fire = l.a.rows[0].incarnation.timers.retransmit;
    assert!(fire < u64::MAX / 2);
    let before = l.a.rows[0].incarnation.congestion;
    l.now = fire;
    l.a.fire_timers(l.now);
    let kept = l.a.rows[0].incarnation.congestion;
    assert_eq!(
        (kept.cwnd, kept.ssthresh),
        (before.cwnd, before.ssthresh),
        "the zero-window timeout leaves cwnd and ssthresh"
    );
    assert_eq!(
        l.a.rows[0].incarnation.send.next, una,
        "the probe goes again"
    );
    assert_eq!(l.flight(), 1, "with the probe outstanding");

    let rto = l.a.rows[0].rto_ms();
    assert!(probe_at + rto + 1 > l.now);
    l.now = probe_at + rto + 1;
    let (len, _) = crate::common::prepare(&mut l.a, l.now).expect("the probe is chosen");
    let after = l.a.rows[0].incarnation.congestion;
    assert_eq!(after.cwnd, window, "the restart lowers cwnd");
    assert!(after.cwnd > mss, "above one segment");
    assert_eq!(after.ssthresh, before.ssthresh, "and keeps ssthresh");
    l.a.write_chosen(l.now, &mut l.out[..len]);
    assert_eq!(text_of(&l.out[..len]), 1, "the probe carries one octet");
}

/// Enters fast recovery on a full flight, all lost: SACK blocks for the
/// segments after the first, one per duplicate ACK, until A retransmits
/// the first. Returns SND.MAX at entry.
fn enter_recovery(l: &mut Link) -> u64 {
    let mss = l.mss();
    let segments = l.a.rows[0].incarnation.congestion.cwnd / mss;
    l.write(segments);
    assert_eq!(l.drain(), segments);
    let una = l.una();
    let max = l.a.rows[0].incarnation.send.max;
    let mut k = 1;
    while !matches!(l.a.rows[0].incarnation.congestion.recovery, Recovery::Fast) {
        k += 1;
        assert!(k <= segments, "fast recovery");
        l.ack(una, &[(una + mss, una + k * mss)], false);
    }
    assert!(l.drain() > 0, "the first segment goes again");
    max
}

/// Scenario (c), a repair. A full ACK ends fast recovery and sets cwnd to
/// ssthresh, above the restart window. The next choice, more than an RTO
/// after the last send, restarts cwnd below ssthresh. The data is queued
/// before the repair ACK, so no call on A comes between that ACK and the
/// choice.
#[test]
fn idle_restart_right_after_a_repair() {
    let mut l = Link::open(Algorithm::Reno, false);
    let mss = l.mss();
    let window = restart_window(mss);
    l.write(64);
    l.grow(16);
    let max = enter_recovery(&mut l);
    l.write(8);
    l.ack(max, &[], false);
    let repaired = l.a.rows[0].incarnation.congestion;
    assert!(matches!(repaired.recovery, Recovery::None));
    assert_eq!(
        repaired.cwnd, repaired.ssthresh,
        "the repair sets cwnd to ssthresh"
    );
    assert!(
        repaired.ssthresh > window,
        "ssthresh above the restart window"
    );
    assert_eq!(l.flight(), 0);

    let rto = l.a.rows[0].rto_ms();
    l.now = l.a.rows[0].incarnation.last_send + rto + 1;
    let (len, _) = crate::common::prepare(&mut l.a, l.now).expect("a segment is chosen");
    let after = l.a.rows[0].incarnation.congestion;
    assert_eq!(after.cwnd, window, "the restart lowers cwnd");
    assert_eq!(after.ssthresh, repaired.ssthresh, "and keeps ssthresh");
    assert!(after.cwnd < after.ssthresh, "so cwnd is below ssthresh");
    l.a.write_chosen(l.now, &mut l.out[..len]);
    assert!(text_of(&l.out[..len]) > 0);
}
