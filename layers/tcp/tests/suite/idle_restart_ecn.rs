//! Restart after idle (RFC 5681 section 4.1, RFC 9438 section 5.8) with
//! ECN agreed (RFC 3168), on a real sender whose cwnd grew past the
//! initial window and then sat idle for longer than its RTO.
//!
//! - RFC 5681 section 4.1: cwnd is set to no more than the restart window
//!   "before beginning transmission", so it is already lowered when the
//!   first segment after the idle period is chosen and built.
//! - RFC 3168 section 6.1.2: CWR answers an ECN-Echo. An idle restart is
//!   not one, so no segment after it carries CWR.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::FireTimers;
use crate::common::Opens;
use fictionet_layer_tcp::{
    ACK, Algorithm, Arenas, CWR, Config, Conn, ECE, Ecn, Ends, Memory, NO_RESET, Owed, RESETS, Run,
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

/// A grows cwnd past the restart window, sits idle for longer than its
/// RTO, and is then given more text than the restart window holds. The
/// first segment is chosen under the lowered cwnd, and no segment after
/// the idle period carries CWR.
fn idle_restart_lowers_cwnd_first_and_owes_no_cwr(algorithm: Algorithm) {
    let mut l = Link::open(algorithm, true);
    let mss = l.mss();
    let window = restart_window(mss);
    // CUBIC grows cwnd only while the sender is not application limited.
    l.write(64);
    l.grow(8);
    let grown = l.a.rows[0].incarnation.congestion.cwnd;
    assert!(
        grown > window,
        "cwnd {grown} above the restart window {window}"
    );
    assert!(!l.a.rows[0].incarnation.ecn.cwr_owed);

    let rto = l.a.rows[0].rto_ms();
    let last_send = l.a.rows[0].incarnation.last_send;
    l.now = last_send + rto + 1;
    l.write(grown / mss);

    // The first segment after the idle period, chosen and not yet written.
    let (len, _) = crate::common::prepare(&mut l.a, l.now).expect("a segment is chosen");
    assert_eq!(
        l.a.rows[0].incarnation.congestion.cwnd, window,
        "cwnd is lowered before the first segment is built"
    );
    let mut sent = 0;
    let mut first = true;
    loop {
        let n = if first {
            first = false;
            l.a.write_chosen(l.now, &mut l.out[..len]);
            len
        } else {
            match crate::common::pull(&mut l.a, &mut l.out, l.now) {
                Some((n, _)) => n,
                None => break,
            }
        };
        let segment = &l.out[..n];
        assert_eq!(
            segment[13] & CWR,
            0,
            "segment {sent} after the idle period carries CWR"
        );
        if text_of(segment) > 0 {
            sent += 1;
        }
        assert!(sent <= 64);
    }
    assert_eq!(
        sent,
        window / mss,
        "the burst after the idle period fills the restart window"
    );
    assert!(
        !l.a.rows[0].incarnation.ecn.cwr_owed,
        "an idle restart owes no CWR"
    );
}

#[test]
fn reno_idle_restart_lowers_cwnd_first_and_owes_no_cwr() {
    idle_restart_lowers_cwnd_first_and_owes_no_cwr(Algorithm::Reno);
}

#[cfg(feature = "cubic")]
#[test]
fn cubic_idle_restart_lowers_cwnd_first_and_owes_no_cwr() {
    idle_restart_lowers_cwnd_first_and_owes_no_cwr(Algorithm::Cubic);
}

#[test]
fn idle_sender_with_no_frame_keeps_its_congestion_window() {
    let mut l = Link::open(Algorithm::Reno, true);
    l.grow(8);
    let grown = l.a.rows[0].incarnation.congestion.cwnd;
    assert!(grown > restart_window(l.mss()));
    l.ack_with_window(l.una(), &[], false, 0);
    assert_eq!(l.a.rows[0].incarnation.send.window, 0);
    let row = &l.a.rows[0];
    l.now = row.incarnation.last_send + row.rto_ms() + 1;
    l.write(1);
    assert!(crate::common::prepare(&mut l.a, l.now).is_none());
    assert_eq!(l.a.rows[0].incarnation.congestion.cwnd, grown);
}
