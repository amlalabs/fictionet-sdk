//! Witnesses for the loss reaction of a SACK entry on an advancing ACK
//! (the ACK check moves SND.UNA to SEG.ACK and then enters
//! fast recovery, RFC 6675 section 5), the step the peer-FIN and
//! CLOSING / LAST-ACK reaction claims need. With hand-written ACKs to a real
//! sender, in ESTABLISHED, CLOSE-WAIT and FIN-WAIT-1, with and without ECN,
//! from outside recovery and right after a full ACK ends one (RFC 6582
//! section 3.2 step 3), the row after the ACK meets what the endpoint rules
//! ask of the loss detection at the new SND.UNA that follows the receive:
//! - `IsLost(SND.UNA)` from the SACK blocks above it (RFC 6675 section 4),
//!   with data outstanding at SND.UNA;
//! - fast recovery at `recover` = SND.MAX - 1;
//! - ssthresh at most `max(FlightSize / 2, 2 * SMSS)` of the flight after the
//!   ACK (RFC 5681 equation (4), RFC 6675 section 5), cwnd at most ssthresh;
//! - after a full ACK, the exit of the old recovery leaves cwnd = ssthresh
//!   before the new entry.
//!
//! When the ACK grows the congestion window before entering recovery, the
//! recorded entry must carry that growth so the successive-loss cap uses
//! the same starting window as the native transition.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::FireTimers;
use crate::common::Opens;
use fictionet_layer_tcp::{
    ACK, Algorithm, Arenas, Config, Conn, ECE, Ecn, Ends, FIN, Memory, NO_RESET, Owed, RESETS,
    Recovery, RecoveryExit, Run, Sack, State, Syns, Tcp, layout, runs_for, wire,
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

/// RFC 5681 section 3.1 equation 4, and RFC 9438 section 4.6 for CUBIC
/// (`lossThresholdFor`, Endpoint.lean).
fn loss_threshold(cubic: bool, flight: u64, mss: u64) -> u64 {
    if cubic {
        (7 * flight / 10).max(2 * mss)
    } else {
        (flight / 2).max(2 * mss)
    }
}

fn text_of(p: &[u8]) -> usize {
    p.len() - usize::from(p[12] >> 4) * 4
}

/// The open state the entry is driven in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Where {
    Established,
    CloseWait,
    FinWait1,
}

/// A sender A with an established connection to B. B is used only for
/// the handshake: every later segment of A is lost, and B's segments are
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

    /// Queues `segments` full segments of data.
    fn write(&mut self, segments: u64) {
        let n = (segments * self.mss()) as usize;
        let data = vec![0x5a; n];
        assert_eq!(crate::common::row_send(&mut self.a, 0, &data).unwrap(), n);
    }

    /// Everything A sends now, all lost; counts the text segments.
    fn drain(&mut self) -> u64 {
        let mut segments = 0;
        while let Some((n, _)) = crate::common::pull(&mut self.a, &mut self.out, self.now) {
            if text_of(&self.out[..n]) > 0 {
                segments += 1;
            }
        }
        segments
    }

    /// Slow start until cwnd is at least `segments` full segments. Ends
    /// with nothing outstanding.
    fn grow(&mut self, segments: u64) {
        let mss = self.mss();
        while self.a.rows[0].incarnation.congestion.cwnd < segments * mss {
            let cwnd = self.a.rows[0].incarnation.congestion.cwnd;
            self.write(cwnd / mss);
            self.drain();
            let max = self.max();
            while self.una() < max {
                let next = (self.una() + mss).min(max);
                self.ack(next, &[], false, false);
            }
            assert!(self.now < 10_000);
        }
        assert_eq!(self.max(), self.una());
    }

    /// A segment from B: ACK of `ack`, SACK blocks `sack` (absolute
    /// ranges), ECN-Echo when `ece`, FIN when `fin`, at RCV.NXT.
    fn ack(&mut self, ack: u64, sack: &[(u64, u64)], ece: bool, fin: bool) {
        let row = &self.a.rows[0];
        let mut options = Summary::absent();
        for (i, &(left, right)) in sack.iter().enumerate() {
            options.sack[i] = SackBlock {
                left: wire(left),
                right: wire(right),
            };
        }
        options.sack_len = sack.len() as u8;
        let mut flags = ACK;
        if ece {
            flags |= ECE;
        }
        if fin {
            flags |= FIN;
        }
        let seg = Outgoing {
            source_port: 80,
            destination_port: 10000,
            sequence: wire(row.incarnation.recv.next),
            acknowledgment: wire(ack),
            flags,
            window: row.incarnation.last_rx_ack_window,
            urgent: 0,
            options,
        };
        let n = segment::header_len(&BA, &seg, 0, 0).expect("header");
        assert!(segment::write(&BA, &seg, &[], n, &mut self.out[..n]));
        self.now += 1;
        self.a.take(&BA, &self.out[..n], Syns::Taken, self.now);
    }

    /// Moves A into `place` with nothing outstanding: the peer's FIN for
    /// CLOSE-WAIT, our CLOSE after the data for FIN-WAIT-1 (then the data
    /// and the FIN go out together with the next flight).
    fn enter(&mut self, place: Where) {
        match place {
            Where::Established => {}
            Where::CloseWait => {
                let una = self.una();
                self.ack(una, &[], false, true);
                assert_eq!(self.a.rows[0].incarnation.state, State::CloseWait);
                self.drain();
            }
            Where::FinWait1 => {}
        }
    }

    /// After `write`: closes in FIN-WAIT-1 so the FIN follows the data.
    fn close_if(&mut self, place: Where) {
        if place == Where::FinWait1 {
            self.a.rows[0].close().unwrap();
        }
    }
}

/// The entry facts the step states, on the row after the ACK to `ack`
/// (SND.MAX `max`, Limited Transmit data `limited` before it).
fn assert_entry_facts(l: &Link, ack: u64, max: u64, limited: u64, what: &str) {
    let row = &l.a.rows[0].incarnation;
    let c = row.congestion;
    let mss = c.mss;
    assert_eq!(row.send.una, ack, "{what}: SND.UNA at SEG.ACK");
    assert!(ack < max, "{what}: data outstanding at SND.UNA");
    assert_eq!(c.recovery, Recovery::Fast, "{what}: entered");
    assert_eq!(c.recover, max - 1, "{what}: recover");
    assert!(
        c.ssthresh
            <= loss_threshold(
                l.a.rows[0].settings.algorithm != Algorithm::Reno,
                max - ack - limited,
                mss
            ),
        "{what}: ssthresh {} above the loss threshold of flight {}",
        c.ssthresh,
        max - ack
    );
    assert!(
        c.cwnd <= c.ssthresh,
        "{what}: cwnd {} above ssthresh {}",
        c.cwnd,
        c.ssthresh
    );
    assert_eq!(row.send_cold.loss_flight, max - ack, "{what}: loss flight");
    assert!(
        l.a.rows[0].sacked.lost_edge(mss) > ack,
        "{what}: IsLost(SND.UNA) on the scoreboard"
    );
}

/// An advancing ACK that enters SACK recovery from outside it: SEG.ACK
/// passes the first segment, the next is lost and three after it are
/// SACKed (RFC 6675 IsLost with DupThresh = 3).
#[test]
fn advancing_ack_enters_sack_recovery_from_outside_it() {
    let mut algorithms = vec![Algorithm::Reno];
    #[cfg(feature = "cubic")]
    algorithms.push(Algorithm::Cubic);
    for &algorithm in &algorithms {
        for ecn in [false, true] {
            for place in [Where::Established, Where::CloseWait, Where::FinWait1] {
                for ece in [false, true] {
                    if ece && !ecn {
                        continue;
                    }
                    let what = format!("{algorithm:?} ecn {ecn} ece {ece} {place:?}");
                    let mut l = Link::open(algorithm, ecn);
                    let mss = l.mss();
                    // CUBIC grows cwnd only while the sender is not
                    // application limited: data queued past every flight.
                    l.write(64);
                    l.grow(10);
                    l.enter(place);
                    l.close_if(place);
                    l.drain();
                    assert!(l.max() - l.una() >= 6 * mss, "{what}");
                    let una = l.una();
                    let max = l.max();
                    assert_eq!(
                        l.a.rows[0].incarnation.congestion.recovery,
                        Recovery::None,
                        "{what}"
                    );
                    let ack = una + mss;
                    l.ack(ack, &[(ack + mss, ack + 4 * mss)], ece, false);
                    assert_entry_facts(&l, ack, max, 0, &what);
                    let record = l.a.rows[0]
                        .recovery_exit
                        .expect("advancing entry records congestion");
                    assert_eq!(record.mss, mss, "{what}: pre-entry SMSS");
                    let state = l.a.rows[0].incarnation.state;
                    let want = match place {
                        Where::Established => State::Established,
                        Where::CloseWait => State::CloseWait,
                        Where::FinWait1 => State::FinWait1,
                    };
                    assert_eq!(state, want, "{what}: the state is kept");
                }
            }
        }
    }
}

/// A full ACK (one past `recover`) that ends a SACK recovery and, on the
/// same ACK, enters a new one: new data was sent in the old recovery and
/// the ACK SACKs three of its segments above a lost one. The exit leaves
/// cwnd = ssthresh (RFC 6582 section 3.2 step 3) before the new entry,
/// and the new entry's values meet the rule against those exit values.
#[test]
fn full_ack_ends_recovery_and_enters_a_new_one() {
    let mut algorithms = vec![Algorithm::Reno];
    #[cfg(feature = "cubic")]
    algorithms.push(Algorithm::Cubic);
    for &algorithm in &algorithms {
        for ecn in [false, true] {
            for place in [Where::Established, Where::CloseWait, Where::FinWait1] {
                let what = format!("{algorithm:?} ecn {ecn} {place:?} re-entry");
                let mut l = Link::open(algorithm, ecn);
                let mss = l.mss();
                // More data than any window: the old recovery sends new data.
                l.write(128);
                l.grow(10);
                l.enter(place);
                l.close_if(place);
                l.drain();
                assert!(l.max() - l.una() >= 6 * mss, "{what}");
                let una = l.una();
                let max0 = l.max();
                l.ack(una, &[(una + mss, una + 4 * mss)], false, false);
                assert_eq!(
                    l.a.rows[0].incarnation.congestion.recovery,
                    Recovery::Fast,
                    "{what}: first entry"
                );
                let recover = l.a.rows[0].incarnation.congestion.recover;
                assert_eq!(recover, max0 - 1, "{what}");
                // The repair and new data within the recovery: the old flight
                // past SND.UNA SACKed, then each new segment but the first.
                l.ack(una, &[(una + mss, max0)], false, false);
                for _ in 0..24 {
                    l.drain();
                    let right = l.max();
                    if right > max0 + mss {
                        l.ack(una, &[(una + mss, max0), (max0 + mss, right)], false, false);
                    } else {
                        l.ack(una, &[(una + mss, max0)], false, false);
                    }
                }
                l.drain();
                let max1 = l.max();
                assert!(
                    max1 >= max0 + 5 * mss,
                    "{what}: new data in the old recovery ({} past recover)",
                    max1 - max0
                );
                let exit = {
                    let c = l.a.rows[0].incarnation.congestion;
                    // `recovery_ack` on the full ACK: cwnd deflates to ssthresh.
                    (c.ssthresh, c.ssthresh, c.mss)
                };
                // The full ACK: one past `recover`, SACKing three new
                // segments above the lost first one past it.
                let ack = recover + 1;
                l.ack(ack, &[(ack + mss, ack + 4 * mss)], false, false);
                assert_entry_facts(&l, ack, max1, 0, &what);
                let c = l.a.rows[0].incarnation.congestion;
                assert_eq!(
                    l.a.rows[0].recovery_exit,
                    Some(RecoveryExit {
                        cwnd: exit.0,
                        ssthresh: exit.1,
                        mss: exit.2
                    }),
                    "{what}: record the deflation before entering again"
                );
                // The old recovery exits with cwnd at ssthresh.
                assert!(exit.0 <= exit.1, "{what}: exit record");
                // The successive-loss rule against the exit values (the
                // re-entry is inside the window `finish_fast_recovery` sets).
                let cold = &l.a.rows[0].incarnation.send_cold;
                assert_eq!(cold.prev_loss_start, ack, "{what}: previous window start");
                if algorithm == Algorithm::Reno {
                    assert!(
                        c.cwnd <= (exit.0 / 2).max(exit.2),
                        "{what}: cwnd {} above half the exit cwnd {}",
                        c.cwnd,
                        exit.0
                    );
                }
                assert!(
                    c.ssthresh < exit.1 || exit.1 <= 2 * exit.2,
                    "{what}: ssthresh {} not below the exit ssthresh {}",
                    c.ssthresh,
                    exit.1
                );
            }
        }
    }
}

#[test]
fn sack_reentry_retransmits_the_new_una_first() {
    let mut link = Link::open(Algorithm::Reno, false);
    let mss = link.mss();
    link.grow(24);
    let una = link.una();
    link.write(60);
    link.drain();
    let flight_end = link.max();

    // Lose the first segment and use duplicate ACKs to send beyond the flight.
    for segments in 2..42 {
        let right = (una + segments * mss).min(flight_end);
        link.ack(una, &[(una + mss, right)], false, false);
        link.drain();
    }
    let row = link.a.rows[0].incarnation;
    assert_eq!(row.congestion.recovery, Recovery::Fast);
    let ack = row.congestion.recover + 1 + mss;
    let sack_start = ack + mss;
    let sack_end = link.max() - 3 * mss;
    assert!(sack_start < sack_end);

    // Repair the hole in the old episode, then leave it unacknowledged in the
    // new episode. The new episode starts retransmitting at the hole.
    link.ack(
        una,
        &[(una + mss, ack - mss), (sack_start, sack_end)],
        false,
        false,
    );
    link.drain();
    link.ack(ack, &[(sack_start, sack_end)], false, false);
    assert_eq!(
        link.a.rows[0].incarnation.congestion.recovery,
        Recovery::Fast
    );
    let sequence = loop {
        let (size, _) =
            crate::common::pull(&mut link.a, &mut link.out, link.now).expect("retransmission");
        if text_of(&link.out[..size]) > 0 {
            break u32::from_be_bytes(link.out[4..8].try_into().unwrap());
        }
    };
    assert_eq!(sequence, wire(ack));
}

/// Reno, ESTABLISHED, no ECN. A retransmission timeout
/// inside a SACK recovery sets the previous loss window (RFC 5681 section
/// 4.3 as `output.rs` and the endpoint log's `lossEpisode` both read it:
/// from `recover` + 1 to SND.MAX + the loss flight) and cwnd = 1 SMSS. A
/// partial ACK grows cwnd to 2 SMSS in slow start; one tiny new segment
/// after another goes out. The ACK one past `recover` then grows cwnd again
/// in `advance_una_inner` (slow start, to 3 SMSS) and enters SACK recovery
/// (three discontiguous SACKed octets above SND.UNA) inside that window:
/// `cap_successive_loss` halves the grown cwnd, 3 SMSS / 2. The endpoint
/// rule bounds it by `max (pc.cwnd / 2) SMSS` with `pc` the congestion
/// values recorded last, those of the partial ACK (2 SMSS): SMSS. So the
/// loss reaction after a log with no congestion record of the growth
/// breaks NoPendingEndpointObligations clause 9.
#[test]
fn growth_before_an_entry_inside_a_previous_loss_window_is_recorded() {
    let mut l = Link::open(Algorithm::Reno, false);
    let mss = l.mss();
    l.grow(20);
    let segments = l.a.rows[0].incarnation.congestion.cwnd / mss;
    l.write(segments);
    assert_eq!(l.drain(), segments);
    let una0 = l.una();
    l.ack(una0, &[(una0 + mss, una0 + 4 * mss)], false, false);
    assert_eq!(l.a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    assert_eq!(l.a.rows[0].recovery_exit, None, "the ACK did not advance");
    // The retransmission timeout inside the recovery.
    for _ in 0..4000 {
        l.now += 1;
        l.a.fire_timers(l.now);
        if l.a.rows[0].incarnation.congestion.recovery != Recovery::Fast {
            break;
        }
    }
    let c = l.a.rows[0].incarnation.congestion;
    assert_eq!(c.recovery, Recovery::Timeout);
    assert_eq!(c.cwnd, mss);
    let max_rto = l.max();
    assert_eq!(c.recover, max_rto - 1);
    let cold = l.a.rows[0].incarnation.send_cold;
    assert!(cold.prev_loss_end != 0);
    assert!(cold.prev_loss_start <= max_rto && max_rto < cold.prev_loss_end);
    l.drain();
    // A partial ACK: all but the last segment before the timeout.
    l.ack(max_rto - mss, &[], false, false);
    let partial = l.a.rows[0].incarnation.congestion;
    assert_eq!(partial.recovery, Recovery::None);
    assert_eq!(partial.cwnd, 2 * mss, "slow start after the timeout");
    assert!(partial.cwnd < partial.ssthresh);
    l.drain();
    // Six one-octet new segments.
    l.a.rows[0].set_nagle(false);
    for _ in 0..6 {
        assert_eq!(crate::common::row_send(&mut l.a, 0, &[0x5a]).unwrap(), 1);
        assert_eq!(l.drain(), 1);
    }
    let max = l.max();
    assert_eq!(max, max_rto + 6);
    let cold = l.a.rows[0].incarnation.send_cold;
    assert!(cold.prev_loss_start <= max_rto && max_rto < cold.prev_loss_end);
    // The ACK one past `recover`, SACKing octets 1, 3 and 5 after it.
    let ack = max_rto;
    l.ack(
        ack,
        &[(ack + 1, ack + 2), (ack + 3, ack + 4), (ack + 5, ack + 6)],
        false,
        false,
    );
    assert_entry_facts(&l, ack, max, 0, "re-entry after a timeout");
    let c = l.a.rows[0].incarnation.congestion;
    // The native cap: half the cwnd the ACK grew (2 SMSS + SMSS).
    assert_eq!(c.ssthresh, 2 * mss);
    assert_eq!(c.cwnd, (3 * mss / 2).max(mss));
    // The old trace omitted the ACK's growth before applying the loss cap.
    let bound = (partial.cwnd / 2).max(mss);
    assert!(
        c.cwnd > bound,
        "the previous ACK's cwnd gives the stale bound {bound}"
    );
    let entry = l.a.rows[0]
        .recovery_exit
        .expect("record the post-growth window before loss");
    assert_eq!(
        entry,
        RecoveryExit {
            cwnd: 3 * mss,
            ssthresh: partial.ssthresh,
            mss
        }
    );
    assert!(c.cwnd <= (entry.cwnd / 2).max(entry.mss));
}

/// Reno, ESTABLISHED. One duplicate ACK carrying three small
/// discontiguous SACK blocks above SND.UNA enters SACK recovery (RFC 6675
/// section 5: IsLost(HighACK + 1) by the count of discontiguous SACKed
/// sequences) and owes the first resend. A second duplicate ACK, before
/// anything is sent, SACKs the gaps between them: one run of 500 octets,
/// so IsLost(SND.UNA) is now false and only two duplicate ACKs have
/// arrived. The segment at SND.UNA still goes next: step (4.3) retransmits
/// "the first data segment presumed dropped" upon entering recovery, on
/// the evidence the entry had.
#[test]
fn sack_entry_first_resend_goes_after_the_runs_merge() {
    let mut link = Link::open(Algorithm::Reno, false);
    let mss = link.mss();
    link.grow(12);
    let una = link.una();
    link.write(10);
    link.drain();
    let b = una + mss;
    link.ack(
        una,
        &[(b, b + 100), (b + 200, b + 300), (b + 400, b + 500)],
        false,
        false,
    );
    assert_eq!(
        link.a.rows[0].incarnation.congestion.recovery,
        Recovery::Fast
    );
    link.ack(una, &[(b, b + 500)], false, false);
    let row = link.a.rows[0].incarnation;
    assert_eq!(row.congestion.duplicate_acks, 2);
    assert_eq!(format!("{:?}", row.resend), "First");
    let (size, _) = crate::common::pull(&mut link.a, &mut link.out, link.now).expect("a segment");
    let sequence = u32::from_be_bytes(link.out[4..8].try_into().unwrap());
    assert_eq!(sequence, wire(una));
    assert_eq!(text_of(&link.out[..size]) as u64, mss);
}
