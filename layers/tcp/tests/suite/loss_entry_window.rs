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

use crate::common::FireTimers;
use crate::common::Opens;
use fictionet_layer_tcp::{
    ACK, Algorithm, Arenas, Config, Conn, ECE, Ecn, Ends, FIN, Fin, Memory, NO_RESET, Owed, RESETS,
    Recovery, Run, Sack, State, Syns, Tcp, layout, lift_seq, runs_for, wire,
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

/// RFC 5681 section 3.1 equation 4.
fn loss_threshold(flight: u64, mss: u64) -> u64 {
    (flight / 2).max(2 * mss)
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
        self.segment(ack, sack, if ece { ACK | ECE } else { ACK }, &[]);
    }

    fn segment(&mut self, ack: u64, sack: &[(u64, u64)], flags: u8, text: &[u8]) {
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
            flags,
            window: row.incarnation.last_rx_ack_window,
            urgent: 0,
            options,
        };
        let header = segment::header_len(&BA, &seg, 0, text.len()).expect("header");
        let n = header + text.len();
        self.out[header..n].copy_from_slice(text);
        assert!(segment::write(&BA, &seg, &[], header, &mut self.out[..n]));
        self.now += self.step;
        self.a.take(&BA, &self.out[..n], Syns::Taken, self.now);
    }
}

/// The flight coverage behind the RFC 5681 section 4.3 budget: "the
/// number of segments transmitted in each RTT MUST be no more than half
/// the number of outstanding segments when the loss was detected." Every
/// outstanding data octet lies in a sent segment no longer than
/// `largest_flight_segment`, inside its first that many octets, so the
/// budget the third duplicate ACK sets from the flight is at most half
/// the distinct outstanding segment starts, also with segments of mixed
/// sizes.
#[test]
fn recovery_budget_is_at_most_half_the_outstanding_segment_starts() {
    let mut l = Link::open(Algorithm::Reno, false);
    let mss = l.mss();
    l.grow(10);
    l.a.rows[0].set_nagle(false);
    let sizes = [mss, 100, mss, 7, 300, mss, 1, 1, mss / 2, 2];
    // Every text segment A sends: its first octet (lifted) and its length.
    let mut sends: Vec<(u64, u64)> = Vec::new();
    for &size in &sizes {
        let data = vec![0x5a; size as usize];
        assert_eq!(
            crate::common::row_send(&mut l.a, 0, &data).unwrap(),
            data.len()
        );
        while let Some((n, _)) = crate::common::pull(&mut l.a, &mut l.out, l.now) {
            let p = &l.out[..n];
            let text = text_of(p) as u64;
            if text > 0 {
                let seq = u32::from_be_bytes([p[4], p[5], p[6], p[7]]);
                sends.push((lift_seq(l.a.rows[0].incarnation.send.una, seq), text));
            }
        }
    }
    let una = l.una();
    let max = l.a.rows[0].incarnation.send.max;
    assert_eq!(max - una, sizes.iter().sum::<u64>());
    let largest = l.a.rows[0].incarnation.send_cold.largest_flight_segment;
    assert_eq!(largest, mss);
    // The coverage: each outstanding data octet in a send at most
    // `largest` long, within its first `largest` octets.
    for k in una..max {
        assert!(
            sends
                .iter()
                .any(|&(at, text)| at <= k && k < at + text && text <= largest),
            "octet {k} is in no send at most {largest} long"
        );
    }
    // Three duplicate ACKs, SACKing the segments after the first.
    let first = una + sizes[0];
    for k in 1..=3 {
        let right = first + sizes[1..=k].iter().sum::<u64>();
        l.ack(una, &[(first, right)], false);
    }
    let row = &l.a.rows[0].incarnation;
    assert_eq!(row.congestion.recovery, Recovery::Fast);
    let mut starts: Vec<u64> = sends
        .iter()
        .filter(|&&(at, text)| at + text > una && at < max)
        .map(|&(at, _)| at)
        .collect();
    starts.sort_unstable();
    starts.dedup();
    assert_eq!(starts.len(), sizes.len());
    let budget = row.send_cold.ep_seg_budget;
    assert!(
        budget <= (starts.len() as u64 / 2).max(1),
        "budget {budget} above half of {} outstanding segments",
        starts.len()
    );
    let data_flight = max - una;
    assert_eq!(budget, (data_flight.div_ceil(largest) / 2).max(1));
}

/// A fast recovery that ended exactly at its recovery point leaves
/// SND.UNA = `recover` + 1, so the next third duplicate ACK does not cover
/// more than `recover` and fast retransmit does not start (RFC 6582
/// section 3.2 step 1). The Limited Transmit segments sent on the first
/// two duplicates are still outstanding when SACK then marks SND.UNA lost:
/// ssthresh is set from the FlightSize without them.
#[test]
fn limited_transmit_is_left_out_of_ssthresh_after_a_refused_third_duplicate() {
    let mut l = Link::open(Algorithm::Reno, false);
    let mss = l.mss();

    // A first loss episode over a flight that all fits in cwnd.
    l.grow(10);
    let initial = l.a.rows[0].incarnation.congestion.cwnd / mss;
    assert!(initial >= 8, "initial window of {initial} segments");
    l.write(initial);
    assert_eq!(l.drain(), initial);
    let una = l.una();
    let max = l.a.rows[0].incarnation.send.max;
    for k in 2..=4 {
        l.ack(una, &[(una + mss, una + k * mss)], false);
    }
    assert_eq!(l.a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    assert_eq!(l.a.rows[0].incarnation.congestion.recover, max - 1);
    assert!(l.drain() > 0, "the repair of SND.UNA");
    // The ACK of the whole flight, which ends the episode exactly at the
    // recovery point.
    l.ack(max, &[], false);
    let row = &l.a.rows[0];
    assert_eq!(row.incarnation.congestion.recovery, Recovery::None);
    assert_eq!(
        row.incarnation.send.una,
        row.incarnation.congestion.recover + 1
    );
    assert_eq!(row.incarnation.send_cold.limited_sent, 0);

    // A second flight of cwnd, and two Limited Transmit segments past it.
    l.write(64);
    l.drain();
    let una = l.una();
    let cwnd = l.a.rows[0].incarnation.congestion.cwnd;
    assert!(l.flight() >= cwnd);
    l.ack(una, &[(una + mss, una + 2 * mss)], false);
    assert_eq!(l.drain(), 1);
    l.ack(una, &[(una + mss, una + 3 * mss)], false);
    assert_eq!(l.drain(), 1);
    let row = &l.a.rows[0];
    let limited = row.incarnation.send_cold.limited_sent;
    assert_eq!(limited, 2 * mss);
    assert_eq!(row.incarnation.congestion.duplicate_acks, 2);
    let flight = l.flight();
    // RFC 5681 equation 4 without and with the Limited Transmit data.
    let expected = loss_threshold(flight - limited, mss);
    assert_ne!(expected, loss_threshold(flight, mss));

    // The third duplicate: three segments SACKed above SND.UNA.
    l.ack(una, &[(una + mss, una + 4 * mss)], false);
    let c = l.a.rows[0].incarnation.congestion;
    assert_eq!(c.duplicate_acks, 3);
    assert_eq!(c.recovery, Recovery::Fast);
    assert_eq!(c.ssthresh, expected);
    assert!(c.cwnd <= c.ssthresh);
}

#[test]
fn sack_loss_entry_marks_the_window_before_an_ecn_echo() {
    let mut l = Link::open(Algorithm::Reno, true);
    let mss = l.mss();
    l.write(64);
    l.grow(10);
    assert!(l.drain() >= 5);
    let una = l.una();
    let max = l.a.rows[0].incarnation.send.max;

    l.ack(una, &[(una + mss, una + 4 * mss)], false);
    let row = &l.a.rows[0].incarnation;
    assert_eq!(row.congestion.recovery, Recovery::Fast);
    assert_eq!(row.ecn.reduced_until, max);
    assert!(row.ecn.cwr_owed);

    l.drain();
    let before = l.a.rows[0].incarnation.congestion;
    l.ack(una, &[(una + mss, una + 5 * mss)], true);
    let row = &l.a.rows[0].incarnation;
    assert_eq!(row.ecn.reduced_until, max);
    assert_eq!(row.congestion.ssthresh, before.ssthresh);
    assert_eq!(row.congestion.cwnd, before.cwnd);
}

/// Witness for `peerFin_entry_marker_max` (TcpLayerTopCloseArrivePeerFinResidual):
/// an ACK that moves SND.UNA, carries the peer's FIN and enters SACK loss
/// recovery with ECN agreed leaves `reduced_until` at SND.MAX (RFC 3168
/// section 6.1.2), with and without ECN-Echo on the same ACK.
#[test]
fn advancing_ack_with_peer_fin_entering_sack_recovery_marks_snd_max() {
    for ece in [false, true] {
        let mut l = Link::open(Algorithm::Reno, true);
        let mss = l.mss();
        l.write(64);
        l.grow(10);
        assert!(l.drain() >= 6);
        let una = l.una();
        let max = l.a.rows[0].incarnation.send.max;
        let flags = if ece { ACK | ECE | FIN } else { ACK | FIN };
        l.segment(una + mss, &[(una + 2 * mss, una + 6 * mss)], flags, &[]);
        let row = &l.a.rows[0].incarnation;
        assert_eq!(row.state, State::CloseWait, "ece {ece}");
        assert!(row.recv.fin, "ece {ece}");
        assert_eq!(row.send.una, una + mss, "ece {ece}");
        assert_eq!(row.congestion.recovery, Recovery::Fast, "ece {ece}");
        assert_eq!(row.ecn.reduced_until, max, "ece {ece}");
        assert!(row.ecn.cwr_owed, "ece {ece}");
    }
}

/// Witness for `peerFin_nonAdv_entry_marker_max` (TcpLayerTopCloseArrivePeerFinResidual):
/// an ACK that does not move SND.UNA, carries the peer's FIN and enters SACK
/// loss recovery with ECN agreed leaves `reduced_until` at SND.MAX (RFC 3168
/// section 6.1.2), with and without ECN-Echo on the same ACK, and SND.UNA at
/// or below `recover`.
#[test]
fn duplicate_ack_with_peer_fin_entering_sack_recovery_marks_snd_max() {
    for ece in [false, true] {
        let mut l = Link::open(Algorithm::Reno, true);
        let mss = l.mss();
        l.write(64);
        l.grow(10);
        assert!(l.drain() >= 6);
        let una = l.una();
        let max = l.a.rows[0].incarnation.send.max;
        let flags = if ece { ACK | ECE | FIN } else { ACK | FIN };
        l.segment(una, &[(una + mss, una + 5 * mss)], flags, &[]);
        let row = &l.a.rows[0].incarnation;
        assert_eq!(row.state, State::CloseWait, "ece {ece}");
        assert!(row.recv.fin, "ece {ece}");
        assert_eq!(row.send.una, una, "ece {ece}");
        assert_eq!(row.congestion.recovery, Recovery::Fast, "ece {ece}");
        assert_eq!(row.ecn.reduced_until, max, "ece {ece}");
        assert!(row.ecn.cwr_owed, "ece {ece}");
        assert!(row.send.una <= row.congestion.recover, "ece {ece}");
    }
}

/// The data end `handle_ece` reads (`Sending::data_end`: SND.MAX, less one
/// once our FIN is sent).
fn data_end(l: &Link) -> u64 {
    let send = &l.a.rows[0].incarnation.send;
    match send.fin {
        Fin::Sent(_) => send.max - 1,
        _ => send.max,
    }
}

/// Witness for `peerFin_iss_lt_dataEnd` (TcpLayerTopCloseArrivePeerFinResidual):
/// on every open-data state the data end is past ISS (at least ISS + 1),
/// with our FIN queued, sent and in flight, and acknowledged: ESTABLISHED,
/// FIN-WAIT-1 (FIN sent behind text and FIN only), FIN-WAIT-2,
/// CLOSE-WAIT, CLOSING and LAST-ACK.
#[test]
fn data_end_is_past_iss_in_every_open_data_state() {
    let check = |l: &Link, state: State| {
        let row = &l.a.rows[0].incarnation;
        assert_eq!(row.state, state);
        assert!(row.send.iss < data_end(l), "{state:?}");
    };
    // ESTABLISHED with text in flight, then FIN-WAIT-1 with the FIN behind it.
    let mut l = Link::open(Algorithm::Reno, true);
    l.write(3);
    l.drain();
    check(&l, State::Established);
    l.a.rows[0].close().unwrap();
    l.drain();
    assert!(matches!(l.a.rows[0].incarnation.send.fin, Fin::Sent(_)));
    check(&l, State::FinWait1);
    // CLOSING: the peer's FIN before it acknowledges ours.
    let una = l.una();
    l.segment(una, &[], ACK | FIN, &[]);
    check(&l, State::Closing);
    // FIN-WAIT-1 with no text, then FIN-WAIT-2 once the FIN is acknowledged.
    let mut l = Link::open(Algorithm::Reno, true);
    l.a.rows[0].close().unwrap();
    l.drain();
    check(&l, State::FinWait1);
    let max = l.a.rows[0].incarnation.send.max;
    l.segment(max, &[], ACK, &[]);
    check(&l, State::FinWait2);
    // CLOSE-WAIT, then LAST-ACK with our FIN sent.
    let mut l = Link::open(Algorithm::Reno, true);
    let una = l.una();
    l.segment(una, &[], ACK | FIN, &[]);
    check(&l, State::CloseWait);
    l.a.rows[0].close().unwrap();
    l.drain();
    check(&l, State::LastAck);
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

/// RFC 5681 section 4.3: "the number of segments transmitted in each RTT
/// MUST be no more than half the number of outstanding segments when the
/// loss was detected." In a SACK recovery the sender sends a round of
/// segments in one millisecond. An ACK that covers the first of them but
/// none sent after it comes less than one RTT after those: the segments
/// sent from the second one on, up to that ACK and after it, stay within
/// the budget.
#[cfg(feature = "cubic")]
#[test]
fn an_ack_of_a_rounds_first_segment_does_not_reopen_the_round() {
    let mut l = Link::open(Algorithm::Cubic, false);
    let mss = l.mss();
    l.rtt = 50;
    l.write(256);
    l.grow(20);
    let flight = l.a.rows[0].incarnation.congestion.cwnd / mss;
    assert_eq!(l.drain(), flight);
    let una = l.una();
    let max = l.a.rows[0].incarnation.send.max;
    assert_eq!(max - una, flight * mss);
    // Segments 4 on arrived: 1 to 3 are lost (RFC 6675 IsLost).
    let blocks = [(una + 3 * mss, max)];
    l.now += l.rtt;
    l.ack(una, &blocks, false);
    let row = &l.a.rows[0].incarnation;
    assert_eq!(row.congestion.recovery, Recovery::Fast);
    let budget = row.send_cold.ep_seg_budget;
    assert!(budget >= 2);
    // One round, all in this millisecond: the repair of segment 1, then
    // what the next duplicate ACK, in the same millisecond, lets out.
    let mut round = l.drain();
    l.step = 0;
    for _ in 0..32 {
        l.ack(una, &blocks, false);
        round += l.drain();
    }
    l.step = 1;
    let row = &l.a.rows[0].incarnation;
    assert_eq!(round, budget, "the round is the whole budget");
    assert!(row.congestion.cwnd > row.congestion.ssthresh.min(budget * mss));
    // The repair of segment 1, the round's first, is acknowledged a
    // millisecond later; nothing sent after it is.
    l.ack(una + mss, &blocks, false);
    let more = l.drain();
    // The round's second segment went in the same millisecond as the
    // first, and nothing sent from it on is acknowledged: it, what followed
    // it in the round and what went after the ACK are in one RTT.
    assert!(
        round - 1 + more <= budget,
        "{} segments in the round of the second one, budget {budget}",
        round - 1 + more
    );
}

/// Fast recovery holds SND.UNA at or below `recover`.
fn assert_fast_una_le_recover(l: &Link, what: &str) {
    let row = &l.a.rows[0].incarnation;
    if row.congestion.recovery == Recovery::Fast {
        assert!(
            row.send.una <= row.congestion.recover,
            "{what}: SND.UNA {} above recover {} in fast recovery",
            row.send.una,
            row.congestion.recover
        );
    }
}

/// Witness for the `RowReads` clause `fast_una_le` (TcpLayerTopRowReads):
/// in fast recovery SND.UNA <= recover. Both
/// entries (the SACK loss entry, RFC 6675 section 5, and the third
/// duplicate ACK, RFC 5681 section 3.2 / RFC 6582 section 3.2) set
/// `recover` = SND.MAX - 1 with SND.MAX > SND.UNA; a partial ACK (at most
/// `recover`, including exactly `recover`) stays in fast recovery and a
/// full ACK (`recover` + 1) leaves it (RFC 6582 section 3.2 steps 3 and 5).
/// Also duplicate SACK ACKs inside the recovery, ECN-Echo on the partial
/// ACKs, the retransmission timeout inside the recovery, Reno and CUBIC,
/// ECN on and off.
#[test]
fn fast_recovery_keeps_snd_una_at_or_below_recover() {
    let mut algorithms = vec![Algorithm::Reno];
    #[cfg(feature = "cubic")]
    algorithms.push(Algorithm::Cubic);
    for &algorithm in &algorithms {
        for ecn in [false, true] {
            for sack_entry in [true, false] {
                let what = format!("{algorithm:?} ecn {ecn} sack entry {sack_entry}");
                let mut l = Link::open(algorithm, ecn);
                let mss = l.mss();
                l.write(64);
                l.grow(10);
                assert!(l.drain() >= 6, "{what}");
                let una = l.una();
                let max = l.a.rows[0].incarnation.send.max;
                if sack_entry {
                    l.ack(una, &[(una + mss, una + 5 * mss)], false);
                } else {
                    for _ in 0..3 {
                        l.ack(una, &[], false);
                        assert_fast_una_le_recover(&l, &what);
                    }
                }
                let row = &l.a.rows[0].incarnation;
                assert_eq!(row.congestion.recovery, Recovery::Fast, "{what}");
                assert_eq!(row.congestion.recover, max - 1, "{what}");
                assert!(row.send.una < max, "{what}");
                assert_fast_una_le_recover(&l, &what);
                // Duplicate SACK ACKs inside the recovery: the SACK entry
                // refuses a second entry, `recover` stays.
                l.drain();
                l.ack(una, &[(una + mss, una + 6 * mss)], false);
                assert_eq!(
                    l.a.rows[0].incarnation.congestion.recover,
                    max - 1,
                    "{what}"
                );
                assert_fast_una_le_recover(&l, &what);
                // Partial ACKs up to exactly `recover`, ECN-Echo on every
                // other one.
                let recover = max - 1;
                let mut ack = una + mss;
                let mut ece = false;
                while ack < recover {
                    l.drain();
                    l.ack(ack, &[], ece);
                    assert_eq!(
                        l.a.rows[0].incarnation.congestion.recovery,
                        Recovery::Fast,
                        "{what} partial ack {ack}"
                    );
                    assert_fast_una_le_recover(&l, &what);
                    ack += mss;
                    ece = !ece && ecn;
                }
                l.drain();
                l.ack(recover, &[], false);
                let row = &l.a.rows[0].incarnation;
                assert_eq!(
                    row.congestion.recovery,
                    Recovery::Fast,
                    "{what} ack = recover"
                );
                assert_eq!(row.send.una, recover, "{what} ack = recover");
                assert_fast_una_le_recover(&l, &what);
                // The full ACK, `recover` + 1, leaves fast recovery.
                l.drain();
                l.ack(recover + 1, &[], false);
                let row = &l.a.rows[0].incarnation;
                assert_ne!(row.congestion.recovery, Recovery::Fast, "{what} full ack");
                assert_fast_una_le_recover(&l, &what);
            }
            // The retransmission timeout inside a fast recovery.
            let what = format!("{algorithm:?} ecn {ecn} timeout");
            let mut l = Link::open(algorithm, ecn);
            let mss = l.mss();
            l.write(64);
            l.grow(10);
            assert!(l.drain() >= 6, "{what}");
            let una = l.una();
            l.ack(una, &[(una + mss, una + 5 * mss)], false);
            assert_eq!(
                l.a.rows[0].incarnation.congestion.recovery,
                Recovery::Fast,
                "{what}"
            );
            for _ in 0..4000 {
                l.now += 1;
                l.a.fire_timers(l.now);
                l.drain();
                assert_fast_una_le_recover(&l, &what);
                if l.a.rows[0].incarnation.congestion.recovery != Recovery::Fast {
                    break;
                }
            }
            assert_ne!(
                l.a.rows[0].incarnation.congestion.recovery,
                Recovery::Fast,
                "{what}"
            );
        }
    }
}

fn reenters_after_recovery_exit(algorithm: Algorithm, ecn: bool, state: State, text: &[u8]) {
    let mut link = Link::open(algorithm, ecn);
    // Keep unsent data in the queue so CUBIC is not application-limited.
    let mss = link.mss();
    for step in 0..5000 {
        let row = &link.a.rows[0];
        let queued = row.send_buffer.len as u64;
        let outstanding = row.incarnation.send.max - row.incarnation.send.una;
        if row.incarnation.congestion.cwnd < 20 * mss {
            if queued.saturating_sub(outstanding) < 2 * mss {
                link.write(row.incarnation.congestion.cwnd / mss + 4);
            }
        } else if queued == 0 && outstanding == 0 {
            break;
        }
        link.drain();
        let max = link.a.rows[0].incarnation.send.max;
        if link.una() < max {
            link.ack((link.una() + mss).min(max), &[], false);
        }
        assert!(step < 4999, "slow start stalled");
    }
    if state == State::CloseWait {
        link.segment(link.una(), &[], FIN | ACK, &[]);
        link.drain();
    }
    link.write(90);
    link.drain();
    if state == State::FinWait1 {
        link.a.rows[0].close().unwrap();
        link.drain();
    }

    let una = link.una();
    let recover_end = link.a.rows[0].incarnation.send.max;
    link.ack(una, &[(una + mss, recover_end)], false);
    assert_eq!(
        link.a.rows[0].incarnation.congestion.recovery,
        Recovery::Fast
    );
    link.drain();
    for _ in 0..40 {
        if link.a.rows[0].incarnation.send.max >= recover_end + 4 * mss {
            break;
        }
        link.ack(una, &[(una + mss, recover_end)], false);
        link.drain();
    }
    let before = link.a.rows[0].incarnation;
    assert!(before.send.max >= recover_end + 4 * mss);
    assert_eq!(before.congestion.recover, recover_end - 1);

    link.segment(
        recover_end,
        &[(recover_end + mss, recover_end + 4 * mss)],
        FIN | ACK,
        text,
    );
    let row = &link.a.rows[0];
    assert_eq!(row.incarnation.send.una, recover_end);
    assert_eq!(row.incarnation.congestion.recovery, Recovery::Fast);
    assert_eq!(
        row.incarnation.congestion.recover,
        row.incarnation.send.max - 1
    );
    assert_eq!(
        row.recovery_exit,
        Some(fictionet_layer_tcp::RecoveryExit {
            cwnd: before.congestion.ssthresh,
            ssthresh: before.congestion.ssthresh,
            mss,
        })
    );

    link.ack(recover_end, &[], false);
    assert_eq!(link.a.rows[0].recovery_exit, None);
}

#[test]
fn a_repairing_fin_records_the_exit_before_reentering_recovery() {
    let algorithms = [
        Algorithm::Reno,
        #[cfg(feature = "cubic")]
        Algorithm::Cubic,
    ];
    for algorithm in algorithms {
        reenters_after_recovery_exit(algorithm, false, State::Established, &[]);
        reenters_after_recovery_exit(algorithm, true, State::Established, &[]);
        reenters_after_recovery_exit(algorithm, false, State::CloseWait, &[]);
        reenters_after_recovery_exit(algorithm, true, State::FinWait1, &[]);
        reenters_after_recovery_exit(algorithm, false, State::Established, b"hello");
    }
}

/// Witness for the QUESTION on `same_ack_marker_quiet_new`
/// (TcpLayerTopDataGeneralGoSameAckFields): in SACK loss recovery a
/// duplicate ACK with ECN-Echo inside the reduced window (SND.UNA <
/// `reduced_until`, so `handle_ece` returns at its guard) still lowers cwnd:
/// `sack_recovery` holds cwnd to ssthresh plus the flight not in the pipe
/// (`congestion::sack_window`, RFC 6675 section 5), and a lost segment
/// retransmitted after the previous ACK raised the pipe. The endpoint log's
/// `lastReductionOffset` counts that record as a new reduction (it answers a
/// processed ECN-Echo, `congestionSignal`, and is no `isRecoveryDeflation`,
/// which needs an ACK of new data).
#[test]
fn ece_duplicate_ack_in_sack_recovery_lowers_cwnd() {
    let mut l = Link::open(Algorithm::Reno, true);
    let mss = l.mss();
    l.grow(16);
    let w = l.a.rows[0].incarnation.congestion.cwnd / mss;
    l.write(w);
    l.drain();
    let una = l.una();
    let max = l.a.rows[0].incarnation.send.max;
    let segs = (max - una) / mss;
    let top = una + (3 * segs / 4) * mss;
    l.ack(una, &[(top, max)], false);
    assert_eq!(l.a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    // cwnd grows to the scoreboard's bound and stays there.
    for _ in 0..60 {
        l.drain();
        l.ack(una, &[(top, max)], false);
    }
    // A retransmitted segment is SACKed: one segment of room, one more lost
    // segment goes out, and the next duplicate ACK, with ECN-Echo, lowers
    // cwnd.
    l.drain();
    l.ack(una, &[(una + mss, una + 2 * mss), (top, max)], false);
    assert_eq!(l.drain(), 1);
    let before = l.a.rows[0].incarnation.congestion.cwnd;
    l.ack(una, &[(una + mss, una + 2 * mss), (top, max)], true);
    let row = &l.a.rows[0].incarnation;
    assert_eq!(row.congestion.recovery, Recovery::Fast);
    assert_eq!(row.send.una, una);
    assert!(
        row.send.una < row.ecn.reduced_until,
        "inside the reduced window"
    );
    assert!(
        row.congestion.cwnd < before,
        "cwnd {} not below {before}",
        row.congestion.cwnd
    );
}
