//! Native witnesses for the timer invariant of the Lean field
//! `EmitTouchedResidual.retrans_timer_ge_lastSend`: after every send of the
//! octet at SND.UNA, the retransmission deadline is at least the time of
//! that send plus the RTO. Linux keeps it by rearming the timer whenever it
//! retransmits the head of the queue (`tcp_xmit_retransmit_queue`,
//! `tcp_retransmit_skb` then `tcp_reset_xmit_timer(ICSK_TIME_RETRANS)`), by
//! `tcp_event_new_data_sent` for new data, and by `tcp_send_probe0` arming
//! `ICSK_TIME_PROBE0` (a zero-window probe is never under a retransmission
//! deadline there: `tcp_check_probe_timer` arms probe0 only with nothing in
//! flight).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::Opens;
use crate::common::row_set;
use fictionet_layer_tcp::{
    ACK, Arenas, Config, Conn, ECE, Ecn, Ends, Fin, Memory, NO_RESET, Owed, RESETS, Run, SYN,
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
const MSS: u64 = 536;
const PEER_ISS: u64 = 5_000_000;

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

/// One send of the octet at SND.UNA and the timer state right after it.
#[derive(Debug, Clone, Copy)]
struct UnaSend {
    at: u64,
    len: usize,
    deadline: u64,
    rto: u64,
}

impl UnaSend {
    fn holds(&self) -> bool {
        self.deadline >= self.at.saturating_add(self.rto)
    }
}

/// A host under test with a hand-driven peer.
struct Rig {
    a: Host,
    out: Vec<u8>,
    sends: Vec<UnaSend>,
    /// Every segment A sent that occupies sequence space: absolute start,
    /// octets occupied (text, SYN and FIN), send time and the RTO right after.
    occupying: Vec<(u64, u64, u64, u64)>,
    now: u64,
}

impl Rig {
    fn new(ecn: bool, window: u16) -> Self {
        let mut a = host(1 << 16, 21);
        let mut out = vec![0u8; 70000];
        a.connect(
            0,
            Ends {
                network: AB,
                local_port: 10000,
                remote_port: 20000,
            },
            1,
        )
        .unwrap();
        a.rows[0].set_timestamps(false);
        a.rows[0].set_ecn(ecn);
        crate::common::pull(&mut a, &mut out, 1).expect("SYN");
        let iss = a.rows[0].incarnation.send.iss;
        let flags = SYN | ACK | if ecn { ECE } else { 0 };
        let mut rig = Self {
            a,
            out,
            sends: Vec::new(),
            occupying: Vec::new(),
            now: 1,
        };
        rig.peer_segment(iss + 1, flags, window, 2, PEER_ISS);
        rig.drain(2);
        let row = &rig.a.rows[0].incarnation;
        assert_eq!(row.state, State::Established);
        assert_eq!(row.agreed.ecn == Ecn::On, ecn);
        // One segment goes and is acknowledged, so SND.UNA is past `recover`
        // and three duplicate ACKs can start fast retransmit (RFC 6582).
        crate::common::row_send(&mut rig.a, 0, &[1u8; 536]).unwrap();
        rig.drain(2);
        rig.ack(rig.max(), 0, window, 2);
        rig.drain(2);
        assert_eq!(rig.una(), rig.max());
        rig.sends.clear();
        rig
    }

    fn row(&self) -> &Conn<Vec<u8>, Vec<Run>> {
        &self.a.rows[0]
    }

    fn una(&self) -> u64 {
        self.row().incarnation.send.una
    }

    fn max(&self) -> u64 {
        self.row().incarnation.send.max
    }

    fn deadline(&self) -> u64 {
        self.row().incarnation.timers.retransmit
    }

    fn peer_segment(&mut self, ack: u64, flags: u8, window: u16, now: u64, seq: u64) {
        let seg = Outgoing {
            source_port: 20000,
            destination_port: 10000,
            sequence: wire(seq),
            acknowledgment: wire(ack),
            flags,
            window,
            urgent: 0,
            options: Summary::absent(),
        };
        let n = segment::header_len(&BA, &seg, 0, 0).expect("header");
        assert!(segment::write(&BA, &seg, &[], n, &mut self.out[..n]));
        let rto = self.row().rto_ms();
        self.a.take(&BA, &self.out[..n], Syns::Taken, now);
        // A fresh RTT sample (or the RFC 6298 5.7 reset) governs every
        // later retransmission (the spec's `lastSend` takes the new RTO).
        let rto_now = self.row().rto_ms();
        if rto_now != rto {
            for e in &mut self.occupying {
                e.3 = rto_now;
            }
        }
        self.now = self.now.max(now);
        self.check();
    }

    /// The invariants the Lean proof of `retrans_timer_ge_lastSend` needs,
    /// checked on the row after every step:
    /// - RFC 6298 5.1: with data outstanding (and no ECN hold) the
    ///   retransmission timer runs, unless the clock is so close to the
    ///   horizon that `now + RTO` saturates;
    /// - the ECN hold (RFC 3168 6.1.2) is never set in SYN-SENT or
    ///   SYN-RECEIVED;
    /// - a FIN that went sits below SND.MAX;
    /// - the field itself: the deadline is at least the last send of the
    ///   octet at SND.UNA plus the RTO of that send.
    fn check(&self) {
        let inc = &self.row().incarnation;
        let (una, max) = (inc.send.una, inc.send.max);
        let live = !matches!(inc.state, State::Closed | State::Listen);
        let timer = inc.timers.retransmit;
        if live && una < max && !inc.ecn.timer_hold {
            assert!(
                timer != fictionet_layer_tcp::FAR
                    || self.now.saturating_add(self.row().rto_ms()) == fictionet_layer_tcp::FAR,
                "timer FAR with data outstanding, no hold, clock {} not saturated: {:?}",
                self.now,
                inc.state
            );
        }
        if matches!(inc.state, State::SynSent | State::SynReceived) {
            assert!(!inc.ecn.timer_hold, "ECN hold in {:?}", inc.state);
        }
        if let Fin::Sent(at) = inc.send.fin {
            assert!(at < max, "FIN at {at} not below SND.MAX {max}");
        }
        if live
            && una < max
            && timer != fictionet_layer_tcp::FAR
            && let Some(&(seq, occ, t, rto)) = self
                .occupying
                .iter()
                .rev()
                .find(|&&(seq, occ, _, _)| seq <= una && una < seq + occ)
        {
            assert!(
                timer >= t.saturating_add(rto),
                "{:?} rto now {} deadline {timer} below the last send of SND.UNA {una} (seq {seq} len {occ}) at {t} plus RTO {rto}",
                self.occupying
                    .iter()
                    .map(|&(s, o, t, r)| (s - inc.send.iss, o, t, r))
                    .collect::<Vec<_>>(),
                self.row().rto_ms()
            );
        }
    }

    /// An ACK from the peer for everything up to `ack` (an absolute
    /// sequence number).
    fn ack(&mut self, ack: u64, flags: u8, window: u16, now: u64) {
        self.peer_segment(ack, ACK | flags, window, now, PEER_ISS + 1);
    }

    /// Pulls everything A has to send at `now`, recording each segment that
    /// carries the octet at SND.UNA with the retransmission deadline right
    /// after it. Answers the sequence offsets (from the start of the data)
    /// and lengths of all segments.
    fn drain(&mut self, now: u64) -> Vec<(u64, usize)> {
        let mut all = Vec::new();
        loop {
            let una = self.una();
            let Some((n, net)) = crate::common::pull(&mut self.a, &mut self.out, now) else {
                return all;
            };
            let seg = segment::decode(&net, &self.out[..n]).expect("segment");
            let len = n - usize::from(seg.fields.data_offset) * 4;
            let seq = u64::from(seg.fields.sequence);
            all.push((seq, len));
            self.now = self.now.max(now);
            let flags = seg.fields.flags;
            let occ = len as u64
                + u64::from(flags & SYN != 0)
                + u64::from(flags & fictionet_layer_tcp::FIN != 0);
            if occ > 0 {
                let off = (seq.wrapping_sub(una) & 0xffff_ffff) as u32 as i32;
                let abs = (una as i64 + i64::from(off)) as u64;
                self.occupying.push((abs, occ, now, self.row().rto_ms()));
            }
            if len > 0 && seq == (una & 0xffff_ffff) {
                self.sends.push(UnaSend {
                    at: now,
                    len,
                    deadline: self.deadline(),
                    rto: self.row().rto_ms(),
                });
            }
            self.check();
        }
    }

    fn last(&self) -> UnaSend {
        *self.sends.last().expect("a send of SND.UNA")
    }
}

/// A zero-window retransmission is paced by the retransmit timer while
/// data remains outstanding. A delayed send rearms from the wire send time.
#[test]
fn a_zero_window_retransmission_uses_the_retransmit_timer_with_data_in_flight() {
    let mut r = Rig::new(false, 8 * 536);
    crate::common::row_send(&mut r.a, 0, &vec![7u8; 4 * 536]).unwrap();
    r.drain(3);
    let una = r.una();
    assert!(r.max() - una >= 3 * MSS, "a flight of segments");
    r.ack(una + MSS, 0, 0, 4);
    r.drain(4);
    assert_eq!(r.row().incarnation.send.window, 0);

    let due = r.deadline();
    r.drain(due);
    let probe = r.last();
    assert_eq!(probe.at, due);
    assert_eq!(probe.len, 1, "the timeout resends one octet");
    assert!(probe.holds(), "RTO probe: {probe:?}");

    let una = r.una();
    r.ack(una + MSS, 0, 0, due + 1);
    r.drain(due + 1);
    let una = r.una();
    r.ack(una + MSS, 0, 0, due + 200);
    r.drain(due + 200);
    assert_eq!(r.row().incarnation.send.window, 0);
    assert_eq!(r.row().incarnation.timers.persist, u64::MAX);
    assert!(r.una() < r.max());

    let due = r.deadline();
    assert!(due < u64::MAX, "the retransmission timer is armed");
    assert!(
        r.drain(due - 1).is_empty(),
        "no probe before retransmit is due"
    );
    r.a.rows[0].tick(due);
    assert_eq!(r.row().incarnation.timers.persist, u64::MAX);
    r.drain(due + 10);
    let probe = r.last();
    assert_eq!(probe.at, due + 10);
    assert_eq!(probe.len, 1, "a zero-window retransmission");
    assert!(probe.holds(), "delayed RTO probe: {probe:?}");
    assert_eq!(r.row().incarnation.timers.persist, u64::MAX);
}

/// A fast retransmission can go while an ECN timer hold blocks new data.
/// It must leave at least one full RTO before the hold can expire.
#[test]
fn a_fast_retransmission_of_snd_una_under_the_ecn_hold_keeps_the_deadline_a_full_rto_out() {
    let mut r = Rig::new(true, 8 * 536);
    crate::common::row_send(&mut r.a, 0, &[7u8; 536]).unwrap();
    r.drain(3);
    // The timeout brings cwnd to one segment and resends the segment; its
    // ACK does not raise cwnd.
    let due = r.deadline();
    r.drain(due);
    assert!(r.last().holds(), "RTO resend: {:?}", r.last());
    r.ack(r.max(), 0, 8 * 536, due + 10);
    r.drain(due + 10);
    // Two fresh segments, then more text. An ECN-Echo for them lowers cwnd
    // to one segment and one new segment goes. A second ECN-Echo, for that
    // segment, finds cwnd at one segment: the hold starts.
    crate::common::row_send(&mut r.a, 0, &vec![8u8; 2000]).unwrap();
    r.drain(due + 20);
    // The ACKs come 800 ms after the segments they cover: the RTO rises
    // above the 1000 ms the persist timer runs with an open window.
    let t1 = due + 820;
    r.ack(r.max(), ECE, 8 * 536, t1);
    r.drain(t1);
    assert_eq!(r.row().incarnation.congestion.cwnd, MSS);
    assert!(r.max() > r.una(), "a fresh segment is in flight");
    let t2 = t1 + 800;
    let held_una = r.una();
    let held_max = r.max();
    r.ack(held_una, ECE, 8 * 536, t2);
    r.drain(t2);
    assert!(r.row().incarnation.ecn.timer_hold, "the ECN hold is set");
    assert_eq!(
        r.una(),
        held_una,
        "the outstanding segment is still unacknowledged"
    );
    assert_eq!(r.max(), held_max, "new data stays blocked during the hold");
    assert!(r.max() > r.una(), "a segment is in flight");
    // Duplicate ACKs for the outstanding segment trigger fast retransmit.
    let t3 = t2 + 400;
    assert!(t3 < r.deadline(), "the hold's deadline is still ahead");
    let una = r.una();
    for _ in 0..3 {
        r.ack(una, 0, 8 * 536, t3);
        r.drain(t3);
    }
    assert!(
        r.sends.iter().any(|s| s.at == t3),
        "the oldest segment is resent on the third duplicate ACK"
    );
    let resend = r.last();
    assert!(r.row().incarnation.ecn.timer_hold);
    assert!(
        resend.holds(),
        "fast retransmission of SND.UNA at {} with the deadline at {} (RTO {})",
        resend.at,
        resend.deadline,
        resend.rto
    );
}

/// Other paths that send SND.UNA, all of which keep the invariant: the
/// timeout resend, the resend of the new SND.UNA on a partial ACK in fast
/// recovery, and the fast retransmission with the window open and no hold.
#[test]
fn the_other_sends_of_snd_una_keep_the_retransmission_deadline_a_full_rto_out() {
    let mut r = Rig::new(false, 8 * 536);
    crate::common::row_send(&mut r.a, 0, &vec![7u8; 6 * 536]).unwrap();
    r.drain(3);
    let una = r.una();
    // Fast retransmission on three duplicate ACKs.
    for _ in 0..3 {
        r.ack(una, 0, 8 * 536, 40);
        r.drain(40);
    }
    assert!(r.sends.iter().any(|s| s.at == 40), "fast retransmission");
    // A partial ACK in fast recovery resends the new SND.UNA.
    r.ack(una + MSS, 0, 8 * 536, 90);
    r.drain(90);
    assert!(r.sends.iter().any(|s| s.at == 90), "partial-ACK resend");
    // The timeout resend, twice.
    for _ in 0..2 {
        let due = r.deadline();
        r.drain(due);
        assert_eq!(r.last().at, due);
    }
    for s in &r.sends {
        assert!(s.holds(), "{s:?}");
    }
}

fn ecn_one_segment_with_empty_flight(window: u16) -> (Rig, u64) {
    let mut r = Rig::new(true, window);
    let mut t = 10;
    row_set(
        &mut r.a,
        0,
        fictionet_interface_streams::tcp::TcpSetting::Nagle(false),
    );
    while r.row().incarnation.congestion.cwnd / 2 > MSS {
        crate::common::row_send(&mut r.a, 0, &[7]).unwrap();
        r.drain(t);
        r.ack(r.max(), ECE, window, t + 5);
        r.drain(t + 5);
        t += 10;
        assert!(!r.row().incarnation.ecn.timer_hold);
    }

    // Cut to one segment, then acknowledge another octet without increasing cwnd.
    let una = r.una();
    crate::common::row_send(&mut r.a, 0, &[7]).unwrap();
    r.drain(t);
    r.ack(una, ECE, window, t + 5);
    r.drain(t + 5);
    assert_eq!(r.row().incarnation.congestion.cwnd, MSS);
    crate::common::row_send(&mut r.a, 0, &[7]).unwrap();
    r.drain(t + 6);
    assert_eq!(r.max(), una + 2);
    r.ack(una + 2, ECE, window, t + 8);
    r.drain(t + 8);
    assert_eq!(r.una(), r.max());
    (r, t + 10)
}

#[test]
fn a_deferred_first_fin_waits_for_the_ecn_hold_and_gets_a_full_rto() {
    let window = 8 * 536;
    let (mut r, deferred) = ecn_one_segment_with_empty_flight(window);
    r.a.rows[0].close().unwrap();
    assert!(crate::common::prepare(&mut r.a, deferred).is_some());
    r.a.deferred_chosen(deferred);
    let una = r.una();
    let held = deferred + 100;
    r.ack(una, ECE, window, held);
    assert!(r.row().incarnation.ecn.timer_hold);
    let old_deadline = r.deadline();
    let before_deadline = held + 500;
    assert!(before_deadline < old_deadline);

    while let Some((len, net)) = crate::common::pull(&mut r.a, &mut r.out, before_deadline) {
        let segment = segment::decode(&net, &r.out[..len]).expect("segment");
        assert_eq!(
            segment.fields.flags & fictionet_layer_tcp::FIN,
            0,
            "a new FIN went before the ECN hold expired"
        );
    }
    assert_eq!(r.max(), una);
    assert!(r.row().incarnation.ecn.timer_hold);
    assert_eq!(r.deadline(), old_deadline);

    let (len, net) = crate::common::pull(&mut r.a, &mut r.out, old_deadline).expect("first FIN");
    let fin = segment::decode(&net, &r.out[..len]).expect("first FIN");
    assert_ne!(fin.fields.flags & fictionet_layer_tcp::FIN, 0);
    assert_eq!(fin.fields.sequence, wire(una));
    assert_eq!(r.max(), una + 1);
    assert!(!r.row().incarnation.ecn.timer_hold);
    assert_eq!(r.deadline(), old_deadline.saturating_add(r.row().rto_ms()));
}

#[test]
fn a_deferred_zero_window_probe_waits_for_the_ecn_hold_and_gets_a_full_rto() {
    let (mut r, t) = ecn_one_segment_with_empty_flight(8 * 536);
    let una = r.una();
    r.ack(una, 0, 0, t);
    crate::common::row_send(&mut r.a, 0, &[9; 100]).unwrap();
    assert!(r.drain(t).is_empty());
    let deferred = r.row().incarnation.timers.persist;
    assert!(crate::common::prepare(&mut r.a, deferred).is_some());
    r.a.deferred_chosen(deferred);
    let held = deferred + 100;
    r.ack(una, ECE, 0, held);
    assert!(r.row().incarnation.ecn.timer_hold);
    let deadline = r.deadline();
    let before_deadline = held + 1;
    assert!(before_deadline < deadline);

    assert_eq!(
        r.drain(before_deadline)
            .iter()
            .map(|&(_, len)| len)
            .sum::<usize>(),
        0,
        "the first probe went before hold expiry"
    );
    assert_eq!(r.una(), r.max());
    assert!(r.row().incarnation.ecn.timer_hold);
    assert_eq!(r.deadline(), deadline);

    assert_eq!(r.drain(deadline), [(u64::from(wire(una)), 1)]);
    assert_eq!(r.max(), una + 1);
    assert!(!r.row().incarnation.ecn.timer_hold);
    let retry = deadline.saturating_add(r.row().rto_ms());
    assert_eq!(r.deadline(), retry);
    assert!(r.drain(retry - 1).is_empty());
    assert_eq!(r.drain(retry), [(u64::from(wire(una)), 1)]);
}

/// The case the Lean field `retrans_timer_ge_lastSend` could not rule out:
/// data outstanding, no ECN hold, the clock far from the horizon, the FIN
/// queued with the row ready, and a send that occupies sequence space above
/// SND.UNA. The row never reaches it with the retransmission timer stopped
/// (`check` asserts that after every step): every send that occupies new
/// space with the timer stopped arms it (output.rs `rearm`), and the timer
/// stops only when SND.UNA reaches SND.MAX (arrive.rs `syn_acked`,
/// `advance_una_inner`, the hold expiry in `tick`). The RTO also rises by
/// backoff and falls again by a fresh sample before the later sends.
#[test]
fn a_queued_fin_with_data_outstanding_never_stops_the_retransmission_timer() {
    for window in [2 * 536, 8 * 536] {
        let mut r = Rig::new(false, window);
        crate::common::row_send(&mut r.a, 0, &vec![7u8; 6 * 536]).unwrap();
        r.drain(3);
        assert!(r.una() < r.max());
        r.a.rows[0].close().unwrap();
        assert_eq!(r.row().incarnation.send.fin, Fin::Queued);
        r.drain(4);
        // A timeout backs the RTO off; the resend's ACK gives no sample (Karn).
        let due = r.deadline();
        r.drain(due);
        let una = r.una();
        r.ack(una + MSS, 0, window, due + 30);
        r.drain(due + 30);
        // Fresh segments above SND.UNA, then ACKs with samples.
        let mut t = due + 60;
        while r.una() < r.max() {
            let una = r.una();
            let step = (r.max() - una).min(MSS);
            r.ack(una + step, 0, window, t);
            r.drain(t);
            t += 30;
        }
        assert!(matches!(r.row().incarnation.send.fin, Fin::Sent(_)));
    }
}

/// The same with ECN on: cwnd at one segment, data in flight, CLOSE queues
/// the FIN, an ECN-Echo starts the hold with data outstanding, and the hold
/// ends at the deadline with the timeout resend.
#[test]
fn a_queued_fin_under_the_ecn_hold_keeps_the_retransmission_timer_running() {
    let window = 8 * 536;
    let (mut r, t) = ecn_one_segment_with_empty_flight(window);
    crate::common::row_send(&mut r.a, 0, &vec![7u8; 3 * 536]).unwrap();
    r.drain(t);
    assert!(r.una() < r.max(), "a segment in flight");
    r.a.rows[0].close().unwrap();
    let una = r.una();
    r.ack(una, ECE, window, t + 100);
    r.drain(t + 100);
    assert!(
        r.row().incarnation.ecn.timer_hold,
        "the hold with data outstanding"
    );
    assert!(r.una() < r.max());
    let mut now = t + 100;
    while r.una() < r.max() {
        let due = r.deadline();
        assert!(due > now);
        r.drain(due);
        now = due + 5;
        let una = r.una();
        r.ack(una + MSS.min(r.max() - una), 0, window, now);
        r.drain(now);
    }
    assert!(matches!(r.row().incarnation.send.fin, Fin::Sent(_)));
}

/// A timeout at a clock where `now + RTO` saturates leaves the retransmission
/// timer at FAR with data outstanding: a running timer, not a stopped one. The
/// resend at SND.UNA then continues the stall: it keeps the timeout count and
/// the stall's start (`RowRecovery.retrans_origin_sync`).
#[test]
fn a_late_clock_resend_keeps_the_timeout_count() {
    let mut r = Rig::new(false, 8 * 536);
    crate::common::row_send(&mut r.a, 0, &vec![7u8; 2 * 536]).unwrap();
    r.drain(3);
    assert!(r.una() < r.max());
    let late = u64::MAX - 10;
    r.a.rows[0].tick(late);
    let after_tick = r.row().incarnation.retrans.retransmissions;
    let since = r.row().incarnation.retrans.una_since;
    assert!(after_tick >= 1);
    assert_eq!(r.deadline(), fictionet_layer_tcp::FAR);
    assert!(!r.drain(late).is_empty());
    assert_eq!(r.row().incarnation.retrans.retransmissions, after_tick);
    assert_eq!(r.row().incarnation.retrans.una_since, since);
}

/// Witness for `RowRecovery.retrans_origin_sync` under the ECN hold at a late
/// clock: the hold's deadline `now + RTO` saturates to FAR with a segment
/// outstanding, and a fast retransmission of SND.UNA then finds the timer at
/// FAR. The stall of SND.UNA goes on (no ACK moved SND.UNA and no timeout
/// fired), so its start stays where the ACK that made it SND.UNA put it.
#[test]
fn a_late_clock_resend_under_the_ecn_hold_keeps_the_stall_start() {
    let mut r = Rig::new(true, 8 * 536);
    let base = u64::MAX - 3500;
    crate::common::row_send(&mut r.a, 0, &[7u8; 536]).unwrap();
    r.drain(base);
    let due = r.deadline();
    r.drain(due);
    r.ack(r.max(), 0, 8 * 536, due + 10);
    r.drain(due + 10);
    crate::common::row_send(&mut r.a, 0, &vec![8u8; 2000]).unwrap();
    r.drain(due + 20);
    let t1 = due + 820;
    r.ack(r.max(), ECE, 8 * 536, t1);
    r.drain(t1);
    assert_eq!(r.row().incarnation.congestion.cwnd, MSS);
    assert!(r.max() > r.una(), "a fresh segment is in flight");
    let t2 = t1 + 800;
    let held_una = r.una();
    r.ack(held_una, ECE, 8 * 536, t2);
    r.drain(t2);
    assert!(r.row().incarnation.ecn.timer_hold, "the ECN hold is set");
    assert_eq!(r.una(), held_una);
    assert!(r.max() > r.una(), "a segment is in flight");
    assert_eq!(
        r.deadline(),
        fictionet_layer_tcp::FAR,
        "the hold's deadline saturated"
    );
    let since = r.row().incarnation.retrans.una_since;
    let count = r.row().incarnation.retrans.retransmissions;
    let t3 = t2 + 400;
    let una = r.una();
    for _ in 0..3 {
        r.ack(una, 0, 8 * 536, t3);
        r.drain(t3);
    }
    assert!(
        r.sends.iter().any(|s| s.at == t3),
        "the oldest segment is resent on the third duplicate ACK"
    );
    assert_eq!(r.una(), una);
    assert_eq!(r.row().incarnation.retrans.retransmissions, count);
    assert_eq!(
        r.row().incarnation.retrans.una_since,
        since,
        "the resend of SND.UNA restarted the stall (since {since}, t3 {t3})"
    );
}
