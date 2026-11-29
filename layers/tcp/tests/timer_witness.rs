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

use fictionet_layer_tcp::{
    ACK, Arenas, Config, Conn, ECE, Ecn, Ends, Memory, NO_RESET, Owed, RESETS, Run, SYN, State,
    Syns, Tcp, layout, runs_for, wire,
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
        a.pull(&mut out, 1).expect("SYN");
        let iss = a.rows[0].incarnation.send.iss;
        let flags = SYN | ACK | if ecn { ECE } else { 0 };
        let mut rig = Self {
            a,
            out,
            sends: Vec::new(),
        };
        rig.peer_segment(iss + 1, flags, window, 2, PEER_ISS);
        rig.drain(2);
        let row = &rig.a.rows[0].incarnation;
        assert_eq!(row.state, State::Established);
        assert_eq!(row.agreed.ecn == Ecn::On, ecn);
        // One segment goes and is acknowledged, so SND.UNA is past `recover`
        // and three duplicate ACKs can start fast retransmit (RFC 6582).
        rig.a.rows[0].send(&[1u8; 536]).unwrap();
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
        self.a.take(&BA, &self.out[..n], Syns::Taken, now);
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
            let Some((n, net)) = self.a.pull(&mut self.out, now) else {
                return all;
            };
            let seg = segment::decode(&net, &self.out[..n]).expect("segment");
            let len = n - usize::from(seg.fields.data_offset) * 4;
            let seq = u64::from(seg.fields.sequence);
            all.push((seq, len));
            if len > 0 && seq == (una & 0xffff_ffff) {
                self.sends.push(UnaSend {
                    at: now,
                    len,
                    deadline: self.deadline(),
                    rto: self.row().rto_ms(),
                });
            }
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
    r.a.rows[0].send(&vec![7u8; 4 * 536]).unwrap();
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
    r.a.rows[0].send(&[7u8; 536]).unwrap();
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
    r.a.rows[0].send(&vec![8u8; 2000]).unwrap();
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
    r.a.rows[0].send(&vec![7u8; 6 * 536]).unwrap();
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
    r.a.rows[0].set_nagle_off();
    while r.row().incarnation.congestion.cwnd / 2 > MSS {
        r.a.rows[0].send(&[7]).unwrap();
        r.drain(t);
        r.ack(r.max(), ECE, window, t + 5);
        r.drain(t + 5);
        t += 10;
        assert!(!r.row().incarnation.ecn.timer_hold);
    }

    // Cut to one segment, then acknowledge another octet without increasing cwnd.
    let una = r.una();
    r.a.rows[0].send(&[7]).unwrap();
    r.drain(t);
    r.ack(una, ECE, window, t + 5);
    r.drain(t + 5);
    assert_eq!(r.row().incarnation.congestion.cwnd, MSS);
    r.a.rows[0].send(&[7]).unwrap();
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
    assert!(r.a.choose(deferred).is_some());
    r.a.deferred_chosen(deferred);
    let una = r.una();
    let held = deferred + 100;
    r.ack(una, ECE, window, held);
    assert!(r.row().incarnation.ecn.timer_hold);
    let old_deadline = r.deadline();
    let before_deadline = held + 500;
    assert!(before_deadline < old_deadline);

    while let Some((len, net)) = r.a.pull(&mut r.out, before_deadline) {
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

    let (len, net) = r.a.pull(&mut r.out, old_deadline).expect("first FIN");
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
    r.a.rows[0].send(&[9; 100]).unwrap();
    assert!(r.drain(t).is_empty());
    let deferred = r.row().incarnation.timers.persist;
    assert!(r.a.choose(deferred).is_some());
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
