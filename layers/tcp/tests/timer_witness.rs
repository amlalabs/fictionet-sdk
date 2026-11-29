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

/// Case A. The retransmission timer ran out with the window closed: the
/// octet at SND.UNA went again as a zero-window probe, and the persist timer
/// was set one RTO after it. An ACK that moves SND.UNA up but leaves the
/// window at zero rearms the retransmission timer at its arrival, one RTO
/// out. The persist timer then runs out first and sends the octet at
/// SND.UNA again while that deadline is still armed, with the deadline less
/// than a full RTO from the probe.
///
/// Linux never sends a probe under a retransmission deadline: one
/// `icsk_retransmit_timer` serves both, and `tcp_ack_probe` arms
/// `ICSK_TIME_PROBE0` only with the head segment past the window and
/// nothing in flight, while `tcp_probe_timer` does nothing when
/// `packets_out` is not 0. What it sends from SND.UNA with a deadline armed
/// is a retransmission (`tcp_retransmit_timer`, `tcp_xmit_retransmit_queue`),
/// and each rearms `ICSK_TIME_RETRANS` at `icsk_rto` from the send.
#[test]
fn a_zero_window_probe_of_snd_una_keeps_the_retransmission_deadline_a_full_rto_out() {
    let mut r = Rig::new(false, 8 * 536);
    r.a.rows[0].send(&vec![7u8; 4 * 536]).unwrap();
    r.drain(3);
    let una = r.una();
    assert!(r.max() - una >= 3 * MSS, "a flight of segments");
    // Partial ACK that closes the window.
    r.ack(una + MSS, 0, 0, 4);
    r.drain(4);
    assert_eq!(r.row().incarnation.send.window, 0);
    // The retransmission timer runs out with the window closed.
    let due = r.deadline();
    r.drain(due);
    let probe = r.last();
    assert_eq!(probe.len, 1, "the timeout resends one octet as a probe");
    assert!(probe.holds(), "RTO probe: {probe:?}");
    // An ACK that advances SND.UNA past the probe, window still zero: the
    // persist timer starts one RTO from now. A second one, later, moves the
    // retransmission deadline past it.
    let una = r.una();
    r.ack(una + MSS, 0, 0, due + 1);
    r.drain(due + 1);
    let una = r.una();
    r.ack(una + MSS, 0, 0, due + 200);
    r.drain(due + 200);
    assert_eq!(r.row().incarnation.send.window, 0);
    // The persist timer sends the octet at SND.UNA while the deadline,
    // set at the ACK, is armed.
    let persist = r.row().incarnation.timers.persist;
    assert!(persist < u64::MAX, "the persist timer runs");
    assert!(r.deadline() < u64::MAX, "the retransmission timer is armed");
    assert!(r.una() < r.max());
    r.drain(persist);
    let probe = r.last();
    assert_eq!(probe.at, persist);
    assert_eq!(probe.len, 1, "a window probe");
    assert!(
        probe.holds(),
        "zero-window probe of SND.UNA at {} with the retransmission deadline at {} (RTO {})",
        probe.at,
        probe.deadline,
        probe.rto
    );
}

/// Case B. ECN timer hold (RFC 3168 section 6.1.2): an ECN-Echo arrives
/// with cwnd at one segment and new text queued; the text waits for the
/// persist timer. The persist timer sends one segment, which starts a
/// retransmission interval, and three duplicate ACKs bring a fast
/// retransmission of that segment's first octet. The hold is still set, so
/// the deadline is not moved and is less than an RTO from the
/// retransmission.
///
/// Linux has no ECN hold: `tcp_enter_cwr` only lowers cwnd, and
/// `tcp_xmit_retransmit_queue` rearms the timer with
/// `tcp_reset_xmit_timer(ICSK_TIME_RETRANS, icsk_rto)` whenever it
/// retransmits the head of the write queue (`skb == rtx_head`). The same rearm here, also
/// under the hold, meets the invariant; the hold still ends only at a timer
/// expiry, now the later one.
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
    r.ack(r.max(), ECE, 8 * 536, t2);
    r.drain(t2);
    assert!(r.row().incarnation.ecn.timer_hold, "the ECN hold is set");
    // The persist timer lets one segment out under the hold.
    let persist = r.row().incarnation.timers.persist;
    assert!(persist < u64::MAX, "the persist timer runs");
    r.drain(persist);
    assert!(r.max() > r.una(), "a segment is in flight");
    assert!(r.row().incarnation.ecn.timer_hold);
    // Three duplicate ACKs, later: the fast retransmission.
    let t3 = persist + 400;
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
