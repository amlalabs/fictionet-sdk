//! Native tests for the lemmas of `TcpLayerTopCloseArrivePeerFinResidual` about a peer
//! segment carrying FIN: for each, the native
//! situation its premises allow is driven on the real code, over every state the statement
//! admits (ESTABLISHED, CLOSE-WAIT with the peer's FIN taken, FIN-WAIT-1 past our SYN and at
//! SND.UNA = ISS, FIN-WAIT-2), Reno and CUBIC, ECN on and off, SACK on and off, and histories
//! that enter SACK or NewReno recovery, cut on ECN-Echo, or time out first. Each arrival is a
//! peer segment carrying FIN.
//!
//! What is checked is the native side of each conclusion, read off its definition with the
//! fixed witnesses `pinCong` / `pinCwndRed` / `pinReaction` (PF:5628-5650):
//!
//! - `AdvReactionOk` (TcpLayerTopDataGeneralGoAdvReact:82):
//!   * The clause `repairs a tr x = true -> exists c, optCong = some c /\ c.cwnd <=
//!     c.ssthresh`: an ACK that covers the recovery point of a running episode carries the
//!     congestion record (`pinCong` is `some` only when the ACK check takes no SACK entry) with
//!     cwnd at most ssthresh.
//!   * The clause `emitCwndRed = true -> ... lastAck a p1 = false /\ timeWait a p1 = false`:
//!     when `pinCwndRed` holds (advancing, no SACK entry, `eceCut c sg`), the arrival leaves the
//!     connection neither in TIME-WAIT nor LAST-ACK nor closed.
//!   * `CongestionRecordOk` of the record (`CongestionStepOk`, Endpoint.lean:4840) on an
//!     ACK of new data: ssthresh does not rise; in an episode a repairing ACK leaves cwnd at
//!     most ssthresh, a partial one grows cwnd by at most SMSS (SACK agreed) or deflates it
//!     (`cwnd - acked + SMSS when SMSS <= acked`); outside one, Reno and CUBIC slow start grow
//!     cwnd by at most SMSS.
//! - `ReactionStep` (TcpLayerTopDataGeneralGoReact:123), on `pinReaction`:
//!   * E, the SACK entry (`entryReaction`): `LossDetectedOk` (`SND.UNA` outstanding and lost by
//!     the scoreboard), the record after the loss (`ssthresh <= lossThresholdFor cubic
//!     FlightSize`, cwnd at most ssthresh), `recover = SND.MAX - 1`, and with ECN the CWR debt
//!     at SND.MAX (`pinEntryRed`).
//!   * Q, the same-ACK `quietReaction`: the record changes exactly on `eceCut`, never upward,
//!     but for cwnd in SACK recovery, which every ACK holds to what the scoreboard shows,
//!     and a cut at one segment arms the timer one RTO out (`EceTimerOk`).
//! - `Fld.cong_sync`: the native congestion facts the sync reads after the arrival: no
//!   duplicate ACK counted for a FIN, the count cleared by an advancing ACK, fast recovery only
//!   with `SND.UNA <= recover` (`FastUnaLe`), and the entry's values (E).
//! - `ReceiveQueueOk` (TcpProtoSpec:3858) at `q = boardSeqs early ++ keptPeerFin`: every held
//!   position arrived, lies at or past RCV.NXT and at or before the earliest FIN offered.
//!
//! The statements found false have a fixed run each (`*_is_false_*`) that asserts the native
//! facts making them false; the randomized searches assert that every other checked clause
//! holds on every case, and that the false clause is hit.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::FireTimers;
use crate::common::Opens;
use fictionet_layer_tcp::{
    ACK, Algorithm, Arenas, Bound, CWR, Config, Conn, ECE, Ecn, Ends, FIN, Fin, Incarnation,
    Memory, NO_RESET, Owed, RESETS, Recovery, Repair, Run, SYN, Sack, State, Syns, Tcp, URG,
    layout, lift_seq, runs_for, wire,
};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Permitted, SackBlock, Summary};
use std::collections::{BTreeMap, BTreeSet};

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
const PEER: u64 = 5_000_000;
const MSS: u16 = 1000;

fn host(seed: u32) -> Host {
    let bytes = 1 << 17;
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

/// A small deterministic generator (xorshift64*).
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn below(&mut self, n: u64) -> u64 {
        if n == 0 { 0 } else { self.next() % n }
    }
    fn coin(&mut self) -> bool {
        self.next() & 1 == 1
    }
}

fn text_of(p: &[u8]) -> usize {
    p.len() - usize::from(p[12] >> 4) * 4
}

/// Host A, its peer B written by hand.
struct Link {
    a: Host,
    out: Vec<u8>,
    now: u64,
    /// B's next sequence number (RCV.NXT of A once in order).
    peer: u64,
    /// Every position B has sent text or a FIN on.
    sent_positions: BTreeSet<u64>,
}

impl Link {
    fn conn(&self) -> &Conn<Vec<u8>, Vec<Run>> {
        &self.a.rows[0]
    }

    fn row(&self) -> &Incarnation {
        &self.a.rows[0].incarnation
    }

    fn mss(&self) -> u64 {
        self.row().congestion.mss
    }

    /// ESTABLISHED by active OPEN; the SYN,ACK grants SACK when `sack`, ECN when `ecn`.
    fn open(algorithm: Algorithm, ecn: bool, sack: bool, seed: u32) -> Self {
        let mut a = host(seed);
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
        a.rows[0].set_congestion_control(algorithm);
        let mut l = Self {
            a,
            out: vec![0u8; 70000],
            now: 1,
            peer: PEER,
            sent_positions: BTreeSet::new(),
        };
        l.drain();
        let iss = l.row().send.iss;
        let mut options = Summary::absent();
        options.mss = Some(MSS);
        if sack {
            options.sack_permitted = Permitted::Yes;
        }
        let flags = SYN | ACK | if ecn { ECE } else { 0 };
        l.segment(PEER, iss + 1, flags, 0, &[], options);
        l.peer = PEER + 1;
        l.drain();
        let row = l.row();
        assert_eq!(row.state, State::Established);
        assert_eq!(row.agreed.sack, if sack { Sack::On } else { Sack::Off });
        assert_eq!(row.agreed.ecn, if ecn { Ecn::On } else { Ecn::Off });
        assert_eq!(row.congestion.mss, u64::from(MSS));
        l
    }

    /// FIN-WAIT-1 at SND.UNA = ISS: passive OPEN, the peer's SYN (ECN-setup when `ecn`), our
    /// SYN,ACK, then CLOSE in SYN-RECEIVED sends our FIN (SND.MAX = ISS + 2).
    fn fin_wait_1_at_iss(algorithm: Algorithm, ecn: bool, sack: bool, seed: u32) -> Self {
        let mut a = host(seed);
        a.rows[0].open_passive(10000, Bound::Any, 1).unwrap();
        a.rows[0].set_timestamps(false);
        a.rows[0].set_ecn(ecn);
        a.rows[0].set_congestion_control(algorithm);
        let mut l = Self {
            a,
            out: vec![0u8; 70000],
            now: 1,
            peer: PEER,
            sent_positions: BTreeSet::new(),
        };
        let mut options = Summary::absent();
        options.mss = Some(MSS);
        if sack {
            options.sack_permitted = Permitted::Yes;
        }
        let flags = SYN | if ecn { ECE | CWR } else { 0 };
        l.segment(PEER, 0, flags, 0, &[], options);
        l.peer = PEER + 1;
        l.drain();
        assert_eq!(l.row().state, State::SynReceived);
        l.now += 5;
        l.a.rows[0].close().expect("CLOSE in SYN-RECEIVED");
        l.drain();
        let row = l.row();
        assert_eq!(row.state, State::FinWait1);
        assert_eq!(row.send.una, row.send.iss);
        assert_eq!(row.send.max, row.send.iss + 2);
        assert_eq!(row.agreed.ecn, if ecn { Ecn::On } else { Ecn::Off });
        l
    }

    /// A segment from B, window 65535, at the current clock.
    fn segment(
        &mut self,
        seq: u64,
        ack: u64,
        flags: u8,
        urgent: u16,
        text: &[u8],
        options: Summary,
    ) {
        let seg = Outgoing {
            source_port: 20000,
            destination_port: 10000,
            sequence: wire(seq),
            acknowledgment: wire(ack),
            flags,
            window: u16::MAX,
            urgent,
            options,
        };
        let n = segment::header_len(&BA, &seg, 0, text.len()).expect("header");
        let mut buf = vec![0u8; n + text.len()];
        buf[n..].copy_from_slice(text);
        assert!(segment::write(&BA, &seg, &[], n, &mut buf));
        if flags & SYN == 0 {
            for i in 0..text.len() as u64 {
                self.sent_positions.insert(seq + i);
            }
            if flags & FIN != 0 {
                let at = seq + text.len() as u64;
                self.sent_positions.insert(at);
            }
        }
        self.a.take(&BA, &buf, Syns::Taken, self.now);
    }

    /// A segment from B with the SACK blocks `sack` (lifted ranges).
    fn seg(&mut self, seq: u64, ack: u64, flags: u8, text: &[u8], sack: &[(u64, u64)]) {
        let mut options = Summary::absent();
        for (i, &(left, right)) in sack.iter().enumerate() {
            options.sack[i] = SackBlock {
                left: wire(left),
                right: wire(right),
            };
        }
        options.sack_len = sack.len() as u8;
        self.segment(seq, ack, flags, 0, text, options);
    }

    /// A pure ACK from B at RCV.NXT.
    fn ack(&mut self, ack: u64, sack: &[(u64, u64)], ece: bool) {
        self.now += 1;
        let seq = self.peer;
        self.seg(seq, ack, if ece { ACK | ECE } else { ACK }, &[], sack);
    }

    /// Everything A sends now, all lost. Answers the number of text segments.
    fn drain(&mut self) -> u64 {
        let mut segments = 0;
        while let Some((n, _)) = crate::common::pull(&mut self.a, &mut self.out, self.now) {
            if text_of(&self.out[..n]) > 0 {
                segments += 1;
            }
            assert!(segments < 1000);
        }
        segments
    }

    fn write(&mut self, segments: u64) {
        let n = (segments * self.mss()) as usize;
        assert_eq!(
            crate::common::row_send(&mut self.a, 0, &vec![0x5a; n]).unwrap(),
            n
        );
    }

    /// Slow start until cwnd is at least `segments` segments, with unsent data queued all
    /// along (CUBIC does not grow an application-limited window); ends with nothing
    /// outstanding and nothing queued.
    fn grow(&mut self, segments: u64) {
        let mss = self.mss();
        let mut steps = 0;
        loop {
            let row = *self.row();
            let queued = self.conn().send_buffer.len as u64;
            let unsent = queued - (row.send.max - row.send.una).min(queued);
            if row.congestion.cwnd < segments * mss {
                if unsent < 2 * mss {
                    self.write(row.congestion.cwnd / mss + 4);
                }
            } else if row.send.una == row.send.max && queued == 0 {
                break;
            }
            self.drain();
            let (una, max) = (self.row().send.una, self.row().send.max);
            if una < max {
                self.ack((una + mss).min(max), &[], false);
            }
            steps += 1;
            assert!(
                steps < 5000,
                "slow start: cwnd {} ssthresh {} una {} max {} state {:?}",
                self.row().congestion.cwnd,
                self.row().congestion.ssthresh,
                self.row().send.una,
                self.row().send.max,
                self.row().state
            );
        }
    }
}

/// The row states the statements start from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Start {
    Established,
    CloseWait,
    FinWait1,
    FinWait1AtIss,
    FinWait2,
}

const STARTS_ALL: [Start; 5] = [
    Start::Established,
    Start::CloseWait,
    Start::FinWait1,
    Start::FinWait1AtIss,
    Start::FinWait2,
];

/// What the generator produced: the start, the options, the history steps.
#[derive(Clone, Debug)]
struct Case {
    start: Start,
    algorithm: Algorithm,
    ecn: bool,
    sack: bool,
    history: Vec<String>,
}

/// A row in `start` with `segments` of our data outstanding (none in FIN-WAIT-2), after a
/// random history.
fn build(r: &mut Rng, start: Start, algorithm: Algorithm, ecn: bool, sack: bool) -> (Link, Case) {
    let seed = r.next() as u32;
    let mut case = Case {
        start,
        algorithm,
        ecn,
        sack,
        history: Vec::new(),
    };
    if start == Start::FinWait1AtIss {
        let l = Link::fin_wait_1_at_iss(algorithm, ecn, sack, seed);
        return (l, case);
    }
    let mut l = Link::open(algorithm, ecn, sack, seed);
    let mut segments = 6 + r.below(18);
    l.grow(segments + 2);
    // With ECN, at times: cwnd cut down to one segment, SND.UNA at the marker, so the next
    // ECN-Echo cuts at one segment (RFC 3168 section 6.1.2, the timer hold).
    if ecn && r.below(3) == 0 && start != Start::FinWait2 {
        shrink(&mut l);
        segments = 1 + r.below(2);
        case.history.push("cwnd cut to one segment".into());
    }
    if start == Start::CloseWait {
        let (seq, una) = (l.peer, l.row().send.una);
        l.now += 1;
        l.seg(seq, una, FIN | ACK, &[], &[]);
        l.peer += 1;
        l.drain();
        assert_eq!(l.row().state, State::CloseWait);
    }
    // At times more data than the window takes, so recovery has new data to send.
    let extra = if r.coin() && start != Start::FinWait2 {
        2 * segments + r.below(2 * segments)
    } else {
        0
    };
    l.write(segments + extra);
    if matches!(start, Start::FinWait1 | Start::FinWait2) {
        l.a.rows[0].close().expect("CLOSE");
    }
    l.drain();
    if start == Start::FinWait2 {
        let max = l.row().send.max;
        l.ack(max, &[], false);
        l.drain();
        assert_eq!(l.row().state, State::FinWait2);
        return (l, case);
    }
    case.history
        .push(format!("{segments} segments outstanding"));
    history(r, &mut l, &mut case);
    (l, case)
}

/// Repeated ECN-Echo cuts, each in a fresh window, until cwnd is one segment; ends with
/// nothing outstanding and SND.UNA at the marker.
fn shrink(l: &mut Link) {
    let mss = l.mss();
    for _ in 0..40 {
        if l.row().congestion.cwnd <= mss {
            break;
        }
        // A flight cwnd allows in full, then all of it but its last segment acknowledged.
        let k = (l.row().congestion.cwnd / mss).max(1);
        l.write(k);
        l.drain();
        let (una, max) = (l.row().send.una, l.row().send.max);
        if max - una > mss {
            l.ack(max - mss, &[], false);
            l.drain();
        }
        let una = l.row().send.una;
        l.ack(una, &[], true);
        l.drain();
        // The last segment: below round_end, so no growth.
        for _ in 0..20 {
            let max = l.row().send.max;
            if l.row().send.una == max && l.conn().send_buffer.len == 0 {
                break;
            }
            l.ack(max, &[], false);
            l.drain();
        }
    }
    let row = *l.row();
    assert!(row.congestion.cwnd <= mss, "cwnd {}", row.congestion.cwnd);
    assert_eq!(row.send.una, row.send.max);
    assert!(row.ecn.reduced_until <= row.send.una);
    assert_eq!(l.conn().send_buffer.len, 0);
}

/// The data end: SND.MAX less our FIN when sent.
fn data_end(row: &Incarnation) -> u64 {
    match row.send.fin {
        Fin::Sent(_) => row.send.max - 1,
        _ => row.send.max,
    }
}

/// 0..3 random steps before the FIN: SACK loss entry, three duplicate ACKs, a partial ACK, an
/// ECN-Echo, a retransmission timeout.
fn history(r: &mut Rng, l: &mut Link, case: &mut Case) {
    let steps = r.below(5);
    let mut last_sack: Option<(u64, u64)> = None;
    for _ in 0..steps {
        let row = *l.row();
        let (una, end) = (row.send.una, data_end(&row));
        let mss = l.mss();
        if end <= una + 4 * mss {
            break;
        }
        match r.below(6) {
            0 | 1 => {
                // SACK blocks for 3+ segments above a hole at SND.UNA (RFC 6675 entry).
                let hole = 1 + r.below(2);
                let left = una + hole * mss;
                // At times everything above the hole, so the pipe is small and the
                // recovery sends new data.
                let right = if r.coin() {
                    end
                } else {
                    (left + (3 + r.below(5)) * mss).min(end)
                };
                if right > left {
                    l.ack(una, &[(left, right)], false);
                    last_sack = Some((left, right));
                    case.history.push(format!("sack [{left},{right}) at {una}"));
                    if r.coin() {
                        // Duplicates with the same block clock out data past the recovery
                        // point (RFC 6675 NextSeg rule 2).
                        let n = (end - una) / mss + 2 + r.below(8);
                        for _ in 0..n {
                            l.drain();
                            l.ack(una, &[(left, right)], false);
                        }
                        case.history.push(format!("{n} more duplicates"));
                    }
                }
            }
            2 => {
                for _ in 0..3 {
                    l.ack(una, &[], false);
                }
                case.history.push(format!("three duplicates at {una}"));
            }
            3 => {
                let ack = una + mss * (1 + r.below(2));
                let blocks: Vec<(u64, u64)> = last_sack
                    .filter(|&(left, _)| left > ack)
                    .into_iter()
                    .collect();
                l.ack(ack.min(end), &blocks, false);
                case.history.push(format!("ack {}", ack.min(end)));
            }
            4 => {
                if row.agreed.ecn == Ecn::On {
                    let adv = r.coin();
                    let ack = if adv { una + mss } else { una };
                    l.ack(ack, &[], true);
                    case.history.push(format!("ece ack {ack}"));
                }
            }
            _ => {
                let at = row.timers.retransmit;
                if at != fictionet_layer_tcp::FAR {
                    l.now = l.now.max(at);
                    l.a.fire_timers(l.now);
                    case.history.push(format!("timeout at {at}"));
                }
            }
        }
        l.drain();
    }
}

/// The arrival: a peer segment carrying FIN.
#[derive(Clone, Debug)]
struct Arrival {
    seq: u64,
    ack: u64,
    ece: bool,
    urg: bool,
    text: usize,
    sack: Vec<(u64, u64)>,
}

/// One case: the row before, the arrival, the row after.
struct Seen {
    case: Case,
    before: Incarnation,
    after: Incarnation,
    lost_edge_after: u64,
    /// ssthresh plus the octets in flight that have left the network: the most
    /// cwnd is in SACK recovery. RFC 6675 section 5 keeps cwnd at ssthresh
    /// (step 4.2) and sends while "cwnd - pipe >= 1 SMSS" (step C); this cwnd
    /// counts from SND.UNA, so the same bound is ssthresh + `FlightSize` - pipe.
    scoreboard_window: u64,
    rto_after: u64,
    now: u64,
    arrival: Arrival,
    queue: Vec<u64>,
    /// The FIN the row kept before the arrival (`keptPeerFin c`), lifted.
    kept_before: Option<u64>,
    rcv_next_after: u64,
    exit_after: Option<(u64, u64)>,
    sent_positions: BTreeSet<u64>,
}

impl Seen {
    fn adv(&self) -> bool {
        self.before.send.una < lift_seq(self.before.send.una, wire(self.arrival.ack))
    }
    fn ack(&self) -> u64 {
        lift_seq(self.before.send.una, wire(self.arrival.ack))
    }
    /// `advEntered c c2 ack`: the ACK check left fast recovery entered, not the one running.
    fn entered(&self) -> bool {
        self.after.congestion.recovery == Recovery::Fast
            && !(self.before.congestion.recovery == Recovery::Fast
                && self.ack() <= self.before.congestion.recover)
    }
    /// `eceCut c sg`.
    fn ece_cut(&self) -> bool {
        let c = &self.before;
        c.agreed.ecn == Ecn::On
            && self.arrival.ece
            && !(c.send.una == c.send.iss
                || c.send.una < c.ecn.reduced_until
                || data_end(c) <= c.ecn.reduced_until)
    }
    /// `repairs`: a running episode whose recovery point the ACK covers.
    fn repairs(&self) -> bool {
        self.before.congestion.recovery == Recovery::Fast
            && self.adv()
            && self.ack() > self.before.congestion.recover
    }
    fn what(&self) -> String {
        format!(
            "{:?} {:?} ecn {} sack {} history {:?}; arrival {:?}; before cwnd {} ssthresh {} recovery {:?} recover {} una {} max {} ru {} dup {}; after state {:?} cwnd {} ssthresh {} recovery {:?} recover {} una {} ru {} dup {} cwr {}",
            self.case.start,
            self.case.algorithm,
            self.case.ecn,
            self.case.sack,
            self.case.history,
            self.arrival,
            self.before.congestion.cwnd,
            self.before.congestion.ssthresh,
            self.before.congestion.recovery,
            self.before.congestion.recover,
            self.before.send.una,
            self.before.send.max,
            self.before.ecn.reduced_until,
            self.before.congestion.duplicate_acks,
            self.after.state,
            self.after.congestion.cwnd,
            self.after.congestion.ssthresh,
            self.after.congestion.recovery,
            self.after.congestion.recover,
            self.after.send.una,
            self.after.ecn.reduced_until,
            self.after.congestion.duplicate_acks,
            self.after.ecn.cwr_owed,
        )
    }
}

/// How the arrival's sequence number and text are chosen.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    /// A bare FIN at RCV.NXT (the `*_bare_*` leaves; CLOSE-WAIT: the duplicate at RCV.NXT or
    /// the retransmission one below).
    Bare,
    /// Text with the FIN, in order or ahead, URG at times (`other_fin`).
    Other,
}

fn arrive(r: &mut Rng, l: &mut Link, case: Case, shape: Shape) -> Seen {
    let before = *l.row();
    let mss = l.mss();
    let (una, max) = (before.send.una, before.send.max);
    let span = max - una;
    // Data past the recovery point: at times the ACK of exactly the recovery point.
    let past_recover = before.congestion.recovery == Recovery::Fast
        && data_end(&before) > before.congestion.recover + 1 + 4 * mss;
    let ack = match if past_recover && r.coin() {
        1
    } else {
        r.below(6)
    } {
        0 => una,
        1 if before.congestion.recovery == Recovery::Fast => {
            (before.congestion.recover + 1).min(max)
        }
        2 => max,
        3 => data_end(&before).max(una),
        4 if una > before.send.iss + mss => una - mss * (1 + r.below(2)),
        _ => una + r.below(span + 1),
    };
    let ack = ack.min(max);
    let ece = before.agreed.ecn == Ecn::On && r.below(3) != 0;
    let mut sack = Vec::new();
    if before.agreed.sack == Sack::On && (r.coin() || past_recover) {
        // Blocks over our outstanding data above the ACK, whole segments.
        let lo = ack.max(una);
        let end = data_end(&before);
        let blocks = 1 + r.below(3);
        let mut at = lo + mss * (1 + r.below(2));
        for _ in 0..blocks {
            let right = (at + mss * (1 + r.below(5))).min(end);
            if right > at {
                sack.push((at, right));
            }
            at = right + mss * (1 + r.below(2));
            if at >= end {
                break;
            }
        }
    }
    let (seq, text, urg) = match shape {
        Shape::Bare => {
            // CLOSE-WAIT: the duplicate at RCV.NXT (one below is unacceptable and dropped
            // before the ACK check, which the statements' `arrive_ack_with = ok (.Go, _)` rules
            // out).
            (l.peer, 0usize, false)
        }
        Shape::Other => {
            let text = r.below(4) as usize * (1 + r.below(300) as usize);
            let ahead = r.below(3) == 0;
            let seq = if ahead {
                l.peer + 1 + r.below(200)
            } else {
                l.peer
            };
            let urg = r.below(4) == 0;
            (seq, if text == 0 && !ahead && !urg { 1 } else { text }, urg)
        }
    };
    let arrival = Arrival {
        seq,
        ack,
        ece,
        urg,
        text,
        sack,
    };
    if shape == Shape::Other && r.below(3) == 0 && before.state != State::FinWait1 {
        // A FIN held ahead first (KeptFin), then the arrival offers its own FIN.
        let at = l.peer + 1 + r.below(300);
        let held = r.below(200) as usize;
        let una = l.row().send.una;
        l.now += 1;
        l.seg(at, una, FIN | ACK, &vec![0x62; held], &[]);
    }
    let before = *l.row();
    let kept_before = {
        let row = l.row();
        let at = row.recv_cold.early_fin;
        (!row.recv.fin && row.recv.next <= at && at < row.recv.edge).then_some(at)
    };
    l.now += 1;
    let flags = FIN | ACK | if ece { ECE } else { 0 } | if urg { URG } else { 0 };
    let mut options = Summary::absent();
    for (i, &(left, right)) in arrival.sack.iter().enumerate() {
        options.sack[i] = SackBlock {
            left: wire(left),
            right: wire(right),
        };
    }
    options.sack_len = arrival.sack.len() as u8;
    let urgent = if urg { 1 + r.below(10) as u16 } else { 0 };
    l.segment(seq, ack, flags, urgent, &vec![0x61; text], options);
    let after = *l.row();
    let queue = queue_of(l);
    let edge = l.conn().sacked.lost_edge(mss);
    let (una, max) = (after.send.una, after.send.max);
    let pipe = l.conn().sacked.pipe(una, max, edge, after.send_cold.rxt);
    Seen {
        case,
        before,
        after,
        lost_edge_after: edge,
        scoreboard_window: after.congestion.ssthresh + (max - una).saturating_sub(pipe),
        exit_after: l.conn().recovery_exit.map(|e| (e.cwnd, e.ssthresh)),
        rto_after: l.conn().rto_ms(),
        now: l.now,
        arrival,
        queue,
        kept_before,
        rcv_next_after: after.recv.next,
        sent_positions: l.sent_positions.clone(),
    }
}

/// `q = boardSeqs (boardOf early) ++ keptPeerFin` of the row (lifted).
fn queue_of(l: &Link) -> Vec<u64> {
    let conn = l.conn();
    let early = &conn.early;
    let mut q: Vec<u64> = early.rows[..early.len]
        .iter()
        .flat_map(|r| r.start..r.end)
        .collect();
    let row = &conn.incarnation;
    let at = row.recv_cold.early_fin;
    if !row.recv.fin && row.recv.next <= at && at < row.recv.edge {
        q.push(at);
    }
    q
}

/// Violations found, by clause, with the first run of each.
#[derive(Default)]
struct Found {
    by: BTreeMap<&'static str, (usize, String)>,
    hits: BTreeMap<&'static str, usize>,
}

impl Found {
    fn fail(&mut self, clause: &'static str, s: &Seen) {
        let e = self.by.entry(clause).or_insert((0, s.what()));
        e.0 += 1;
    }
    fn hit(&mut self, arm: &'static str) {
        *self.hits.entry(arm).or_insert(0) += 1;
    }
    /// Exactly the clauses in `expected_false` failed; every arm in `arms` was reached.
    fn assert(&self, name: &str, expected_false: &[&str], arms: &[&str]) {
        let mut report = String::new();
        for (k, (n, w)) in &self.by {
            report.push_str(&format!("\n  {k}: {n} cases, first: {w}"));
        }
        eprintln!("{name}: hits {:?}{report}", self.hits);
        let got: BTreeSet<&str> = self.by.keys().copied().collect();
        let want: BTreeSet<&str> = expected_false.iter().copied().collect();
        assert_eq!(got, want, "{name}: violated clauses{report}");
        for arm in arms {
            assert!(
                self.hits.get(arm).copied().unwrap_or(0) > 0,
                "{name}: arm {arm} never reached"
            );
        }
    }
}

/// `AdvReactionOk` for recovery, congestion reduction and new data.
fn check_adv_reaction(s: &Seen, f: &mut Found) {
    if !s.adv() {
        return;
    }
    let (c, c2) = (&s.before.congestion, &s.after.congestion);
    let entered = s.entered();
    let pin_cong = !entered;
    f.hit("advancing");
    if entered {
        f.hit("advancing SACK entry");
    }
    // R1: repairs -> optCong = some c with c.cwnd <= c.ssthresh.
    if s.repairs() {
        f.hit("repairs");
        if s.after.send.una < s.after.send.max && !s.arrival.sack.is_empty() {
            f.hit("repairs, data past recover, SACK blocks");
        }
        if !pin_cong {
            f.hit("repairs and re-entry");
            match s.exit_after {
                Some((cw, ss)) if cw <= ss => {}
                _ => f.fail(
                    "R1 restated: re-entry without the exit record (cwnd <= ssthresh)",
                    s,
                ),
            }
        } else if c2.cwnd > c2.ssthresh {
            f.fail("R1 repairs: record cwnd > ssthresh", s);
        }
    }
    // R2: pinCwndRed -> not TIME-WAIT / LAST-ACK / closed after.
    if pin_cong && s.ece_cut() {
        f.hit("pinCwndRed");
        if matches!(
            s.after.state,
            State::TimeWait | State::LastAck | State::Closed
        ) {
            f.fail(
                "R2 emitCwndRed = true but the arrival enters TIME-WAIT (timeWait p1 = true)",
                s,
            );
        }
    }
    // CongestionStepOk of the record on an ACK of new data.
    if pin_cong {
        let mss = c2.mss;
        if c2.ssthresh > c.ssthresh {
            f.fail("R3 ssthresh rose on an ACK of new data", s);
        }
        if c.recovery == Recovery::Fast {
            if !s.repairs() {
                f.hit("partial ack in recovery");
                let acked = s.ack() - s.before.send.una;
                let bound = if s.before.agreed.sack == Sack::On {
                    c.cwnd + mss
                } else {
                    (c.cwnd - acked.min(c.cwnd)) + if mss <= acked { mss } else { 0 }
                };
                if c2.cwnd > bound {
                    f.fail("R3 partial ack grows cwnd past the episode bound", s);
                }
            }
        } else {
            let cubic = s.case.algorithm == Algorithm::Cubic;
            if (!cubic || c.cwnd <= c.ssthresh) && c2.cwnd > c.cwnd + mss {
                f.fail("R3 cwnd grew by more than SMSS on one ACK", s);
            }
        }
    }
}

/// `ReactionStep` at `pinReaction`: E (entry) and Q (quiet).
fn check_reaction(s: &Seen, f: &mut Found) {
    let (c, c2) = (&s.before.congestion, &s.after.congestion);
    if s.entered() {
        check_entry(s, f);
    } else if !s.adv() {
        f.hit("same ack, no entry");
        let held = c.recovery == Recovery::Fast
            && c.repair == Repair::Sack
            && !s.ece_cut()
            && c2.cwnd == c.cwnd.min(s.scoreboard_window);
        if held && c2.cwnd < c.cwnd {
            f.hit("same ack, cwnd held to the scoreboard");
        }
        let changed = (c2.cwnd != c.cwnd && !held)
            || c2.ssthresh != c.ssthresh
            || s.after.ecn.reduced_until != s.before.ecn.reduced_until;
        if s.ece_cut() {
            f.hit("same ack eceCut");
        }
        if changed != s.ece_cut() {
            f.fail("Q quietReaction changes exactly on eceCut", s);
        }
        if c2.cwnd > c.cwnd || c2.ssthresh > c.ssthresh {
            f.fail("Q record rose on a same ACK", s);
        }
        if s.ece_cut() && c.cwnd <= c.mss && s.after.state != State::TimeWait {
            f.hit("cut at one segment");
            if !s.after.ecn.timer_hold || s.after.timers.retransmit < s.now + s.rto_after {
                f.fail("Q cut at one segment: timer not held one RTO out", s);
            }
        }
        if s.ece_cut() && s.after.state == State::TimeWait {
            f.hit("same ack eceCut into TIME-WAIT");
        }
    }
}

/// The SACK entry's reaction (`entryReaction c' t (pinEntryRed c c2 sg)`).
fn check_entry(s: &Seen, f: &mut Found) {
    let c2 = &s.after.congestion;
    f.hit(if s.adv() {
        "entry on advancing ack"
    } else {
        "entry on same ack"
    });
    let una = s.after.send.una;
    let max = s.after.send.max;
    if !(una < max) {
        f.fail("E lossDetected: SND.UNA not outstanding", s);
    }
    if s.lost_edge_after <= una {
        f.fail("E lossDetected: SND.UNA not lost by the scoreboard", s);
    }
    if s.arrival.sack.is_empty() {
        f.fail("E entry without SACK blocks in the arrival", s);
    }
    if c2.recover != max - 1 {
        f.fail("E recover != SND.MAX - 1", s);
    }
    if c2.cwnd > c2.ssthresh {
        f.fail("E entry record cwnd > ssthresh", s);
    }
    let flight = max - una;
    let bound = if s.case.algorithm == Algorithm::Cubic {
        (7 * flight / 10).max(2 * c2.mss)
    } else {
        (flight / 2).max(2 * c2.mss)
    };
    if c2.ssthresh > bound {
        f.fail("E entry ssthresh above lossThresholdFor FlightSize", s);
    }
    if s.after.agreed.ecn == Ecn::On
        && !(s.after.ecn.cwr_owed && s.after.ecn.reduced_until == s.before.send.max)
    {
        f.fail(
            "E entry with ECN: CWR not owed at SND.MAX (pinEntryRed false)",
            s,
        );
    }
}

/// `Fld.cong_sync`'s native facts.
fn check_cong_sync(s: &Seen, f: &mut Found) {
    let (c, c2) = (&s.before.congestion, &s.after.congestion);
    if c2.recovery == Recovery::Fast && s.after.send.una > c2.recover {
        f.fail("C FastUnaLe: SND.UNA > recover in fast recovery", s);
    }
    if s.adv() {
        if c2.duplicate_acks != 0 {
            f.fail("C advancing ACK left a duplicate count", s);
        }
    } else if c2.duplicate_acks != c.duplicate_acks {
        f.fail("C FIN changed the duplicate count", s);
    }
    if s.entered() {
        check_entry(s, f);
        if s.after.send_cold.ep_seg_sent != 0 {
            f.fail("C entry: ep_seg_sent != 0", s);
        }
        if s.after.send_cold.loss_flight != s.after.send.max - s.after.send.una {
            f.fail("C entry: loss_flight != SND.MAX - SND.UNA", s);
        }
    }
}

/// `ReceiveQueueOk` at `q` (`receiveArrival`, TcpProtoSpec:3791): the old FIN is the one
/// the row kept (`receiveStep` keeps a FIN only when the queue lists it); the arrival offers
/// its FIN when the position is in the window; the candidate is the earlier of the two; the
/// arrival's FIN is discarded (old FIN kept) when q does not list it. Every queued position
/// arrived, lies at or past RCV.NXT, and at or before the FIN that bounds the queue.
fn check_queue(s: &Seen, f: &mut Found) {
    let lift = |y: u64| lift_seq(s.before.recv.next, wire(y));
    let arrived: BTreeSet<u32> = s.sent_positions.iter().map(|&y| wire(y)).collect();
    let new_fin = lift(s.arrival.seq + s.arrival.text as u64);
    let offered = s.before.recv.next <= new_fin && new_fin < s.before.recv.edge;
    let old = s.kept_before;
    let candidate = match (offered, old) {
        (true, Some(o)) => Some(new_fin.min(o)),
        (true, None) => Some(new_fin),
        (false, o) => o,
    };
    let fin_done = s.after.recv.fin;
    let discard = offered && candidate != old && !fin_done && !s.queue.contains(&new_fin);
    let bound = if discard { old } else { candidate };
    if !s.queue.is_empty() {
        f.hit("held queue");
    }
    if let (Some(o), true) = (old, offered) {
        f.hit("held FIN, another FIN offered");
        if new_fin < o {
            f.hit("earlier FIN offered");
        } else if new_fin > o {
            f.hit("later FIN offered");
        }
    }
    for &y in &s.queue {
        if !arrived.contains(&wire(y)) {
            f.fail("Q0 queued position never arrived", s);
        }
        if y < s.rcv_next_after {
            f.fail("Q0 queued position below RCV.NXT", s);
        }
        if bound.is_some_and(|b| y > b) {
            f.fail("Q0 queued position past the candidate FIN", s);
        }
    }
}

const ALGORITHMS: [Algorithm; 2] = [Algorithm::Reno, Algorithm::Cubic];

/// Runs `cases` random cases from the starts `starts` with `shape`, keeping those `keep`
/// accepts, and applies `check`.
fn search(
    seed: u64,
    cases: usize,
    starts: &[Start],
    shape: Shape,
    keep: impl Fn(&Seen) -> bool,
    check: impl Fn(&Seen, &mut Found),
) -> Found {
    let mut r = Rng(seed ^ 0x9E37_79B9_7F4A_7C15);
    let mut f = Found::default();
    let mut kept = 0;
    for i in 0..cases {
        let start = starts[i % starts.len()];
        let algorithm = ALGORITHMS[(i / starts.len()) % 2];
        let ecn = r.coin();
        let sack = r.below(4) != 0;
        let (mut l, case) = build(&mut r, start, algorithm, ecn, sack);
        let seen = arrive(&mut r, &mut l, case, shape);
        if keep(&seen) {
            kept += 1;
            check(&seen, &mut f);
        }
    }
    assert!(kept > cases / 10, "too few cases kept: {kept}");
    f
}

const CASES: usize = 20_000;

/// The bare-FIN leaves read a FIN at RCV.NXT with no text, no FIN taken before (other than
/// CLOSE-WAIT's), not held.
fn bare_in(s: &Seen, state: State) -> bool {
    s.before.state == state && s.arrival.text == 0 && !s.arrival.urg
}

// closeWait_dup_leaf: CLOSE-WAIT, the peer's FIN taken, a FIN again (accept or outside window).

/// `peerFinLeaf_closeWait_dup_leaf_0` (PF:10671): `(nonAdv /\ none /\ false) \/
/// AdvReactionOk`. FALSE: R1 (an ACK that ends SACK recovery and re-enters it).
#[test]
fn close_wait_dup_leaf_0_adv_reaction() {
    let f = search(
        0xC0,
        CASES,
        &[Start::CloseWait],
        Shape::Bare,
        |s| bare_in(s, State::CloseWait),
        check_adv_reaction,
    );
    f.assert(
        "closeWait_dup_leaf_0",
        &[],
        &[
            "advancing",
            "pinCwndRed",
            "repairs",
            "partial ack in recovery",
        ],
    );
}

/// `peerFinLeaf_closeWait_dup_leaf_1` (PF:10740): ReactionStep at pinReaction.
#[test]
fn close_wait_dup_leaf_1_reaction_step() {
    let f = search(
        0xC1,
        CASES,
        &[Start::CloseWait],
        Shape::Bare,
        |s| bare_in(s, State::CloseWait),
        check_reaction,
    );
    f.assert(
        "closeWait_dup_leaf_1",
        &[],
        &[
            "same ack, no entry",
            "same ack eceCut",
            "entry on same ack",
            "entry on advancing ack",
        ],
    );
}

/// `peerFinLeaf_closeWait_dup_leaf_2` (PF:10808): Fld.cong_sync.
#[test]
fn close_wait_dup_leaf_2_cong_sync() {
    let f = search(
        0xC2,
        CASES,
        &[Start::CloseWait],
        Shape::Bare,
        |s| bare_in(s, State::CloseWait),
        check_cong_sync,
    );
    f.assert(
        "closeWait_dup_leaf_2",
        &[],
        &["entry on same ack", "entry on advancing ack"],
    );
}

// est_bare_adv_leaf / est_bare_nonAdv_leaf: ESTABLISHED, bare FIN at RCV.NXT.

fn est_bare(s: &Seen, adv: bool) -> bool {
    bare_in(s, State::Established) && s.adv() == adv
}

/// `peerFinLeaf_est_bare_adv_leaf_0` (PF:10875): AdvReactionOk. FALSE: R1.
#[test]
fn est_bare_adv_leaf_0_adv_reaction() {
    let f = search(
        0xE0,
        CASES,
        &[Start::Established],
        Shape::Bare,
        |s| est_bare(s, true),
        check_adv_reaction,
    );
    f.assert(
        "est_bare_adv_leaf_0",
        &[],
        &[
            "advancing",
            "pinCwndRed",
            "repairs",
            "partial ack in recovery",
        ],
    );
}

/// `peerFinLeaf_est_bare_adv_leaf_1` (PF:10949): ReactionStep (entry arm; [] otherwise).
#[test]
fn est_bare_adv_leaf_1_reaction_step() {
    let f = search(
        0xE1,
        CASES,
        &[Start::Established],
        Shape::Bare,
        |s| est_bare(s, true),
        check_reaction,
    );
    f.assert("est_bare_adv_leaf_1", &[], &["entry on advancing ack"]);
}

/// `peerFinLeaf_est_bare_adv_leaf_2` (PF:11023): Fld.cong_sync.
#[test]
fn est_bare_adv_leaf_2_cong_sync() {
    let f = search(
        0xE2,
        CASES,
        &[Start::Established],
        Shape::Bare,
        |s| est_bare(s, true),
        check_cong_sync,
    );
    f.assert("est_bare_adv_leaf_2", &[], &["entry on advancing ack"]);
}

/// `peerFinLeaf_est_bare_nonAdv_leaf_0` (PF:11096): ReactionStep (quiet or entry).
#[test]
fn est_bare_non_adv_leaf_0_reaction_step() {
    let f = search(
        0xE3,
        CASES,
        &[Start::Established],
        Shape::Bare,
        |s| est_bare(s, false),
        |s, f| {
            check_reaction(s, f);
            check_cong_sync(s, f);
        },
    );
    f.assert(
        "est_bare_nonAdv_leaf_0",
        &[],
        &[
            "same ack, no entry",
            "same ack eceCut",
            "cut at one segment",
            "entry on same ack",
        ],
    );
}

/// `peerFinLeaf_finWait2_bare_leaf` (PF:11157): ReactionStep (quietReaction; SND.UNA =
/// SND.MAX refutes the entry). The ECN-Echo cut leaves TIME-WAIT with a reduction.
#[test]
fn fin_wait_2_bare_leaf_reaction_step() {
    let f = search(
        0xF2,
        4000,
        &[Start::FinWait2],
        Shape::Bare,
        |s| bare_in(s, State::FinWait2),
        |s, f| {
            check_reaction(s, f);
            if s.entered() {
                f.fail("FW2 entered SACK recovery", s);
            }
        },
    );
    f.assert(
        "finWait2_bare_leaf",
        &[],
        &[
            "same ack, no entry",
            "same ack eceCut",
            "same ack eceCut into TIME-WAIT",
        ],
    );
}

// finWait1_bare_leaf: FIN-WAIT-1 past our SYN.

fn fw1_bare(s: &Seen) -> bool {
    bare_in(s, State::FinWait1) && s.before.send.iss < s.before.send.una
}

/// `peerFinLeaf_finWait1_bare_leaf_0` (PF:11220): `(nonAdv ...) \/ AdvReactionOk`. FALSE: R1
/// and R2 (the FIN acknowledging our FIN with ECN-Echo enters TIME-WAIT with `pinCwndRed`).
#[test]
fn fin_wait_1_bare_leaf_0_adv_reaction() {
    let f = search(
        0xF0,
        CASES,
        &[Start::FinWait1],
        Shape::Bare,
        fw1_bare,
        check_adv_reaction,
    );
    f.assert(
        "finWait1_bare_leaf_0",
        &["R2 emitCwndRed = true but the arrival enters TIME-WAIT (timeWait p1 = true)"],
        &[
            "advancing",
            "pinCwndRed",
            "repairs",
            "partial ack in recovery",
        ],
    );
}

/// `peerFinLeaf_finWait1_bare_leaf_1` (PF:11296): ReactionStep.
#[test]
fn fin_wait_1_bare_leaf_1_reaction_step() {
    let f = search(
        0xF1,
        CASES,
        &[Start::FinWait1],
        Shape::Bare,
        fw1_bare,
        check_reaction,
    );
    f.assert(
        "finWait1_bare_leaf_1",
        &[],
        &[
            "same ack, no entry",
            "same ack eceCut",
            "entry on same ack",
            "entry on advancing ack",
        ],
    );
}

/// `peerFinLeaf_finWait1_bare_leaf_2` (PF:11371): Fld.cong_sync.
#[test]
fn fin_wait_1_bare_leaf_2_cong_sync() {
    let f = search(
        0xF3,
        CASES,
        &[Start::FinWait1],
        Shape::Bare,
        fw1_bare,
        check_cong_sync,
    );
    f.assert(
        "finWait1_bare_leaf_2",
        &[],
        &["entry on same ack", "entry on advancing ack"],
    );
}

/// `peerFinLeaf_finWait1_bare` (PF:11445): AdvReactionOk at SND.UNA = ISS. `handle_ece` runs
/// while SND.UNA = ISS and does not cut (RFC 3168 section 6.1.1): no clause fails, and the
/// `pinCwndRed` arm (a cut) is not reached.
#[test]
fn fin_wait_1_bare_adv_reaction() {
    let f = search(
        0xF4,
        4000,
        &[Start::FinWait1AtIss],
        Shape::Bare,
        |s| bare_in(s, State::FinWait1) && s.before.send.una == s.before.send.iss,
        check_adv_reaction,
    );
    f.assert("finWait1_bare", &[], &["advancing"]);
    assert_eq!(
        f.hits.get("pinCwndRed"),
        None,
        "finWait1_bare: a cut at SND.UNA = ISS"
    );
}

// other_fin: a FIN that is not the bare in-order one, in an open data state other than
// CLOSE-WAIT with the FIN taken.

fn other(s: &Seen) -> bool {
    !(s.before.state == State::CloseWait && s.before.recv.fin)
        && matches!(
            s.before.state,
            State::Established | State::FinWait1 | State::FinWait2 | State::CloseWait
        )
}

const OTHER_STARTS: [Start; 4] = [
    Start::Established,
    Start::FinWait1,
    Start::FinWait1AtIss,
    Start::FinWait2,
];

/// `peerFinLeaf_other_fin_0` (PF:11526): ReceiveQueueOk at q.
#[test]
fn other_fin_0_receive_queue() {
    let f = search(0x00, CASES, &OTHER_STARTS, Shape::Other, other, check_queue);
    f.assert(
        "other_fin_0",
        &[],
        &[
            "held queue",
            "held FIN, another FIN offered",
            "earlier FIN offered",
            "later FIN offered",
        ],
    );
}

/// `peerFinLeaf_other_fin_3` (PF:11618): AdvReactionOk. FALSE: R1 and R2.
#[test]
fn other_fin_3_adv_reaction() {
    let f = search(
        0x03,
        CASES,
        &OTHER_STARTS,
        Shape::Other,
        other,
        check_adv_reaction,
    );
    f.assert(
        "other_fin_3",
        &["R2 emitCwndRed = true but the arrival enters TIME-WAIT (timeWait p1 = true)"],
        &["advancing", "pinCwndRed", "repairs"],
    );
}

/// `peerFinLeaf_other_fin_5` (PF:11711): ReactionStep.
#[test]
fn other_fin_5_reaction_step() {
    let f = search(
        0x05,
        CASES,
        &OTHER_STARTS,
        Shape::Other,
        other,
        check_reaction,
    );
    f.assert(
        "other_fin_5",
        &[],
        &[
            "same ack, no entry",
            "same ack eceCut",
            "entry on same ack",
            "entry on advancing ack",
        ],
    );
}

/// `peerFinLeaf_other_fin_7` (PF:11805): ProcRowOk, its native half (the processed row agrees
/// with itself): the held runs lie in [RCV.NXT, RCV.EDGE), a kept FIN ends them, the
/// congestion facts of cong_sync (C) hold.
#[test]
fn other_fin_7_row_consistent() {
    let f = search(0x07, CASES, &OTHER_STARTS, Shape::Other, other, |s, f| {
        check_cong_sync(s, f);
        let row = &s.after;
        if row.state != State::TimeWait {
            for &y in &s.queue {
                if y < row.recv.next || y >= row.recv.edge {
                    f.fail("P held position outside [RCV.NXT, RCV.EDGE)", s);
                }
            }
        }
        if row.send.una > row.send.max {
            f.fail("P SND.UNA past SND.MAX", s);
        }
    });
    f.assert("other_fin_7", &[], &[]);
}

/// `peerFinLeaf_other_fin_8` (PF:11897): RtoEst c' inc', its native half: the estimator moves
/// only on an ACK of new data (`rttOf` is none otherwise), and at SND.UNA = ISS the ACK of our
/// SYN starts the data estimate (RFC 6298 (5.7)).
#[test]
fn other_fin_8_rto_estimate() {
    let mut r = Rng(0x08 ^ 0x9E37_79B9_7F4A_7C15);
    let mut moved_without_advance = 0;
    let mut cases = 0;
    for i in 0..CASES {
        let start = OTHER_STARTS[i % OTHER_STARTS.len()];
        let algorithm = ALGORITHMS[(i / OTHER_STARTS.len()) % 2];
        let (ecn, sack) = (r.coin(), r.coin());
        let (mut l, case) = build(&mut r, start, algorithm, ecn, sack);
        let srtt = l.row().rtt.smoothed_rtt();
        let rto = l.conn().rto_ms();
        let s = arrive(&mut r, &mut l, case, Shape::Other);
        if !other(&s) {
            continue;
        }
        cases += 1;
        if !s.adv() && (l.row().rtt.smoothed_rtt() != srtt || l.conn().rto_ms() != rto) {
            moved_without_advance += 1;
            eprintln!("moved: {}", s.what());
        }
    }
    assert!(cases > 100);
    assert_eq!(moved_without_advance, 0);
}

// The fixed runs behind the FALSE rows.

/// R1 on ESTABLISHED (est_bare_adv_leaf_0), SACK on, Reno or CUBIC, ECN either: SACK
/// recovery entered at SND.UNA = U with SND.MAX = M (recover = M - 1); the recovery sends new
/// data past M; the peer's bare FIN acknowledges M (covers recover: `repairs`) with a SACK
/// block for three segments above a hole at M. `recovery_ack` ends the episode (cwnd :=
/// ssthresh) and `enter_sack_recovery` enters a new one on the same ACK, so `advEntered`
/// holds and `pinCong = none`, while `AdvReactionOk`'s clause `repairs a tr x = true ->
/// exists c, optCong = some c /\ ...` needs `some`.
fn reenter_on_repairing_ack(start: Start, algorithm: Algorithm, ecn: bool, text: &[u8]) {
    let mut l = Link::open(algorithm, ecn, true, 77);
    l.grow(20);
    if start == Start::CloseWait {
        let (seq, una) = (l.peer, l.row().send.una);
        l.now += 1;
        l.seg(seq, una, FIN | ACK, &[], &[]);
        l.peer += 1;
        l.drain();
    }
    l.write(90);
    l.drain();
    if start == Start::FinWait1 {
        l.a.rows[0].close().unwrap();
        l.drain();
    }
    let mss = l.mss();
    let (u, m) = (l.row().send.una, l.row().send.max);
    l.ack(u, &[(u + mss, m)], false);
    assert_eq!(l.row().congestion.recovery, Recovery::Fast);
    assert_eq!(l.row().congestion.recover, m - 1);
    l.drain();
    // Duplicate ACKs with the same block clock out new data past M (RFC 6675 NextSeg rule 2).
    for _ in 0..40 {
        if l.row().send.max >= m + 4 * mss {
            break;
        }
        l.ack(u, &[(u + mss, m)], false);
        l.drain();
    }
    let m2 = l.row().send.max;
    assert!(
        m2 >= m + 4 * mss,
        "recovery sent new data past M: {m2} vs {m}"
    );
    let before = *l.row();
    let (seq, ack) = (l.peer, m);
    l.now += 1;
    l.seg(seq, ack, FIN | ACK, text, &[(m + mss, m + 4 * mss)]);
    let after = *l.row();
    assert!(
        ack > before.congestion.recover,
        "repairs: the ACK covers recover"
    );
    let exit = l
        .conn()
        .recovery_exit
        .expect("R1: the exit's congestion record before the re-entry");
    assert_eq!(
        exit.cwnd, exit.ssthresh,
        "R1: the exit record deflates cwnd to ssthresh"
    );
    assert!(exit.cwnd <= exit.ssthresh);
    assert_eq!(before.congestion.recovery, Recovery::Fast);
    assert_eq!(after.send.una, m);
    assert_eq!(
        after.congestion.recovery,
        Recovery::Fast,
        "re-entered on the same ACK"
    );
    assert_eq!(after.congestion.recover, after.send.max - 1);
    if start != Start::CloseWait {
        assert!(
            after.state != before.state,
            "the FIN was taken: {:?}",
            after.state
        );
    }
}

#[test]
fn est_bare_adv_leaf_0_is_false_reentry_on_repairing_fin() {
    for algorithm in ALGORITHMS {
        for ecn in [false, true] {
            reenter_on_repairing_ack(Start::Established, algorithm, ecn, &[]);
        }
    }
}

#[test]
fn close_wait_dup_leaf_0_is_false_reentry_on_repairing_fin() {
    for algorithm in ALGORITHMS {
        reenter_on_repairing_ack(Start::CloseWait, algorithm, false, &[]);
    }
}

#[test]
fn fin_wait_1_bare_leaf_0_is_false_reentry_on_repairing_fin() {
    for algorithm in ALGORITHMS {
        reenter_on_repairing_ack(Start::FinWait1, algorithm, true, &[]);
    }
}

#[test]
fn other_fin_3_is_false_reentry_on_repairing_text_fin() {
    for algorithm in ALGORITHMS {
        reenter_on_repairing_ack(Start::Established, algorithm, false, b"hello");
    }
}

/// The record changes on a repeated ACK without an ECN cut: in SACK recovery cwnd falls by
/// the octets sent again since the ACK before. RFC 6675 section 5, step C.4: "The estimate of
/// the amount of data outstanding in the network must be updated by incrementing pipe by the
/// number of octets transmitted in (C.1)."
#[test]
fn close_wait_dup_leaf_1_cwnd_falls_by_what_went_again() {
    let mut l = Link::open(Algorithm::Reno, false, true, 7);
    l.grow(13);
    l.write(11);
    l.drain();
    let (una, mss) = (l.row().send.una, l.mss());
    assert_eq!(l.row().send.max, una + 11 * mss);
    // The first two segments are lost, the next five arrived.
    let block = [(una + 2 * mss, una + 7 * mss)];
    l.ack(una, &block, false);
    for _ in 0..19 {
        l.drain();
        l.ack(una, &block, false);
    }
    l.drain();
    l.ack(una + mss, &block, false);
    let ssthresh = l.row().congestion.ssthresh;
    // Of the ten segments in flight, the four past the block are in the network.
    assert_eq!(l.row().congestion.cwnd, ssthresh + 6 * mss);
    assert_eq!(l.drain(), 1, "the second lost segment goes again");
    let peer = l.peer;
    l.seg(peer, una + mss, FIN | ACK, &[], &block);
    let congestion = l.row().congestion;
    assert_eq!(congestion.recovery, Recovery::Fast);
    assert_eq!(congestion.ssthresh, ssthresh);
    // Now that segment is in the network too.
    assert_eq!(congestion.cwnd, ssthresh + 5 * mss);
}

/// R2 in FIN-WAIT-1 past our SYN (finWait1_bare_leaf_0; with text, other_fin_3): ECN on, no
/// cut before (marker 0 below SND.UNA), data and our FIN outstanding; the peer's FIN with
/// ECN-Echo acknowledges everything. `eceCut c sg` holds, no SACK entry, so `pinCwndRed =
/// true`; the arrival enters TIME-WAIT, while `AdvReactionOk` needs `timeWait a p1 = false`
/// when `emitCwndRed = true`. The native code cuts (CWR owed, marker at the data end) on the
/// way into TIME-WAIT.
fn ece_fin_into_time_wait(algorithm: Algorithm, text: &[u8]) {
    let mut l = Link::open(algorithm, true, false, 5);
    l.grow(4);
    l.write(3);
    l.a.rows[0].close().unwrap();
    l.drain();
    let before = *l.row();
    assert_eq!(before.state, State::FinWait1);
    assert!(before.send.iss < before.send.una);
    assert!(before.ecn.reduced_until < before.send.una, "no cut yet");
    assert!(data_end(&before) > before.ecn.reduced_until);
    let (seq, max) = (l.peer, before.send.max);
    l.now += 1;
    l.seg(seq, max, FIN | ACK | ECE, text, &[]);
    let after = *l.row();
    assert_eq!(after.state, State::TimeWait);
    assert_ne!(after.congestion.recovery, Recovery::Fast, "no SACK entry");
    assert!(after.ecn.cwr_owed, "handle_ece cut");
    assert_eq!(after.ecn.reduced_until, data_end(&before));
}

#[test]
fn fin_wait_1_bare_leaf_0_is_false_ece_fin_into_time_wait() {
    for algorithm in ALGORITHMS {
        ece_fin_into_time_wait(algorithm, &[]);
    }
}

#[test]
fn other_fin_3_is_false_ece_text_fin_into_time_wait() {
    for algorithm in ALGORITHMS {
        ece_fin_into_time_wait(algorithm, b"bye");
    }
}

/// finWait1_bare at SND.UNA = ISS: ECN agreed in the passive open, CLOSE in SYN-RECEIVED, the
/// peer's FIN with ECN-Echo acknowledges our SYN and FIN. `handle_ece` runs while SND.UNA = ISS,
/// so it does not cut (RFC 3168 section 6.1.1: nothing we sent was ECN-Capable); the arrival
/// enters TIME-WAIT.
#[test]
fn fin_wait_1_bare_ece_fin_at_iss_into_time_wait_no_cut() {
    for algorithm in ALGORITHMS {
        let mut l = Link::fin_wait_1_at_iss(algorithm, true, false, 3);
        let before = *l.row();
        assert_eq!(before.ecn.reduced_until, 0);
        let (seq, max) = (l.peer, before.send.max);
        l.now += 1;
        l.seg(seq, max, FIN | ACK | ECE, &[], &[]);
        let after = *l.row();
        assert_eq!(after.state, State::TimeWait);
        assert!(!after.ecn.cwr_owed, "no handle_ece cut at SND.UNA = ISS");
        assert_eq!(after.ecn.reduced_until, before.ecn.reduced_until);
        assert!(after.congestion.ssthresh >= before.congestion.ssthresh);
    }
}

/// other_fin's ReactionStep at SND.UNA = ISS on an ACK that does not advance: ECN agreed in
/// the passive open, CLOSE in SYN-RECEIVED, the peer's FIN with ECN-Echo and SEG.ACK = ISS (our
/// SYN not acknowledged). We have sent no ECT packet before our SYN is acknowledged (RFC 3168
/// section 6.1.1), so the ECN-Echo reports nothing about our data: `handle_ece` records no
/// congestion (the arrival is refused, the row stays FIN-WAIT-1).
#[test]
fn other_fin_nonadv_ece_fin_at_iss_records_no_congestion() {
    for algorithm in ALGORITHMS {
        let mut l = Link::fin_wait_1_at_iss(algorithm, true, false, 3);
        let before = *l.row();
        assert_eq!(before.ecn.reduced_until, 0);
        let (seq, iss) = (l.peer, before.send.iss);
        l.now += 1;
        l.seg(seq, iss, FIN | ACK | ECE, &[], &[]);
        let after = *l.row();
        assert_eq!(after.state, State::FinWait1);
        assert_eq!(
            after.send.una, after.send.iss,
            "our SYN still unacknowledged"
        );
        assert!(
            !after.ecn.cwr_owed,
            "no ECN-Echo cut before our SYN is acknowledged"
        );
        assert_eq!(after.congestion.cwnd, before.congestion.cwnd);
        assert_eq!(after.congestion.ssthresh, before.congestion.ssthresh);
        assert_eq!(after.ecn.reduced_until, before.ecn.reduced_until);
        assert_eq!(after.ecn.timer_hold, before.ecn.timer_hold);
    }
}

/// Every start the searches use is reachable and has the facts the statements assume.
#[test]
fn starts_are_reachable() {
    let mut r = Rng(1);
    for start in STARTS_ALL {
        for algorithm in ALGORITHMS {
            for (ecn, sack) in [(false, false), (true, true)] {
                let (l, _) = build(&mut r, start, algorithm, ecn, sack);
                let row = l.row();
                match start {
                    Start::Established => assert_eq!(row.state, State::Established),
                    Start::CloseWait => {
                        assert_eq!(row.state, State::CloseWait);
                        assert!(row.recv.fin);
                    }
                    Start::FinWait1 => {
                        assert_eq!(row.state, State::FinWait1);
                        assert!(row.send.iss < row.send.una);
                    }
                    Start::FinWait1AtIss => {
                        assert_eq!(row.state, State::FinWait1);
                        assert_eq!(row.send.una, row.send.iss);
                    }
                    Start::FinWait2 => {
                        assert_eq!(row.state, State::FinWait2);
                        assert_eq!(row.send.una, row.send.max);
                    }
                }
            }
        }
    }
}

/// other_fin case (A), a FIN taken in order (RFC 9293 section 3.10.7.4, eighth check), its
/// native half per state move: the row not holding the peer FIN before takes it, RCV.NXT moves
/// past the text and the FIN, nothing stays held (the decision queues nothing), and the state
/// moves ESTABLISHED -> CLOSE-WAIT, FIN-WAIT-1 -> CLOSING (our FIN not acknowledged) or
/// -> TIME-WAIT (acknowledged), FIN-WAIT-2 -> TIME-WAIT. Every move is reached with text, and
/// the ACK classes (advancing, not advancing, SACK entry, ECN-Echo cut) are reached.
#[test]
fn other_fin_case_a_moves() {
    let taken = |s: &Seen| other(s) && !s.before.recv.fin && s.after.recv.fin;
    let f = search(0x0a, CASES, &OTHER_STARTS, Shape::Other, taken, |s, f| {
        let b = &s.before;
        let a = &s.after;
        let lift = lift_seq(b.recv.next, wire(s.arrival.seq));
        if lift > b.recv.next {
            f.fail("A FIN taken with SEG.SEQ above RCV.NXT", s);
        }
        if s.rcv_next_after != lift + s.arrival.text as u64 + 1 {
            if s.kept_before.is_some() {
                f.hit("kept FIN before: not case A");
                return;
            }
            eprintln!(
                "next before {} after {} lift {} text {} state {:?}",
                b.recv.next, s.rcv_next_after, lift, s.arrival.text, a.state
            );
            f.fail("A RCV.NXT after is not SEG.SEQ + text + 1", s);
        }
        if a.state != State::TimeWait && !s.queue.is_empty() {
            f.fail("A held positions after the FIN is taken", s);
        }
        let fin_acked = match b.send.fin {
            Fin::Sent(at) => s.ack() > at,
            _ => false,
        };
        let mv: &'static str = match (b.state, a.state) {
            (State::Established, State::CloseWait) => "EST->CW",
            (State::FinWait1, State::Closing) if !fin_acked => "FW1->CLOSING",
            (State::FinWait1, State::TimeWait) if fin_acked => "FW1->TW",
            (State::FinWait2, State::TimeWait) => "FW2->TW",
            _ => {
                f.fail("A state move not RFC 9293 3.10.7.4", s);
                return;
            }
        };
        f.hit(mv);
        if s.arrival.text > 0 {
            f.hit(match mv {
                "EST->CW" => "EST->CW text",
                "FW1->CLOSING" => "FW1->CLOSING text",
                "FW1->TW" => "FW1->TW text",
                _ => "FW2->TW text",
            });
        }
        if s.arrival.urg {
            f.hit("urg");
        }
        let class: &'static str = if s.entered() {
            "entry"
        } else if s.ece_cut() {
            "ece cut"
        } else if s.adv() {
            "advancing"
        } else {
            "not advancing"
        };
        f.hit(class);
    });
    f.assert(
        "other_fin_case_a",
        &[],
        &[
            "EST->CW text",
            "FW1->CLOSING text",
            "FW1->TW text",
            "FW2->TW text",
            "urg",
            "advancing",
            "not advancing",
            "entry",
            "ece cut",
        ],
    );
}
