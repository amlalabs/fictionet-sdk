//! Native tests for premises of the TCP proofs (closeGoInputs,
//! the reduction marker and its `reduced_window_guard` clauses,
//! dataQuietLeaf, rowEmitMinimal, synRecvGoInputs). Each claim is translated
//! to what it says about the native rows, and checked two ways:
//!
//! * a randomized search (`search`): two hosts of ours joined by a channel
//!   that drops, duplicates, reorders and CE-marks segments, flips ECN-Echo
//!   on ACKs, defers the link, switches congestion control, reconnects
//!   through TIME-WAIT, with random sends, reads (zero windows), closes,
//!   keep-alives and timer runs, under random Timestamps / ECN / SACK /
//!   Reno-CUBIC options. After every call into a host the claims are checked
//!   on both rows; each claim counts the cases that reached its premise;
//! * targeted runs for the cases a random run reaches too rarely.
//!
//! The claim's spec side, where it has one, is modeled from the native
//! events of the run (the reduction log of `lastReductionOffset`, the last
//! send of `lastSend`, the window adoption of `sndStep`); the model is
//! written beside each check.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;
use crate::common::FireTimers;
use crate::common::Opens;

use std::collections::BTreeMap;

use common::*;
use fictionet_core::layer::Layer;
use fictionet_layer_tcp::{
    Algorithm, Bound, CYCLE, Ecn, Ends, FAR, Fin, Incarnation, Isn, KeepAlive, Recovery, Sack,
    Stamps, State, Syns, lift_seq, wire,
};
use fictionet_proto_tcp::segment::{self, Outgoing, Permitted, SackBlock, Summary, Timestamps};

/// `LARGEST_WINDOW` (congestion.rs), the ceiling of the planned
/// `cwnd_le_largest` clause.
const LARGEST: u64 = 1_073_725_440;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n.max(1)
    }
    fn chance(&mut self, percent: u64) -> bool {
        self.below(100) < percent
    }
}

fn four_tuple(s: State) -> bool {
    !matches!(s, State::Closed | State::Listen)
}

fn ecn_on(r: &Incarnation) -> bool {
    matches!(r.agreed.ecn, Ecn::On)
}

fn sack_on(r: &Incarnation) -> bool {
    matches!(r.agreed.sack, Sack::On)
}

/// `eceDataEnd`: SND.MAX less our FIN when it is sent.
fn data_end(r: &Incarnation) -> u64 {
    if matches!(r.send.fin, Fin::Sent(_)) {
        r.send.max.saturating_sub(1)
    } else {
        r.send.max
    }
}

/// `sentNew`: new data octets sent (no SYN, no FIN).
fn sent_new(r: &Incarnation) -> u64 {
    data_end(r).saturating_sub(r.send.iss + 1)
}

/// `ackedStreamOffset`: data octets acknowledged.
fn acked(r: &Incarnation) -> u64 {
    r.send.una.min(data_end(r)).saturating_sub(r.send.iss + 1)
}

/// `handle_ece`'s guard: our SYN unacknowledged, or inside a reduced window: no cut.
fn ece_guard(r: &Incarnation) -> bool {
    r.send.una == r.send.iss
        || r.send.una < r.ecn.reduced_until
        || data_end(r) <= r.ecn.reduced_until
}

/// `reducedThisWindow` for a last reduction at offset `off`.
fn reduced_this_window(off: Option<u64>, r: &Incarnation) -> bool {
    match off {
        Some(off) => acked(r) < off || sent_new(r) <= off,
        None => false,
    }
}

/// One send of an octet range, the spec's `lastSend` record: the time and
/// the RTO it carries (the RTO at the send, replaced by the RTO after each
/// RTT sample or SYN RTO reinitialization).
#[derive(Clone, Copy, Debug)]
struct SendRec {
    start: u64,
    end: u64,
    at: u64,
    rto: u128,
}

/// The model kept for one row.
#[derive(Clone, Default)]
struct Model {
    /// The incarnation the model belongs to (its ISS).
    iss: Option<u64>,
    /// `lastReductionOffset`, with the deflation of the reduction marker
    /// (acksNew or SACK agreed, in recovery or a loss episode).
    last_red: Option<u64>,
    /// The same with the candidate's deflation (acksNew only).
    last_red_candidate: Option<u64>,
    sends: Vec<SendRec>,
    /// A passive row whose spec send window is still `none`: no processed
    /// ACK with SND.UNA <= SEG.ACK <= SND.NXT since its SYN,ACK was planned.
    wnd_none: bool,
    /// The row was made by `accept_syn` (LISTEN or TIME-WAIT reopen).
    passive: bool,
    /// probesAnswered's history: an effective probe was sent (one octet at
    /// SND.UNA at SND.WND = 0), and an ACK was processed after the last one.
    probe_sent: bool,
    probe_acked: bool,
}

#[derive(Clone)]
struct Violation {
    seed: u64,
    step: usize,
    host: usize,
    msg: String,
}

impl core::fmt::Debug for Violation {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Violation")
            .field("seed", &self.seed)
            .field("step", &self.step)
            .field("host", &self.host)
            .field("msg", &self.msg)
            .finish()
    }
}

#[derive(Default)]
struct Report {
    /// Claim -> cases that reached its premise.
    reached: BTreeMap<&'static str, u64>,
    /// Claim -> violations (first few).
    violations: BTreeMap<&'static str, Vec<Violation>>,
    violation_counts: BTreeMap<&'static str, u64>,
    episodes: u64,
    steps: u64,
}

impl Report {
    fn reach(&mut self, claim: &'static str) {
        *self.reached.entry(claim).or_default() += 1;
    }
    fn fail(&mut self, claim: &'static str, v: Violation) {
        *self.violation_counts.entry(claim).or_default() += 1;
        let list = self.violations.entry(claim).or_default();
        if list.len() < 3 {
            list.push(v);
        }
    }
}

/// What the search knows of one host call.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Call {
    /// A segment taken: flags, lifted ACK (against the row's SND.UNA before),
    /// text length, SACK blocks present, URG.
    Take {
        flags: u8,
        ack: u64,
        text: usize,
        sack: bool,
        window: u16,
        seq: u32,
        tsval: Option<u32>,
    },
    Pull,
    Tick,
    User,
}

struct Pkt {
    to: usize,
    bytes: Vec<u8>,
    ce: bool,
}

struct Episode {
    seed: u64,
    rng: Rng,
    hosts: [Host; 2],
    models: [Model; 2],
    chan: Vec<Pkt>,
    now: u64,
    step: usize,
    sack: bool,
    p_drop: u64,
    p_dup: u64,
    p_ce: u64,
    p_ece: u64,
    ends: Ends,
    /// CUBIC on the row of the host being called, before the call.
    cubic: bool,
    /// 0: plain; 1: closes from the start (CLOSING at ISS, LAST-ACK);
    /// 2: bulk with heavy loss, duplication and ECN-Echo (fast recovery);
    /// 3: simultaneous open. Modes 1 and 3 also rewind ACK numbers.
    mode: u64,
    p_rewind: u64,
}

fn net_into(to: usize) -> segment::Network {
    if to == 0 { B_TO_A } else { A_TO_B }
}

impl Episode {
    fn new(seed: u64) -> Self {
        let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        let bytes = [4096usize, 16384, 65536][rng.below(3) as usize];
        let ts = rng.chance(50);
        let ecn = rng.chance(70);
        let sack = rng.chance(60);
        let mode = rng.below(4);
        let mut a = made(bytes, seed as u32);
        let mut b = made(bytes, (seed as u32).wrapping_mul(7).wrapping_add(900_000));
        let ends = Ends {
            network: A_TO_B,
            local_port: 10000,
            remote_port: 80,
        };
        let now = 1 + rng.below(1000);
        if mode == 3 {
            // Simultaneous open: both ends active, the SYNs cross.
            let back = Ends {
                network: B_TO_A,
                local_port: 80,
                remote_port: 10000,
            };
            b.connect(0, back, now).unwrap();
        } else {
            b.listen(0, 80, Bound::Any).unwrap();
        }
        a.connect(0, ends, now).unwrap();
        for h in [&mut a, &mut b] {
            h.rows[0].set_timestamps(ts);
            h.rows[0].set_ecn(ecn);
            if rng.chance(50) {
                h.rows[0].set_congestion_control(Algorithm::Cubic);
            }
            h.rows[0].set_nagle(rng.chance(30));
            if rng.chance(20) {
                h.rows[0].set_keep_alive(1000 + rng.below(20_000));
            }
        }
        let p_drop = if mode == 2 {
            [10, 20, 30][rng.below(3) as usize]
        } else {
            [0, 2, 5, 10, 25][rng.below(5) as usize]
        };
        let p_dup = [0, 3, 10, 30][rng.below(4) as usize];
        let p_ce = if ecn {
            [0, 3, 10, 30][rng.below(4) as usize]
        } else {
            0
        };
        let p_ece = if ecn {
            [0, 3, 10][rng.below(3) as usize]
        } else {
            0
        };
        let p_rewind = if mode == 1 || mode == 3 {
            [0, 5, 20][rng.below(3) as usize]
        } else {
            0
        };
        let mut e = Self {
            seed,
            rng,
            hosts: [a, b],
            models: [Model::default(), Model::default()],
            chan: Vec::new(),
            now,
            step: 0,
            sack,
            p_drop,
            p_dup,
            p_ce,
            p_ece,
            ends,
            cubic: false,
            mode,
            p_rewind,
        };
        e.sync_models();
        e
    }

    fn sync_models(&mut self) {
        for i in 0..2 {
            let r = self.hosts[i].rows[0].incarnation;
            let from_tw = self.hosts[i].rows[0].reopen.from_tw;
            let iss = four_tuple(r.state).then_some(r.send.iss);
            if self.models[i].iss != iss {
                // A row made by `accept_syn` (LISTEN, opened passively) or a
                // TIME-WAIT reopen. A SYN-SENT row that took a crossing SYN is
                // SYN-RECEIVED too, with its crossing marker Settled when the
                // peer SYN beat our first SYN, but it was opened actively: its
                // initial WL2 is the peer SYN's ACK field (initialWl2), not ISS.
                let passive = r.state == State::SynReceived
                    && (r.opened == fictionet_layer_tcp::Opened::Passive || from_tw);
                self.models[i] = Model {
                    iss,
                    passive,
                    wnd_none: passive,
                    ..Model::default()
                };
            }
        }
    }

    /// Runs `f` on host `i` and checks every claim on the result.
    fn call(&mut self, i: usize, call: Call, rep: &mut Report, f: impl FnOnce(&mut Host, u64)) {
        let pre = self.hosts[i].rows[0].incarnation;
        let pre_rto = pre.rtt.rto();
        let pre_srtt = pre.rtt.smoothed_rtt();
        let now = self.now;
        self.cubic = matches!(self.hosts[i].rows[0].settings.algorithm, Algorithm::Cubic);
        f(&mut self.hosts[i], now);
        let post = self.hosts[i].rows[0].incarnation;
        if std::env::var_os("FALSIFY_TRACE").is_some() {
            let tag = match call {
                Call::Take {
                    flags, ack, text, ..
                } => {
                    format!("take flags {flags:#x} ack {ack} text {text}")
                }
                Call::Pull => "pull".into(),
                Call::Tick => "tick".into(),
                Call::User => "user".into(),
            };
            eprintln!(
                "[{} h{i} t{now}] {tag}: {:?}->{:?} iss {} una {} nxt {} heard {} max {} wl1 {} wl2 {} irs {} ru {} cwnd {} ssthresh {} rec {:?} timer {}",
                self.step,
                pre.state,
                post.state,
                post.send.iss,
                post.send.una,
                post.send.next,
                post.last_heard,
                post.send.max,
                post.send.wl1,
                post.send.wl2,
                post.recv.irs,
                post.ecn.reduced_until,
                post.congestion.cwnd,
                post.congestion.ssthresh,
                post.congestion.recovery,
                post.timers.retransmit
            );
        }
        // A new incarnation: the model starts again (the checks need a row
        // that existed before and after).
        let same = four_tuple(pre.state)
            && four_tuple(post.state)
            && pre.send.iss == post.send.iss
            && self.models[i].iss == Some(pre.send.iss);
        if !same {
            self.sync_models();
            self.row_checks(i, rep);
            return;
        }
        self.event_checks(i, call, &pre, &post, pre_rto, pre_srtt, rep);
        // A pull's row is checked once its send is in the model (pull_all).
        if call != Call::Pull {
            self.row_checks(i, rep);
        }
    }

    fn violation(&self, i: usize, msg: String) -> Violation {
        Violation {
            seed: self.seed,
            step: self.step,
            host: i,
            msg,
        }
    }

    /// The claims stated on one row at any time.
    fn row_checks(&mut self, i: usize, rep: &mut Report) {
        let r = self.hosts[i].rows[0].incarnation;
        if !four_tuple(r.state) {
            return;
        }
        // reduced_window_guard (Round 12): ECN on -> fast recovery ->
        // SND.UNA <= recover < reduced_until.
        if r.congestion.recovery == Recovery::Fast {
            rep.reach("fast_una_le");
            if r.send.una > r.congestion.recover {
                let v = self.violation(
                    i,
                    format!(
                        "{:?} Fast: una {} > recover {}",
                        r.state, r.send.una, r.congestion.recover
                    ),
                );
                rep.fail("fast_una_le", v);
            }
            if ecn_on(&r) {
                rep.reach("rwg_fast_recover_lt_reduced_until");
                if r.congestion.recover >= r.ecn.reduced_until {
                    let v = self.violation(
                        i,
                        format!(
                            "{:?} Fast ECN on: recover {} >= reduced_until {} (una {} max {})",
                            r.state,
                            r.congestion.recover,
                            r.ecn.reduced_until,
                            r.send.una,
                            r.send.max
                        ),
                    );
                    rep.fail("rwg_fast_recover_lt_reduced_until", v);
                }
            }
        }
        // rmi_ecn_hold_clear_expired_markerCovers: four-tuple, SND.UNA =
        // SND.MAX, timer_hold -> ISS + 1 <= data end.
        if r.ecn.timer_hold && r.send.una == r.send.max {
            rep.reach("rmi_ecn_hold_clear_expired_markerCovers");
            if r.send.iss + 1 > data_end(&r) {
                let v = self.violation(
                    i,
                    format!(
                        "{:?} hold, una = max = {}, iss {}, data end {}",
                        r.state,
                        r.send.max,
                        r.send.iss,
                        data_end(&r)
                    ),
                );
                rep.fail("rmi_ecn_hold_clear_expired_markerCovers", v);
            }
        }
        // Reduction marker Round 15 (A): timer_hold -> ISS < SND.UNA, every
        // state with a four-tuple (SYN-RECEIVED, FIN-WAIT-1, CLOSING at
        // SND.UNA = ISS included).
        if r.ecn.timer_hold {
            rep.reach("hold_iss_lt_una");
            rep.reach(match r.state {
                State::SynSent => "hold_iss_lt_una/SynSent",
                State::SynReceived => "hold_iss_lt_una/SynReceived",
                State::FinWait1 => "hold_iss_lt_una/FinWait1",
                State::Closing => "hold_iss_lt_una/Closing",
                _ => "hold_iss_lt_una/other",
            });
            if r.send.iss >= r.send.una {
                let v = self.violation(
                    i,
                    format!(
                        "{:?} hold with una {} <= iss {} (max {})",
                        r.state, r.send.una, r.send.iss, r.send.max
                    ),
                );
                rep.fail("hold_iss_lt_una", v);
            }
        }
        // Round 15 (A) made inductive: at SND.UNA = ISS no hold, and a
        // window of at most one SMSS has handle_ece's guard (data end <=
        // reduced_until), so an ECN-Echo at SND.UNA = ISS sets no hold.
        if r.send.una == r.send.iss {
            rep.reach("iss_guard");
            rep.reach(match r.state {
                State::SynSent => "iss_guard/SynSent",
                State::SynReceived => "iss_guard/SynReceived",
                State::FinWait1 => "iss_guard/FinWait1",
                State::Closing => "iss_guard/Closing",
                _ => "iss_guard/other",
            });
            let small = r.congestion.cwnd <= r.congestion.mss;
            if small {
                rep.reach("iss_guard_small");
            }
            if r.ecn.timer_hold || (small && data_end(&r) > r.ecn.reduced_until) {
                let v = self.violation(
                    i,
                    format!(
                        "{:?} una = iss {}: hold {} cwnd {} mss {} data end {} reduced_until {}",
                        r.state,
                        r.send.iss,
                        r.ecn.timer_hold,
                        r.congestion.cwnd,
                        r.congestion.mss,
                        data_end(&r),
                        r.ecn.reduced_until
                    ),
                );
                rep.fail("iss_guard", v);
            }
        }
        // Round 21 (SeatReads): a row whose ISS is still to be chosen
        // (SYN-SENT / SYN-RECEIVED, SND.MAX = ISS, isn Due) has a window
        // above one SMSS: the initial window (connect, accept_syn), lowered
        // only by lowered_before_data or an SMSS-only PMTU drop.
        if matches!(r.state, State::SynSent | State::SynReceived)
            && r.send.max == r.send.iss
            && matches!(r.isn, Isn::Due)
        {
            rep.reach("seat_cwnd");
            rep.reach(match r.state {
                State::SynSent => "seat_cwnd/SynSent",
                _ => "seat_cwnd/SynReceived",
            });
            if r.congestion.mss >= r.congestion.cwnd {
                let v = self.violation(
                    i,
                    format!(
                        "{:?} unseated: cwnd {} <= mss {}",
                        r.state, r.congestion.cwnd, r.congestion.mss
                    ),
                );
                rep.fail("seat_cwnd", v);
            }
        }
        // Round 15 (B): our FIN sent at at' -> at' < SND.MAX.
        if let Fin::Sent(at) = r.send.fin {
            rep.reach("fin_sent_lt_max");
            if at >= r.send.max {
                let v = self.violation(
                    i,
                    format!(
                        "{:?} FIN sent at {at} but max {} (una {} iss {})",
                        r.state, r.send.max, r.send.una, r.send.iss
                    ),
                );
                rep.fail("fin_sent_lt_max", v);
            }
        }
        // cwnd_le_largest: cwnd, ssthresh <= LARGEST_WINDOW.
        rep.reach("cwnd_le_largest");
        if r.congestion.cwnd > LARGEST || r.congestion.ssthresh > LARGEST {
            let v = self.violation(
                i,
                format!(
                    "cwnd {} ssthresh {} > {LARGEST}",
                    r.congestion.cwnd, r.congestion.ssthresh
                ),
            );
            rep.fail("cwnd_le_largest", v);
        }
        // syn_sent_timeout_cwnd (Round 19): SYN-SENT /\ recovery = Timeout
        // -> cwnd <= SMSS (congestion::timeout / cubic_timeout set cwnd := mss).
        if r.state == State::SynSent && r.congestion.recovery == Recovery::Timeout {
            rep.reach("syn_sent_timeout_cwnd");
            if r.congestion.cwnd > r.congestion.mss {
                let v = self.violation(
                    i,
                    format!(
                        "SYN-SENT Timeout: cwnd {} > SMSS {}",
                        r.congestion.cwnd, r.congestion.mss
                    ),
                );
                rep.fail("syn_sent_timeout_cwnd", v);
            }
        }
        // mss_pos: 0 < SMSS (congestion.mss) on every
        // row with a four-tuple.
        rep.reach("mss_pos");
        if r.congestion.mss == 0 {
            let v = self.violation(
                i,
                format!(
                    "{:?} SMSS 0 (send_mss {} cwnd {} una {} iss {})",
                    r.state, r.agreed.send_mss, r.congestion.cwnd, r.send.una, r.send.iss
                ),
            );
            rep.fail("mss_pos", v);
        }
        // retrans_timer_ge_lastSend: timer armed, SND.UNA < SND.MAX ->
        // lastSend(SND.UNA) = (t0, r0) -> t0 + r0 <= timer.
        if r.timers.retransmit != FAR && r.send.una < r.send.max {
            let una = r.send.una;
            if let Some(s) = self.models[i]
                .sends
                .iter()
                .rev()
                .find(|s| s.start <= una && una < s.end)
            {
                rep.reach("retrans_timer_ge_lastSend");
                if u128::from(s.at) + s.rto > u128::from(r.timers.retransmit) {
                    let v = self.violation(
                        i,
                        format!(
                            "{:?} una {} last sent at {} rto {} but timer {} (now {})",
                            r.state, una, s.at, s.rto, r.timers.retransmit, self.now
                        ),
                    );
                    rep.fail("retrans_timer_ge_lastSend", v);
                }
            }
        }
        // alive_sync 3rd conjunct: not TIME-WAIT -> ((SND.WND = 0 and
        // probe_answered) <-> probesAnswered), probesAnswered = adoptedZero
        // (SND.WND = 0 by snd_sync) and an ACK processed after the last
        // effective probe.
        if r.state != State::TimeWait {
            let m = &self.models[i];
            let native =
                r.send.window == 0 && r.probe_answered == fictionet_layer_tcp::Answered::Yes;
            let spec = r.send.window == 0 && m.probe_sent && m.probe_acked;
            if m.probe_sent {
                rep.reach("alive_sync_probes_answered");
            }
            if native != spec {
                let v = self.violation(
                    i,
                    format!(
                        "{:?} window {} probe_answered {:?} probe_seen {} stamps {:?}: spec probe sent {} acked {}",
                        r.state,
                        r.send.window,
                        r.probe_answered,
                        r.retrans.probe_seen,
                        r.agreed.stamps,
                        m.probe_sent,
                        m.probe_acked
                    ),
                );
                rep.fail("alive_sync_probes_answered", v);
            }
        }
        // snd_sync 7th conjunct: not TIME-WAIT, peer SYN processed, spec
        // window none -> wl1 = IRS, wl2 = ISS.
        let m = &self.models[i];
        if m.passive && m.wnd_none && r.state != State::TimeWait && r.send.max > r.send.iss {
            rep.reach("snd_sync_wnd_none_wl");
            if r.send.wl1 != r.recv.irs || r.send.wl2 != r.send.iss {
                let v = self.violation(
                    i,
                    format!(
                        "{:?} spec wnd none: wl1 {} (irs {}) wl2 {} (iss {})",
                        r.state, r.send.wl1, r.recv.irs, r.send.wl2, r.send.iss
                    ),
                );
                rep.fail("snd_sync_wnd_none_wl", v);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn event_checks(
        &mut self,
        i: usize,
        call: Call,
        p: &Incarnation,
        q: &Incarnation,
        pre_rto: u128,
        pre_srtt: Option<u64>,
        rep: &mut Report,
    ) {
        let now = self.now;
        let (seed, stepn, cubic) = (self.seed, self.step, self.cubic);
        // RTT samples and the SYN RTO reinitialization replace the RTO of
        // every last send (lastSend's `.rtt` and `synRtoReinit` arms).
        if matches!(call, Call::Take { .. })
            && (q.rtt.rto() != pre_rto || q.rtt.smoothed_rtt() != pre_srtt)
        {
            for s in &mut self.models[i].sends {
                s.rto = q.rtt.rto();
            }
        }
        // Timer expiry (`.timerExpired`): a reduction at sentNew, unless only
        // a zero-window probe's octet was outstanding
        // (`onlyZeroWindowProbeOutstanding`): that expiry cuts nothing.
        let fired = p.timers.retransmit != FAR
            && p.timers.retransmit <= now
            && !matches!(call, Call::Take { .. } | Call::User)
            && (!(p.ecn.timer_hold && p.send.max == p.send.una) || q.rtt.rto() > pre_rto);
        let probe_only = p.send.window == 0
            && p.state != State::SynSent
            && p.state != State::SynReceived
            && !p.flight_beyond_probe();
        let m = &mut self.models[i];
        if fired && !probe_only {
            m.last_red = Some(sent_new(p));
            m.last_red_candidate = Some(sent_new(p));
        }
        if let Call::Take {
            flags,
            ack,
            text,
            sack,
            window,
            seq,
            tsval,
        } = call
        {
            let ece = flags & F_ECE != 0;
            let ackf = flags & F_ACK != 0;
            let fin = flags & F_FIN != 0;
            let syn = flags & F_SYN != 0;
            let rst = flags & F_RST != 0;
            let entered =
                p.congestion.recovery != Recovery::Fast && q.congestion.recovery == Recovery::Fast;
            let cut = ece
                && ecn_on(p)
                && q.ecn.cwr_owed
                && (!p.ecn.cwr_owed || q.ecn.reduced_until != p.ecn.reduced_until)
                && !ece_guard(p)
                && q.ecn.reduced_until == data_end(p);
            // eceCut -> reducedThisWindow = false (reduced_window_guard's
            // consumer; classS_cut_out / classD_out / synRecvGoInputs /
            // data-quiet URG+cut). Checked on the log before the arrival.
            if cut {
                let claim = if p.state == State::SynReceived {
                    "synRecv_eceCut_not_reduced"
                } else if p.congestion.cwnd <= p.congestion.mss {
                    "eceCut_not_reduced_one_smss"
                } else {
                    "eceCut_not_reduced"
                };
                rep.reach(claim);
                if reduced_this_window(m.last_red, p) {
                    let v = Violation {
                        seed,
                        step: stepn,
                        host: i,
                        msg: format!(
                            "{:?} cut at una {} data end {} ru {}: last reduction offset {:?}, acked {}, sentNew {}",
                            p.state,
                            p.send.una,
                            data_end(p),
                            p.ecn.reduced_until,
                            m.last_red,
                            acked(p),
                            sent_new(p)
                        ),
                    };
                    rep.fail(claim, v);
                }
            }
            // The reductions this arrival logs (lastReductionOffset).
            let signal = (ece && ecn_on(p)) || entered;
            let acks_new = q.send.una > p.send.una;
            let in_rec = p.congestion.recovery == Recovery::Fast
                || p.congestion.recovery == Recovery::Timeout;
            let changed = q.congestion.cwnd != p.congestion.cwnd
                || q.congestion.ssthresh != p.congestion.ssthresh;
            let floor = changed
                && q.congestion.cwnd <= q.congestion.mss
                && ece
                && ecn_on(p)
                && !reduced_this_window(m.last_red, p);
            let drop = changed && q.congestion.cwnd < p.congestion.cwnd && signal;
            let defl_scaffold = (acks_new || sack_on(p)) && in_rec;
            let defl_candidate = acks_new && in_rec;
            let off = sent_new(p);
            if cut || entered || (drop && !defl_scaffold) || floor {
                m.last_red = Some(off);
            }
            let floor_c = changed
                && q.congestion.cwnd <= q.congestion.mss
                && ece
                && ecn_on(p)
                && !reduced_this_window(m.last_red_candidate, p);
            if cut || entered || (drop && !defl_candidate) || floor_c {
                m.last_red_candidate = Some(off);
            }
            // snd_sync 7th conjunct: the spec adopts a window on a processed
            // ACK with SND.UNA <= SEG.ACK <= SND.NXT; a native window update
            // without one leaves the spec window none.
            if m.passive && m.wnd_none {
                let in_range = ackf && p.send.una <= ack && ack <= p.send.max;
                if in_range && !rst && !syn {
                    m.wnd_none = false;
                } else if (q.send.wl1, q.send.wl2) != (p.send.wl1, p.send.wl2) {
                    let v = Violation {
                        seed,
                        step: stepn,
                        host: i,
                        msg: format!(
                            "{:?} wl1/wl2 moved to {}/{} on a segment the spec does not adopt (flags {flags:#x} ack {ack}, una {} max {})",
                            p.state, q.send.wl1, q.send.wl2, p.send.una, p.send.max
                        ),
                    };
                    rep.fail("snd_sync_wnd_none_wl", v);
                }
            }
            // Processed (not dropped by the acceptability test or as an ACK
            // of unsent data): the spec's `.process` action, approximately
            // (PAWS drops are not seen here).
            let seg_len = text as u64 + u64::from(fin);
            let rcv_wnd = p.recv.edge.saturating_sub(p.recv.next);
            let at = lift_seq(p.recv.next, seq);
            // RFC 9293 3.10.7.4 zero-window allowance: the ACK of a segment at
            // RCV.NXT is processed at RCV.WND = 0 (outsideWindow verdict).
            let processed = (fictionet_layer_tcp::acceptable(p.recv.next, rcv_wnd, seq, seg_len)
                || (rcv_wnd == 0 && (at == p.recv.next || at == p.recv.next + 1)))
                && ack <= p.send.max
                && (!matches!(p.agreed.stamps, Stamps::On)
                    || tsval.is_some_and(|v| v.wrapping_sub(p.ts_recent) < 1 << 31));
            if ackf && !syn && !rst && processed && m.probe_sent {
                m.probe_acked = true;
            }
            if !ackf || syn || rst {
                return;
            }
            // classB_adv_cut_out (and every state): ECN-Echo in fast recovery
            // is no cut.
            if ece && ecn_on(p) && p.congestion.recovery == Recovery::Fast {
                rep.reach("ece_in_fast_no_cut");
                if !ece_guard(p) {
                    let v = Violation {
                        seed,
                        step: stepn,
                        host: i,
                        msg: format!(
                            "{:?} Fast, ECE outside the reduced window: una {} ru {} data end {} recover {}",
                            p.state,
                            p.send.una,
                            p.ecn.reduced_until,
                            data_end(p),
                            p.congestion.recover
                        ),
                    };
                    rep.fail("ece_in_fast_no_cut", v);
                }
            }
            let close_go = matches!(p.state, State::CloseWait | State::Closing | State::LastAck);
            let mss = p.congestion.mss;
            if close_go {
                let st = match p.state {
                    State::CloseWait => "CW",
                    State::Closing => "CLOSING",
                    _ => "LAST-ACK",
                };
                let check = |rep: &mut Report, class: &'static str, ok: bool, what: String| {
                    rep.reach(class);
                    *rep.reached
                        .entry(match (class, st) {
                            (_, "CW") => "closeGo_state_CW",
                            (_, "CLOSING") => "closeGo_state_CLOSING",
                            _ => "closeGo_state_LAST-ACK",
                        })
                        .or_default() += 1;
                    if !ok {
                        let v = Violation {
                            seed,
                            step: stepn,
                            host: i,
                            msg: format!("{st}: {what}"),
                        };
                        rep.fail(class, v);
                    }
                };
                if p.send.una == p.send.iss {
                    // Class S: the ACK of our SYN. No fast recovery, the
                    // window at least one SMSS, the row CLOSING or TIME-WAIT.
                    let name = if cut {
                        "classS_cut_out"
                    } else {
                        "classS_nocut_out"
                    };
                    let ok = q.congestion.recovery != Recovery::Fast
                        && q.congestion.cwnd >= q.congestion.mss
                        && matches!(q.state, State::Closing | State::TimeWait)
                        && (!cut || q.congestion.ssthresh <= p.congestion.cwnd.max(2 * mss));
                    check(
                        rep,
                        name,
                        ok,
                        format!(
                            "S: recovery {:?} cwnd {} ssthresh {} state {:?}",
                            q.congestion.recovery,
                            q.congestion.cwnd,
                            q.congestion.ssthresh,
                            q.state
                        ),
                    );
                } else if p.congestion.recovery == Recovery::Fast {
                    if ack > p.send.una && ece && ecn_on(p) && !ece_guard(p) {
                        check(rep, "classB_adv_cut_out", false, "ECE cut in Fast".into());
                    } else if ack > p.send.una && ece && ecn_on(p) {
                        check(
                            rep,
                            "classB_adv_cut_out",
                            q.ecn.reduced_until == p.ecn.reduced_until,
                            format!(
                                "ru moved {} -> {}",
                                p.ecn.reduced_until, q.ecn.reduced_until
                            ),
                        );
                    }
                    if ack <= p.send.una {
                        // Class B, an ACK of nothing new in fast recovery:
                        // ssthresh and SND.UNA kept, cwnd grows by at most
                        // one SMSS (inflation), recovery kept.
                        let ok = q.congestion.ssthresh == p.congestion.ssthresh
                            && q.send.una == p.send.una
                            && q.congestion.recovery == Recovery::Fast
                            && q.congestion.cwnd <= p.congestion.cwnd + mss
                            && (q.congestion.cwnd >= p.congestion.cwnd || sack_on(p));
                        check(
                            rep,
                            "classB_nonadv_out",
                            ok,
                            format!(
                                "B same: ssthresh {}->{} cwnd {}->{} recovery {:?}",
                                p.congestion.ssthresh,
                                q.congestion.ssthresh,
                                p.congestion.cwnd,
                                q.congestion.cwnd,
                                q.congestion.recovery
                            ),
                        );
                    }
                    if ack > p.send.una && entered_after_full(p, q, ack) {
                        check(rep, "entry_out", entry_ok(p, q, cubic), entry_msg(p, q));
                    }
                } else if entered {
                    let name = if ack > p.send.una {
                        "entry_out"
                    } else if sack {
                        "classE3_sack_out"
                    } else {
                        "classE3_third"
                    };
                    if name != "classE3_third" {
                        check(rep, name, entry_ok(p, q, cubic), entry_msg(p, q));
                    }
                } else if cut {
                    // Class D: RFC 3168 6.1.2 cut, once, CWR owed, the
                    // reduced window to the data end.
                    // EcnResponseOk's record: ssthresh at most equation (4)
                    // (CUBIC: 0.7 FlightSize), cwnd at most half (CUBIC: 0.7
                    // FlightSize), down to one SMSS; CongestionStepOk: no
                    // growth after the cut in the same arrival.
                    let flight = p.send.max - p.send.una;
                    let cap = if cubic {
                        (7 * flight / 10).max(mss)
                    } else {
                        (p.congestion.cwnd / 2).max(mss)
                    };
                    let ok = q.ecn.cwr_owed
                        && q.ecn.reduced_until == data_end(p)
                        && q.congestion.ssthresh <= loss_threshold_for(cubic, flight, mss)
                        && q.congestion.ssthresh <= p.congestion.ssthresh
                        && (q.congestion.cwnd <= cap || p.congestion.cwnd <= mss)
                        && q.congestion.cwnd <= p.congestion.cwnd;
                    check(
                        rep,
                        "classD_out",
                        ok,
                        format!(
                            "D: cwnd {}->{} ssthresh {}->{} ru {} cwr {}",
                            p.congestion.cwnd,
                            q.congestion.cwnd,
                            p.congestion.ssthresh,
                            q.congestion.ssthresh,
                            q.ecn.reduced_until,
                            q.ecn.cwr_owed
                        ),
                    );
                }
            }
            // CongestionStepOk on the net change of one arrival, every
            // synchronized state (the cong_sync part of ProcRowOk in the open
            // inputs): ssthresh grows only at a fast-recovery entry; an
            // entry's ssthresh at most equation (4) and cwnd at most ssthresh
            // + 3 SMSS; a cut never grows cwnd; an ACK of nothing new grows
            // cwnd only in recovery (inflation, one SMSS); an advancing ACK
            // grows cwnd by at most one SMSS outside CUBIC avoidance.
            // One exception: the ACK of our SYN may put ssthresh back to its
            // initial value, and to no other (RFC 5681 section 3.1; the spec
            // has no congestion record before that ACK). The rest is checked
            // at that ACK too.
            let ssthresh_restored = p.send.una == p.send.iss
                && q.send.una > q.send.iss
                && q.congestion.ssthresh == INITIAL_SSTHRESH;
            if !matches!(p.state, State::SynSent | State::SynReceived)
                && (q.congestion.cwnd != p.congestion.cwnd
                    || q.congestion.ssthresh != p.congestion.ssthresh)
            {
                rep.reach("congestion_step_ok");
                if ssthresh_restored && p.congestion.ssthresh != INITIAL_SSTHRESH {
                    rep.reach("ssthresh_restored");
                }
                let flight = p.send.max - p.send.una;
                let in_rec = matches!(p.congestion.recovery, Recovery::Fast | Recovery::Timeout);
                let (ok, what) = if entered {
                    (
                        q.congestion.ssthresh <= loss_threshold_for(cubic, flight, mss)
                            && q.congestion.cwnd <= q.congestion.ssthresh + 3 * mss,
                        "entry",
                    )
                } else if cut {
                    (
                        q.congestion.cwnd <= p.congestion.cwnd
                            && q.congestion.ssthresh <= p.congestion.ssthresh,
                        "cut",
                    )
                } else if q.congestion.ssthresh > p.congestion.ssthresh && !ssthresh_restored {
                    (false, "ssthresh grew")
                } else if ack > p.send.una {
                    let ca_cubic = cubic && p.congestion.cwnd > p.congestion.ssthresh;
                    (
                        in_rec || ca_cubic || q.congestion.cwnd <= p.congestion.cwnd + mss,
                        "advancing",
                    )
                } else {
                    (
                        q.congestion.cwnd <= p.congestion.cwnd + if in_rec { mss } else { 0 },
                        "same",
                    )
                };
                if !ok {
                    let v = Violation {
                        seed,
                        step: stepn,
                        host: i,
                        msg: format!(
                            "{:?} {what}: cwnd {}->{} ssthresh {}->{} recovery {:?}->{:?} ack-una {} flight {flight} cubic {cubic} timer {} now {now}",
                            p.state,
                            p.congestion.cwnd,
                            q.congestion.cwnd,
                            p.congestion.ssthresh,
                            q.congestion.ssthresh,
                            p.congestion.recovery,
                            q.congestion.recovery,
                            ack as i64 - p.send.una as i64,
                            p.timers.retransmit
                        ),
                    };
                    rep.fail("congestion_step_ok", v);
                }
            }
            // dataQuietLeaf.established_same_quiet: ESTABLISHED, no FIN taken
            // or kept, SEG.ACK = SND.UNA, no FIN, no URG, not the native third
            // duplicate (text 0, data outstanding, DuplicateFirstGuard), with an
            // ECN-Echo cut: the cut is EcnResponseOk's record (conjunct 1);
            // conjunct 2 (a fast-retransmit record per the spec -> fast
            // recovery) can only bite on a duplicate the spec counts as the
            // third while the native guard does not: counted here.
            let kept_fin = p.recv_cold.early_fin != FAR;
            let est_quiet = p.state == State::Established
                && !p.recv.fin
                && !kept_fin
                && !fin
                && flags & F_URG == 0
                && ack == p.send.una;
            let dup_shape = text == 0
                && p.send.una < p.send.max
                && p.has_rx_ack_window
                && p.last_rx_ack_window == window;
            let dup_guard = dup_shape
                && p.congestion.recovery != Recovery::Fast
                && p.congestion.duplicate_acks == 2
                && p.congestion.recover < p.send.una.saturating_sub(1);
            if est_quiet && !dup_guard && cut && q.congestion.recovery == p.congestion.recovery {
                rep.reach("established_same_quiet_cut");
                let flight = p.send.max - p.send.una;
                let cap = if cubic {
                    (7 * flight / 10).max(mss)
                } else {
                    (p.congestion.cwnd / 2).max(mss)
                };
                let ok = q.congestion.ssthresh <= loss_threshold_for(cubic, flight, mss)
                    && q.congestion.ssthresh <= p.congestion.ssthresh
                    && (q.congestion.cwnd <= cap || p.congestion.cwnd <= mss)
                    && q.congestion.cwnd <= p.congestion.cwnd;
                if !ok {
                    let v = Violation {
                        seed,
                        step: stepn,
                        host: i,
                        msg: format!(
                            "EST same-ACK cut: cwnd {}->{} ssthresh {}->{} flight {flight} cubic {cubic}",
                            p.congestion.cwnd,
                            q.congestion.cwnd,
                            p.congestion.ssthresh,
                            q.congestion.ssthresh
                        ),
                    };
                    rep.fail("established_same_quiet_cut", v);
                }
                if dup_shape
                    && p.congestion.recovery != Recovery::Fast
                    && p.congestion.duplicate_acks == 2
                {
                    // The third duplicate the native guard refuses (recover
                    // not covered): the spec's newRenoRecoveryEnd decides.
                    rep.reach("established_same_quiet_third_dup_refused");
                    let v = Violation {
                        seed,
                        step: stepn,
                        host: i,
                        msg: format!(
                            "cut on a third duplicate, no entry: una {} recover {} max {} recovery {:?}",
                            p.send.una, p.congestion.recover, p.send.max, p.congestion.recovery
                        ),
                    };
                    rep.fail("note_third_dup_refused", v);
                }
            }
            // dataQuietLeaf.other_go, ESTABLISHED with a kept FIN, an ACK of
            // nothing new: the row stays ESTABLISHED unless the text reaches the
            // kept FIN; the congestion step is checked above.
            if p.state == State::Established && kept_fin && ack <= p.send.una {
                rep.reach("kept_fin_same_ack");
                let ok = q.state == State::Established || q.recv.fin;
                if !ok {
                    let v = Violation {
                        seed,
                        step: stepn,
                        host: i,
                        msg: format!(
                            "kept FIN, same ACK: state {:?} recv.fin {}",
                            q.state, q.recv.fin
                        ),
                    };
                    rep.fail("kept_fin_same_ack", v);
                }
            }
            // same_ack_quiet_drop_sack: ESTABLISHED, SEG.ACK <= SND.UNA, no
            // FIN, recovery kept, no cut, cwnd dropped -> (fast recovery or a
            // loss episode) and SACK agreed.
            if p.state == State::Established
                && !fin
                && ack <= p.send.una
                && q.congestion.recovery == p.congestion.recovery
                && !cut
            {
                rep.reach("same_ack_quiet_premise");
                if q.congestion.cwnd < p.congestion.cwnd {
                    rep.reach("same_ack_quiet_drop_sack");
                    let ok = matches!(p.congestion.recovery, Recovery::Fast | Recovery::Timeout)
                        && sack_on(p);
                    if !ok {
                        let v = Violation {
                            seed,
                            step: stepn,
                            host: i,
                            msg: format!(
                                "cwnd {} -> {} on a same ACK, recovery {:?}, SACK {:?}, text {text}",
                                p.congestion.cwnd,
                                q.congestion.cwnd,
                                p.congestion.recovery,
                                p.agreed.sack
                            ),
                        };
                        rep.fail("same_ack_quiet_drop_sack", v);
                    }
                }
            }
        }
    }

    /// Pulls every segment host `i` owes, checking the keep-alive planner
    /// clause on each, recording sends, and queueing them.
    fn pull_all(&mut self, i: usize, rep: &mut Report) {
        let mut out = vec![0u8; 70000];
        // Timers due now run first, so each pull plans from the row it sees.
        self.call(i, Call::Tick, rep, |h, now| h.fire_timers(now));
        for _ in 0..200 {
            let pre = self.hosts[i].rows[0].incarnation;
            let now = self.now;
            let mut got = None;
            self.call(i, Call::Pull, rep, |h, now| {
                got = pull(h, &mut out, now).map(|(n, _)| n);
            });
            let Some(n) = got else { break };
            let mut seg = out[..n].to_vec();
            let flags = flags_of(&seg);
            if std::env::var_os("FALSIFY_TRACE").is_some() {
                eprintln!(
                    "    h{i} sent flags {flags:#x} seq {} len {} (una {} window {} answered {:?})",
                    lift_seq(pre.send.una, seq_of(&seg)),
                    text_len(&seg),
                    pre.send.una,
                    pre.send.window,
                    self.hosts[i].rows[0].incarnation.probe_answered
                );
            }
            let post = self.hosts[i].rows[0].incarnation;
            if four_tuple(pre.state) && four_tuple(post.state) && pre.send.iss == post.send.iss {
                self.on_sent(i, &pre, &post, &seg, now, rep);
                self.row_checks(i, rep);
            }
            if !self.sack && flags & F_SYN != 0 {
                seg = strip_sack_permitted(&net_into(1 - i), &seg);
            }
            self.queue(1 - i, seg);
        }
    }

    fn on_sent(
        &mut self,
        i: usize,
        pre: &Incarnation,
        post: &Incarnation,
        seg: &[u8],
        now: u64,
        rep: &mut Report,
    ) {
        let flags = flags_of(seg);
        let text = text_len(seg) as u64;
        let seq = lift_seq(pre.send.una, seq_of(seg));
        let syn = u64::from(flags & F_SYN != 0);
        let fin = u64::from(flags & F_FIN != 0);
        let rst = flags & F_RST != 0;
        // PlanFacts keep-alive clause: SEG.SEQ < SND.UNA, no text, no SYN,
        // no FIN (no RST) -> the keep-alive plan: SEG.SEQ + 1 = SND.NXT,
        // flags ACK, keep-alive owed, no ACK owed, not TIME-WAIT, SND.MAX =
        // SND.UNA. Any other is an owed ACK, at SND.UNA with the window
        // closed and at SND.MAX with it open (`empty_seq`).
        if !rst && text == 0 && syn == 0 && fin == 0 {
            let ok = if seq < pre.send.una {
                rep.reach("planfacts_keepalive");
                seq + 1 == pre.send.next
                    && pre.keep_alive_owed == KeepAlive::Owed
                    && !pre.ack_owed
                    && pre.state != State::TimeWait
                    && pre.send.max == pre.send.una
            } else if pre.send.window == 0 && pre.send.una > pre.send.iss {
                rep.reach("planfacts_closed_ack");
                pre.ack_owed && seq == pre.send.una
            } else {
                rep.reach("planfacts_open_ack");
                pre.ack_owed && seq == pre.send.max
            } && flags & !(F_ACK | F_ECE | F_CWR) == 0;
            if !ok {
                let v = self.violation(
                    i,
                    format!(
                        "{:?} bare segment at seq {seq} < SND.NXT {} (una {} max {}), flags {flags:#x}, keep-alive owed {:?}",
                        pre.state, pre.send.next, pre.send.una, pre.send.max, pre.keep_alive_owed
                    ),
                );
                rep.fail("planfacts_keepalive", v);
            }
        }
        if !rst && text == 1 && seq == pre.send.una && pre.send.window == 0 {
            self.models[i].probe_sent = true;
            self.models[i].probe_acked = false;
        }
        let keep_alive = text == 0 && syn == 0 && fin == 0 && seq < pre.send.next;
        let len = text + syn + fin;
        if !rst && !keep_alive && len > 0 {
            self.models[i].sends.push(SendRec {
                start: seq,
                end: seq + len,
                at: now,
                rto: post.rtt.rto(),
            });
        }
        // A passive row's SYN,ACK starts its spec send state with no window.
        if syn == 1 && flags & F_ACK != 0 && self.models[i].passive && pre.send.max == pre.send.iss
        {
            self.models[i].wnd_none = true;
        }
    }

    fn queue(&mut self, to: usize, seg: Vec<u8>) {
        if self.rng.chance(self.p_drop) {
            return;
        }
        let copies = if self.rng.chance(self.p_dup) { 2 } else { 1 };
        for _ in 0..copies {
            let ce = text_len(&seg) > 0 && self.rng.chance(self.p_ce);
            let mut s = seg.clone();
            let f = flags_of(&s);
            if to == 0 && f & F_ACK != 0 && f & F_SYN == 0 && self.rng.chance(self.p_ece) {
                s = with_flags(&net_into(0), &s, F_ECE, 0);
            }
            if f & F_ACK != 0 && f & F_RST == 0 && self.rng.chance(self.p_rewind) {
                let back = [1, 2, 1 + self.rng.below(3000) as u32][self.rng.below(3) as usize];
                s = with_ack(&net_into(to), &s, ack_of(&s).wrapping_sub(back));
            }
            self.chan.push(Pkt { to, bytes: s, ce });
        }
    }

    fn deliver(&mut self, rep: &mut Report) {
        if self.chan.is_empty() {
            return;
        }
        let k = if self.rng.chance(80) {
            0
        } else {
            self.rng.below(self.chan.len() as u64) as usize
        };
        let p = self.chan.remove(k);
        // Timers due now run first (a take steps the clock and would run
        // them inside the arrival).
        self.call(p.to, Call::Tick, rep, |h, now| h.fire_timers(now));
        let r = self.hosts[p.to].rows[0].incarnation;
        let call = Call::Take {
            flags: flags_of(&p.bytes),
            ack: lift_seq(r.send.una, ack_of(&p.bytes)),
            text: text_len(&p.bytes),
            sack: has_sack(&p.bytes),
            window: u16::from_be_bytes([p.bytes[14], p.bytes[15]]),
            seq: seq_of(&p.bytes),
            tsval: tsval_of(&p.bytes),
        };
        let net = net_into(p.to);
        self.call(p.to, call, rep, |h, now| {
            let _ = h.take_with_ce(&net, &p.bytes, Syns::Taken, p.ce, now);
        });
    }

    fn user(&mut self, rep: &mut Report) {
        let i = self.rng.below(2) as usize;
        let mut what = self.rng.below(100);
        if self.mode == 1 && self.rng.chance(10) {
            what = 86;
        }
        let len = if self.mode == 2 {
            1 + self.rng.below(40_000) as usize
        } else {
            1 + self.rng.below(5000) as usize
        };
        let mode = self.mode;
        let take = self.rng.below(8000) as usize;
        let step = self.step;
        let ends = self.ends;
        self.call(i, Call::Tick, rep, |h, now| h.fire_timers(now));
        self.call(i, Call::User, rep, |h, now| {
            let row = &mut h.rows[0];
            if what < 55 {
                let data = vec![(step & 0xff) as u8; len];
                let _ = row_send(h, 0, &data);
            } else if what < 85 {
                let n = row.recv_buffer.len.min(take);
                row.consume(n);
            } else if what < 89 + (step / 100) as u64 && (step > 40 || mode == 1) {
                let _ = row.close();
            } else if what < 92 {
                let alg = if what.is_multiple_of(2) {
                    Algorithm::Cubic
                } else {
                    Algorithm::Reno
                };
                row.set_congestion_control(alg);
            } else if what < 96 && row.incarnation.state == State::Closed {
                if i == 0 {
                    let _ = h.connect(0, ends, now);
                } else {
                    let _ = h.listen(0, 80, Bound::Any);
                }
            } else if what < 98 && h.prepare(now).is_some() {
                h.deferred(now);
            } else {
                h.unblocked();
            }
        });
        self.sync_models();
    }

    fn run(&mut self, steps: usize, rep: &mut Report) {
        for step in 0..steps {
            self.step = step;
            let r = self.rng.below(100);
            if r < 25 {
                self.user(rep);
            } else if r < 50 {
                let i = self.rng.below(2) as usize;
                self.pull_all(i, rep);
            } else if r < 85 {
                let n = 1 + self.rng.below(4);
                for _ in 0..n {
                    self.deliver(rep);
                }
            } else if r < 95 {
                self.now += 1 + self.rng.below(400);
            } else {
                let next = self.hosts[0].earliest().min(self.hosts[1].earliest());
                if next != FAR && next > self.now && next - self.now < 200_000 {
                    self.now = next;
                } else {
                    self.now += 1000;
                }
                for i in 0..2 {
                    self.call(i, Call::Tick, rep, |h, now| h.fire_timers(now));
                }
            }
            rep.steps += 1;
        }
    }
}

/// The TSval of a segment's Timestamps option (kind 8).
fn tsval_of(seg: &[u8]) -> Option<u32> {
    let end = header_len(seg);
    let mut i = 20;
    while i < end {
        match seg[i] {
            0 => return None,
            1 => i += 1,
            8 => return Some(word(seg, i + 2)),
            _ => i += (seg[i + 1] as usize).max(2),
        }
    }
    None
}

/// Whether a segment carries a SACK option (kind 5).
fn has_sack(seg: &[u8]) -> bool {
    let end = header_len(seg);
    let mut i = 20;
    while i < end {
        match seg[i] {
            0 => return false,
            1 => i += 1,
            5 => return true,
            _ => i += (seg[i + 1] as usize).max(2),
        }
    }
    false
}

/// An advancing ACK in fast recovery that left recovery and entered again
/// (the SACK entry after a full ACK).
fn entered_after_full(p: &Incarnation, q: &Incarnation, ack: u64) -> bool {
    p.congestion.recovery == Recovery::Fast
        && q.congestion.recovery == Recovery::Fast
        && ack > p.congestion.recover
        && q.congestion.recover != p.congestion.recover
}

/// The loss reaction of a fast-recovery entry (RFC 5681 3.2 / RFC 6675 5,
/// RFC 9438 4.6): ssthresh at most max(FlightSize / 2, 2 SMSS) (CUBIC: at
/// most the old cwnd), at least 2 SMSS; recover = SND.MAX - 1; with ECN on
/// the reduced window to SND.MAX.
fn entry_ok(p: &Incarnation, q: &Incarnation, cubic: bool) -> bool {
    let mss = p.congestion.mss;
    let flight = p.send.max - p.send.una;
    q.congestion.ssthresh <= loss_threshold_for(cubic, flight, mss)
        && q.congestion.cwnd <= q.congestion.ssthresh + 3 * mss
        && q.congestion.recover == q.send.max.saturating_sub(1)
        && (!ecn_on(p) || q.ecn.reduced_until == q.send.max)
}

/// `lossThresholdFor`: equation (4), or CUBIC's 0.7 FlightSize, at least
/// 2 SMSS.
fn loss_threshold_for(cubic: bool, flight: u64, mss: u64) -> u64 {
    if cubic {
        (7 * flight / 10).max(2 * mss)
    } else {
        (flight / 2).max(2 * mss)
    }
}

/// ssthresh before any loss (RFC 5681 section 3.1: "arbitrarily high").
const INITIAL_SSTHRESH: u64 = 65535 << 14;

fn entry_msg(p: &Incarnation, q: &Incarnation) -> String {
    format!(
        "entry: cwnd {}->{} ssthresh {}->{} recover {} max {} ru {} flight {}",
        p.congestion.cwnd,
        q.congestion.cwnd,
        p.congestion.ssthresh,
        q.congestion.ssthresh,
        q.congestion.recover,
        q.send.max,
        q.ecn.reduced_until,
        p.send.max - p.send.una
    )
}

fn episodes() -> u64 {
    std::env::var("FALSIFY_EPISODES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(20_000)
}

/// The search. Each test that reads it runs it once and passes the report
/// to its checks; the search is deterministic, so every test sees the same
/// report.
fn search() -> Report {
    let mut rep = Report::default();
    let base: u64 = std::env::var("FALSIFY_SEED")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(1);
    for k in 0..episodes() {
        let mut e = Episode::new(base + k);
        e.run(700, &mut rep);
        rep.episodes += 1;
    }
    rep
}

/// Asserts no violation of `claim` and that the search reached it.
fn holds(rep: &Report, claim: &str) {
    let reached = rep.reached.get(claim).copied().unwrap_or(0);
    eprintln!(
        "{claim}: reached {reached} times in {} episodes / {} steps",
        rep.episodes, rep.steps
    );
    if let Some(vs) = rep.violations.get(claim) {
        let n = rep.violation_counts[claim];
        panic!("{claim}: {n} violations, first: {vs:#?}");
    }
    assert!(reached > 0, "{claim}: premise never reached");
}

/// Prints the coverage of every claim and state.
#[test]
fn search_coverage() {
    let rep = search();
    for (k, v) in &rep.reached {
        eprintln!("reached {k}: {v}");
    }
    for (k, v) in &rep.violation_counts {
        eprintln!("VIOLATED {k}: {v}: {:#?}", rep.violations[k]);
    }
}

// ---------------------------------------------------------------------------
// Claims checked by the search.
// ---------------------------------------------------------------------------

/// reduced_window_guard (reduction-marker Round 12): ECN on and fast
/// recovery -> recover < reduced_until (every state with a four-tuple).
#[test]
fn rwg_fast_recover_lt_reduced_until() {
    let rep = search();
    holds(&rep, "rwg_fast_recover_lt_reduced_until");
}

/// FastUnaLe (the clause rwg uses with it): fast recovery -> SND.UNA <=
/// recover.
#[test]
fn fast_una_le() {
    let rep = search();
    holds(&rep, "fast_una_le");
}

/// classB_adv_cut_out and every state: an ECN-Echo in fast recovery is no
/// cut (handle_ece's guard holds).
#[test]
fn ece_in_fast_recovery_is_no_cut() {
    let rep = search();
    holds(&rep, "ece_in_fast_no_cut");
    holds(&rep, "classB_adv_cut_out");
}

/// eceCut -> reducedThisWindow = false (classD_out / classS_cut_out / the
/// data-quiet URG+cut): the cut with cwnd above one SMSS.
#[test]
fn ece_cut_finds_no_reduction_this_window() {
    let rep = search();
    holds(&rep, "eceCut_not_reduced");
}

/// The same at cwnd <= one SMSS (the timer-hold arm of handle_ece).
#[test]
fn ece_cut_at_one_smss_finds_no_reduction_this_window() {
    let rep = search();
    holds(&rep, "eceCut_not_reduced_one_smss");
}

/// synRecvGoInputs, last conjunct: eceCut -> reducedThisWindow = false in
/// SYN-RECEIVED. SND.UNA = ISS there, so `handle_ece` never cuts (RFC 3168
/// section 6.1.1): the search finds no cut in SYN-RECEIVED.
#[test]
fn syn_received_ece_cut_search() {
    let rep = search();
    let claim = "synRecv_eceCut_not_reduced";
    assert!(!rep.violations.contains_key(claim), "{claim}: violated");
    assert_eq!(
        rep.reached.get(claim).copied().unwrap_or(0),
        0,
        "{claim}: a cut"
    );
}

/// rmi_ecn_hold_clear_expired_markerCovers: four-tuple, SND.UNA = SND.MAX,
/// timer_hold -> ISS + 1 <= data end.
#[test]
fn ecn_hold_with_nothing_outstanding_covers_iss() {
    let rep = search();
    holds(&rep, "rmi_ecn_hold_clear_expired_markerCovers");
}

/// Reduction marker Round 15 (A): timer_hold -> ISS < SND.UNA in every
/// state with a four-tuple.
#[test]
fn ecn_hold_only_past_iss() {
    let rep = search();
    holds(&rep, "hold_iss_lt_una");
    for st in [
        "hold_iss_lt_una/SynSent",
        "hold_iss_lt_una/SynReceived",
        "hold_iss_lt_una/FinWait1",
        "hold_iss_lt_una/Closing",
        "hold_iss_lt_una/other",
    ] {
        eprintln!("{st}: {}", rep.reached.get(st).copied().unwrap_or(0));
    }
}

/// Round 15 (A) made inductive: SND.UNA = ISS -> no hold, and cwnd <= SMSS
/// -> data end <= reduced_until.
#[test]
fn iss_rows_hold_free_and_guarded() {
    let rep = search();
    holds(&rep, "iss_guard");
    holds(&rep, "iss_guard_small");
    for st in [
        "iss_guard/SynSent",
        "iss_guard/SynReceived",
        "iss_guard/FinWait1",
        "iss_guard/Closing",
        "iss_guard/other",
    ] {
        eprintln!("{st}: {}", rep.reached.get(st).copied().unwrap_or(0));
    }
}

/// Round 21 (SeatReads): SMSS < cwnd on every row whose ISS is still to
/// be chosen, SYN-SENT and SYN-RECEIVED.
#[test]
fn unseated_rows_cwnd_above_smss() {
    let rep = search();
    holds(&rep, "seat_cwnd");
    for st in ["seat_cwnd/SynSent", "seat_cwnd/SynReceived"] {
        let n = rep.reached.get(st).copied().unwrap_or(0);
        eprintln!("{st}: {n}");
        assert!(n > 0, "{st} not reached");
    }
}

/// Round 15 (B): our FIN sent at at' -> at' < SND.MAX.
#[test]
fn fin_sent_below_snd_max() {
    let rep = search();
    holds(&rep, "fin_sent_lt_max");
}

/// The close-go classes on CLOSE-WAIT, CLOSING and
/// LAST-ACK rows the search reached.
#[test]
fn close_go_open_classes_search() {
    let rep = search();
    for c in [
        "classB_nonadv_out",
        "classD_out",
        "classE3_sack_out",
        "entry_out",
        "classS_nocut_out",
    ] {
        holds(&rep, c);
    }
    for st in [
        "closeGo_state_CW",
        "closeGo_state_CLOSING",
        "closeGo_state_LAST-ACK",
    ] {
        assert!(rep.reached.get(st).copied().unwrap_or(0) > 0, "{st}");
    }
}

/// CongestionStepOk on every arrival of a synchronized row (the cong_sync
/// part of the open inputs' ProcRowOk).
#[test]
fn congestion_step_ok_search() {
    let rep = search();
    holds(&rep, "congestion_step_ok");
    assert!(
        rep.reached.contains_key("ssthresh_restored"),
        "no ACK of our SYN after a timeout"
    );
}

/// The PlanFacts keep-alive clause: a bare segment is the keep-alive plan
/// below SND.UNA, or an owed ACK at SND.UNA into a closed window and at
/// SND.MAX into an open one.
#[test]
fn bare_segment_is_the_keep_alive_or_an_owed_ack_at_its_place() {
    let rep = search();
    holds(&rep, "planfacts_keepalive");
    holds(&rep, "planfacts_closed_ack");
    holds(&rep, "planfacts_open_ack");
}

/// retrans_timer_ge_lastSend: timer armed and data outstanding -> last send
/// of SND.UNA plus its RTO <= the timer.
#[test]
fn retransmit_deadline_covers_the_last_send_of_snd_una() {
    let rep = search();
    holds(&rep, "retrans_timer_ge_lastSend");
}

/// snd_sync's 7th conjunct: not TIME-WAIT, peer
/// SYN processed, spec window none -> wl1 = IRS and wl2 = ISS.
#[test]
fn spec_window_none_keeps_wl1_irs_wl2_iss_search() {
    let rep = search();
    holds(&rep, "snd_sync_wnd_none_wl");
}

/// dataQuietLeaf.established_same_quiet: the ECN-Echo cut on an ESTABLISHED
/// quiet same ACK is EcnResponseOk's record.
#[test]
fn established_same_quiet_cut_search() {
    let rep = search();
    holds(&rep, "established_same_quiet_cut");
    // Conjunct 2's only native candidates: a cut on a duplicate that is the
    // third while the RFC 6582 guard (SND.UNA - 1 > recover) refuses fast
    // retransmit. Whether the spec counts it as entering fast recovery is
    // its `newRenoRecoveryEnd`; printed, not asserted.
    if let Some(vs) = rep.violations.get("note_third_dup_refused") {
        eprintln!("conjunct 2 candidates: {vs:#?}");
    }
}

/// dataQuietLeaf.other_go, ESTABLISHED with a kept FIN and an ACK of nothing
/// new (search part; kept_fin_joined_by_text.rs has the hand-made runs).
#[test]
fn kept_fin_same_ack_search() {
    let rep = search();
    holds(&rep, "kept_fin_same_ack");
}

/// alive_sync's probe clause after every call.
#[test]
fn alive_sync_probes_answered_search() {
    let rep = search();
    holds(&rep, "alive_sync_probes_answered");
}

/// same_ack_quiet_drop_sack (search part; the LARGEST_WINDOW run is
/// `reno_inflation_past_largest_then_cubic_drop`).
#[test]
fn same_ack_drop_in_sack_recovery_search() {
    let rep = search();
    holds(&rep, "same_ack_quiet_drop_sack");
}

/// cwnd_le_largest (search part).
#[test]
fn cwnd_le_largest_search() {
    let rep = search();
    holds(&rep, "cwnd_le_largest");
}

// ---------------------------------------------------------------------------
// Targeted runs.
// ---------------------------------------------------------------------------

/// A segment from B to A at A's RCV.NXT: ACK `ack`, `flags`, window
/// `window` (raw), no options but a timestamp echo when agreed.
fn to_a(a: &Host, seq: u64, ack: u64, flags: u8, window: u16, sack: &[(u64, u64)]) -> Vec<u8> {
    let r = &a.rows[0].incarnation;
    let mut options = Summary::absent();
    if matches!(r.agreed.stamps, Stamps::On) {
        options.timestamps = Some(Timestamps {
            value: r.ts_recent.wrapping_add(1),
            echo: a.rows[0].tx_tsval(),
        });
    }
    options.sack_permitted = Permitted::No;
    for (k, &(l, rr)) in sack.iter().enumerate() {
        options.sack[k] = SackBlock {
            left: wire(l),
            right: wire(rr),
        };
    }
    options.sack_len = sack.len() as u8;
    let out = Outgoing {
        source_port: r.ends.remote_port,
        destination_port: r.ends.local_port,
        sequence: wire(seq),
        acknowledgment: wire(ack),
        flags,
        window,
        urgent: 0,
        options,
    };
    let header = segment::encode(&B_TO_A, &out, &[]).expect("fits");
    header.bytes[..header.len as usize].to_vec()
}

/// B (passive, ECN on) in SYN-RECEIVED after A's SYN; returns B, A and the
/// time. `rtos`: SYN,ACK timeouts before the SYN,ACK reaches A; `waiting`:
/// the first SYN,ACK is deferred by the link and times out while waiting.
fn syn_received(rtos: usize, waiting: bool, seed: u32) -> (Host, Host, u64) {
    let mut a = made(65536, seed);
    let mut b = made(65536, seed + 77);
    b.listen(0, 80, Bound::Any).unwrap();
    b.rows[0].set_ecn(true);
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    let mut now = 10;
    a.connect(0, ends, now).unwrap();
    a.rows[0].set_ecn(true);
    for s in drain(&mut a, now) {
        let _ = b.take(&A_TO_B, &s, Syns::Taken, now);
    }
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    if waiting {
        now += 1;
        b.prepare(now).expect("SYN,ACK offered");
        b.deferred(now);
        let at = b.rows[0].incarnation.timers.retransmit;
        assert_ne!(at, FAR);
        now = at;
        b.fire_timers(now);
        b.unblocked();
    }
    for _ in 0..rtos {
        let _ = drain(&mut b, now);
        let at = b.rows[0].incarnation.timers.retransmit;
        assert_ne!(at, FAR);
        now = at;
        b.fire_timers(now);
    }
    for s in drain(&mut b, now) {
        let _ = a.take(&B_TO_A, &s, Syns::Taken, now);
    }
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    (b, a, now)
}

/// synRecvGoInputs' last conjunct: in SYN-RECEIVED an ECN-Echo on the ACK
/// of our SYN,ACK never cuts (SND.UNA = ISS when `handle_ece` runs; RFC 3168
/// section 6.1.1): with no timeout, after a SYN,ACK timeout, after a timeout
/// while the SYN,ACK waited for the link, or after two timeouts. Each with
/// and without text on the ACK.
#[test]
fn syn_received_ece_cut_only_without_a_reduction() {
    let mut runs = 0;
    for (rtos, waiting) in [(0, false), (1, false), (2, false), (0, true), (1, true)] {
        for text in [0usize, 100] {
            let (mut b, a, now) = syn_received(rtos, waiting, 40 + rtos as u32);
            let reduced = rtos > 0 || waiting;
            // A's ACK of the SYN,ACK with ECN-Echo set (and text), by hand.
            let r = &a.rows[0].incarnation;
            let mut seg = pure_ack(&A_TO_B, &a, r.recv.next, 65535, F_ACK | F_ECE);
            if text > 0 {
                seg = text_at(&A_TO_B, &seg, wire(r.send.next), &vec![7u8; text]);
            }
            let p = b.rows[0].incarnation;
            assert_eq!(p.state, State::SynReceived);
            let _ = b.take(&A_TO_B, &seg, Syns::Taken, now + 1);
            let q = b.rows[0].incarnation;
            let cut = q.ecn.cwr_owed && !p.ecn.cwr_owed;
            eprintln!(
                "rtos {rtos} waiting {waiting} text {text}: {:?} cut {cut} ru {} -> {} (ISS {})",
                q.state, p.ecn.reduced_until, q.ecn.reduced_until, p.send.iss
            );
            assert_eq!(q.state, State::Established);
            assert!(
                !cut,
                "rtos {rtos} waiting {waiting} text {text} reduced {reduced}: cut at SND.UNA = ISS"
            );
            runs += 1;
        }
    }
    assert_eq!(runs, 10);
}

/// snd_sync 7th conjunct, the run the search found: a SYN-SENT row whose
/// SYN has not left yet takes the peer's SYN (SYN-RECEIVED; the spec log has
/// the peer SYN at ISS = none, so only maxWnd moves and the window stays
/// none), then sends its SYN,ACK. The conjunct asks
/// wl1 = IRS and wl2 = ISS while the spec window is none.
#[test]
fn syn_sent_before_its_syn_left_takes_the_peer_syn() {
    for ecn in [false, true] {
        let mut a = made(65536, 3);
        let mut b = made(65536, 4);
        let ends = Ends {
            network: A_TO_B,
            local_port: 10000,
            remote_port: 80,
        };
        let back = Ends {
            network: B_TO_A,
            local_port: 80,
            remote_port: 10000,
        };
        a.connect(0, ends, 1).unwrap();
        b.connect(0, back, 1).unwrap();
        a.rows[0].set_ecn(ecn);
        b.rows[0].set_ecn(ecn);
        // B's SYN reaches A before A sends anything.
        let from_b = drain(&mut b, 2);
        assert_eq!(from_b.len(), 1);
        let _ = a.take(&B_TO_A, &from_b[0], Syns::Taken, 3);
        assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
        // A's SYN,ACK goes; B's answer is lost.
        let from_a = drain(&mut a, 4);
        assert!(!from_a.is_empty());
        let r = a.rows[0].incarnation;
        assert!(r.send.iss < r.send.max, "the SYN,ACK is sent");
        assert_eq!(r.send.una, r.send.iss);
        assert_eq!(r.send.wl1, r.recv.irs, "ecn {ecn}: wl1 = IRS");
        // The peer SYN arrived in SYN-SENT (active open): the initial WL2 is
        // that SYN's SEG.ACK field, lifted (TcpProtoSpec.initialWl2).
        let syn_ack_field = CYCLE + u64::from(ack_of(&from_b[0]));
        assert_eq!(
            r.send.wl2, syn_ack_field,
            "ecn {ecn}: wl2 = CYCLE + the SYN's ACK field while the spec window is none (wl2 {} want {})",
            r.send.wl2, syn_ack_field
        );
    }
}

/// same_ack_quiet_drop_sack and cwnd_le_largest, the run the search found:
/// Reno, SACK off, fast recovery entered by three duplicates; duplicate
/// ACKs inflate cwnd by one SMSS each past LARGEST_WINDOW; the row switches
/// to CUBIC, and the next duplicate ACK caps cwnd: a cwnd drop on an
/// ESTABLISHED same ACK, recovery kept, no ECN-Echo, outside SACK recovery.
fn reno_inflation_past_largest_then_cubic_drop() -> (Option<String>, Option<String>) {
    let o = Opts {
        sack: false,
        ..Opts::PLAIN
    };
    let (mut a, mut b) = pair(o, 77);
    let mss = a.rows[0].incarnation.congestion.mss;
    // Some data acknowledged first (RFC 6582: SND.UNA past recover = ISS).
    row_send(&mut a, 0, &vec![1u8; mss as usize]).unwrap();
    settle(&mut a, &mut b, 2);
    let data = vec![3u8; 8 * mss as usize];
    assert_eq!(row_send(&mut a, 0, &data).unwrap(), data.len());
    let lost = drain(&mut a, 2);
    assert!(lost.len() >= 2);
    let una = a.rows[0].incarnation.send.una;
    let window = a.rows[0].incarnation.last_rx_ack_window;
    let dup = to_a(&a, b.rows[0].incarnation.send.next, una, F_ACK, window, &[]);
    for _ in 0..3 {
        let _ = a.take(&B_TO_A, &dup, Syns::Taken, 3);
    }
    let _ = drain(&mut a, 3);
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    let mut n = 0u64;
    while a.rows[0].incarnation.congestion.cwnd <= LARGEST && n < 3_000_000 {
        let _ = a.take(&B_TO_A, &dup, Syns::Taken, 3);
        n += 1;
    }
    let _ = &mut b;
    let r = a.rows[0].incarnation;
    eprintln!(
        "after {n} duplicates: cwnd {} (LARGEST {LARGEST})",
        r.congestion.cwnd
    );
    let past = r.congestion.cwnd > LARGEST;
    a.rows[0].set_congestion_control(Algorithm::Cubic);
    let p = a.rows[0].incarnation;
    let _ = a.take(&B_TO_A, &dup, Syns::Taken, 3);
    let q = a.rows[0].incarnation;
    eprintln!(
        "CUBIC duplicate: cwnd {} -> {}, recovery {:?} -> {:?}, state {:?}",
        p.congestion.cwnd, q.congestion.cwnd, p.congestion.recovery, q.congestion.recovery, q.state
    );
    let drop = q.congestion.cwnd < p.congestion.cwnd
        && q.congestion.recovery == p.congestion.recovery
        && q.state == State::Established;
    let largest = past.then(|| {
        format!(
            "cwnd {} > {LARGEST} after {n} duplicate ACKs (Reno, fast recovery, SACK off)",
            r.congestion.cwnd
        )
    });
    let sack = drop.then(|| {
        format!(
            "cwnd {} -> {} on an ESTABLISHED duplicate ACK after the switch to CUBIC, recovery kept, no ECN-Echo, SACK off",
            p.congestion.cwnd, q.congestion.cwnd
        )
    });
    (largest, sack)
}

/// cwnd_le_largest on the run above.
#[test]
fn reno_inflation_stays_at_or_below_largest_window() {
    if let (Some(m), _) = reno_inflation_past_largest_then_cubic_drop() {
        panic!("cwnd_le_largest: {m}");
    }
}

/// same_ack_quiet_drop_sack on the run above.
#[test]
fn same_ack_drop_outside_sack_recovery_after_the_switch() {
    if let (_, Some(m)) = reno_inflation_past_largest_then_cubic_drop() {
        panic!("same_ack_quiet_drop_sack: {m}");
    }
}

/// alive_sync, third conjunct (with hzwp_step: probe_answered :=
/// No on any text send at SND.WND = 0): (SND.WND = 0 and probe_answered =
/// Yes) <-> probesAnswered, where probesAnswered = adoptedZero and an ACK
/// was processed after the last effective probe (one octet at SND.UNA while
/// the effective window is 0). Run: a zero window, a probe, its ACK
/// (answered); the window opens, A sends three segments; the peer
/// acknowledges the first with window 0 (data still outstanding); the
/// retransmission timer then resends at SND.UNA. If that resend is more
/// than one octet it is no effective probe (spec stays answered) while the
/// native text send at SND.WND = 0 clears probe_answered.
#[test]
fn zero_window_resend_keeps_probes_answered() {
    let (mut a, mut b) = pair(Opts::PLAIN, 91);
    let mss = a.rows[0].incarnation.congestion.mss as usize;
    let seq_b = b.rows[0].incarnation.send.next;
    let _ = &mut b;
    let mut now = 10;
    // One segment out, acknowledged with window 0.
    row_send(&mut a, 0, &vec![1u8; mss]).unwrap();
    let _ = drain(&mut a, now);
    let max = a.rows[0].incarnation.send.max;
    let zero = to_a(&a, seq_b, max, F_ACK, 0, &[]);
    let _ = a.take(&B_TO_A, &zero, Syns::Taken, now);
    // Data waits; the persist timer sends the probe.
    row_send(&mut a, 0, &vec![2u8; 4 * mss]).unwrap();
    let _ = drain(&mut a, now);
    let mut probe = None;
    for _ in 0..20 {
        now = a.earliest().max(now + 1);
        a.fire_timers(now);
        let got = drain(&mut a, now);
        if let Some(s) = got.iter().find(|s| text_len(s) == 1) {
            probe = Some(s.clone());
            break;
        }
    }
    let probe = probe.expect("a zero-window probe");
    let una = a.rows[0].incarnation.send.una;
    assert_eq!(seq_of(&probe) as u64, una & 0xffff_ffff);
    // Its ACK: nothing new, window still 0: the probe is answered.
    let ans = to_a(&a, seq_b, una, F_ACK, 0, &[]);
    let _ = a.take(&B_TO_A, &ans, Syns::Taken, now);
    let r = a.rows[0].incarnation;
    eprintln!(
        "answered: window {} probe_answered {:?}",
        r.send.window, r.probe_answered
    );
    assert_eq!(r.send.window, 0);
    assert_eq!(r.probe_answered, fictionet_layer_tcp::Answered::Yes);
    // The window opens; A sends.
    let open = to_a(&a, seq_b, una, F_ACK, 65535, &[]);
    let _ = a.take(&B_TO_A, &open, Syns::Taken, now);
    let sent = drain(&mut a, now);
    assert!(sent.len() >= 2, "segments after the window opened");
    let first_end = lift_seq(una, seq_of(&sent[0])) + text_len(&sent[0]) as u64;
    // The peer acknowledges the first segment and shrinks the window to 0.
    let shrink = to_a(&a, seq_b, first_end, F_ACK, 0, &[]);
    let _ = a.take(&B_TO_A, &shrink, Syns::Taken, now);
    let r = a.rows[0].incarnation;
    eprintln!(
        "shrunk: window {} una {} max {} probe_answered {:?}",
        r.send.window, r.send.una, r.send.max, r.probe_answered
    );
    assert!(r.send.una < r.send.max, "data outstanding at window 0");
    // Spec: the last effective probe was answered and the window is 0 again.
    assert_eq!(
        r.probe_answered,
        fictionet_layer_tcp::Answered::Yes,
        "alive_sync: spec probesAnswered = true (window 0, last effective probe answered), native No"
    );
    // The retransmission timer resends at SND.UNA.
    let mut resend = None;
    for _ in 0..20 {
        now = a.earliest().max(now + 1);
        a.fire_timers(now);
        let got = drain(&mut a, now);
        if let Some(s) = got.iter().find(|s| text_len(s) > 0) {
            resend = Some(s.clone());
            break;
        }
    }
    let resend = resend.expect("a resend at window 0");
    let r = a.rows[0].incarnation;
    let len = text_len(&resend);
    let at_una = lift_seq(r.send.una, seq_of(&resend)) == r.send.una;
    eprintln!(
        "resend: {len} octets at SND.UNA {at_una}, window {} probe_answered {:?}",
        r.send.window, r.probe_answered
    );
    let effective_probe = len == 1 && at_una;
    let native = r.send.window == 0 && r.probe_answered == fictionet_layer_tcp::Answered::Yes;
    let spec = !effective_probe;
    assert_eq!(
        native, spec,
        "alive_sync after a {len}-octet resend at window 0: native (wnd 0 and answered) {native}, spec probesAnswered {spec}"
    );
}

/// snd_sync's new unsent_syn_no_syns fact: at ISS
/// = SND.MAX (our SYN not sent) the native max_window is the peer SYN's
/// window (peerWindow at shift 0), for a passive row (accept_syn) and for a
/// SYN-SENT row whose SYN had not left when the peer's SYN came.
#[test]
fn unsent_syn_max_window_is_the_peer_syn_window() {
    // Passive.
    let mut a = made(65536, 5);
    let mut b = made(65536, 6);
    b.listen(0, 80, Bound::Any).unwrap();
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
    let syn = drain(&mut a, 1).remove(0);
    let w = u64::from(u16::from_be_bytes([syn[14], syn[15]]));
    let _ = b.take(&A_TO_B, &syn, Syns::Taken, 2);
    let r = b.rows[0].incarnation;
    assert_eq!(r.state, State::SynReceived);
    assert_eq!(r.send.max, r.send.iss, "SYN,ACK not sent yet");
    assert_eq!(r.send.max_window, w, "passive: max_window = SYN window");
    // SYN-SENT before its SYN left.
    let mut a = made(65536, 7);
    let mut b = made(65536, 8);
    let back = Ends {
        network: B_TO_A,
        local_port: 80,
        remote_port: 10000,
    };
    a.connect(0, ends, 1).unwrap();
    b.connect(0, back, 1).unwrap();
    let syn = drain(&mut b, 2).remove(0);
    let w = u64::from(u16::from_be_bytes([syn[14], syn[15]]));
    let _ = a.take(&B_TO_A, &syn, Syns::Taken, 3);
    let r = a.rows[0].incarnation;
    assert_eq!(r.state, State::SynReceived);
    assert_eq!(r.send.max, r.send.iss, "SYN,ACK not sent yet");
    assert_eq!(r.send.max_window, w, "SYN-SENT: max_window = SYN window");
}

/// Round 15 (A), targeted: a passive row in SYN-RECEIVED (ECN agreed) whose
/// SYN,ACK timed out `rtos` times, closed or not (FIN-WAIT-1 at SND.UNA =
/// ISS), then given ACKs of ISS with ECN-Echo (bare or with FIN) and then
/// an acceptable one. The hold is never set at SND.UNA = ISS.
#[test]
fn ecn_hold_never_at_iss_after_syn_ack_timeouts() {
    fn setup(rtos: u64, close: bool) -> (Host, Host, u64) {
        let mut out = vec![0u8; 70000];
        let mut a = made(65536, 41 + rtos as u32);
        let mut b = made(65536, 77);
        b.listen(0, 80, Bound::Any).unwrap();
        b.rows[0].set_ecn(true);
        let ends = Ends {
            network: A_TO_B,
            local_port: 10000,
            remote_port: 80,
        };
        a.connect(0, ends, 1).unwrap();
        a.rows[0].set_ecn(true);
        let (n, _) = pull(&mut a, &mut out, 1).expect("SYN");
        let syn = out[..n].to_vec();
        b.take(&A_TO_B, &syn, Syns::Taken, 1);
        let mut now = 1;
        drain(&mut b, now);
        assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
        assert!(ecn_on(&b.rows[0].incarnation));
        for _ in 0..rtos {
            now = b.rows[0].incarnation.timers.retransmit;
            b.fire_timers(now);
            drain(&mut b, now);
        }
        if close {
            let _ = b.rows[0].close();
            drain(&mut b, now);
        }
        (a, b, now)
    }
    let mut reached_fw1 = 0;
    let mut checked = 0;
    for rtos in 0..4u64 {
        for close in [false, true] {
            for script in 0..4u8 {
                let (a, mut b, now) = setup(rtos, close);
                let r = b.rows[0].incarnation;
                if r.state == State::FinWait1 && r.send.una == r.send.iss {
                    reached_fw1 += 1;
                }
                if script == 0 {
                    eprintln!(
                        "rtos {rtos} close {close}: {:?} una {} iss {} max {} cwnd {} mss {} ru {} fin {:?}",
                        r.state,
                        r.send.una,
                        r.send.iss,
                        r.send.max,
                        r.congestion.cwnd,
                        r.congestion.mss,
                        r.ecn.reduced_until,
                        r.send.fin
                    );
                }
                let iss = r.send.iss;
                let steps: Vec<(u64, u8)> = match script {
                    0 => vec![(iss + 1, F_ACK | F_ECE)],
                    1 => vec![
                        (iss, F_ACK | F_ECE),
                        (iss, F_ACK | F_ECE),
                        (iss + 1, F_ACK | F_ECE),
                    ],
                    2 => vec![(iss, F_ACK | F_ECE | F_FIN), (iss + 1, F_ACK | F_ECE)],
                    _ => vec![(iss, F_ACK | F_ECE), (r.send.max, F_ACK | F_ECE)],
                };
                for (ack, flags) in steps {
                    let seg = pure_ack(&A_TO_B, &a, ack, 60000, flags);
                    b.take(&A_TO_B, &seg, Syns::Taken, now);
                    let q = b.rows[0].incarnation;
                    checked += 1;
                    if four_tuple(q.state) && q.ecn.timer_hold {
                        assert!(
                            q.send.iss < q.send.una,
                            "rtos {rtos} close {close} script {script} ack {ack} flags {flags:#x}: hold at una {} = iss {} in {:?}",
                            q.send.una,
                            q.send.iss,
                            q.state
                        );
                    }
                }
            }
        }
    }
    eprintln!("FIN-WAIT-1 at ISS reached {reached_fw1} times, {checked} steps checked");
    assert!(reached_fw1 > 0);
}

/// syn_sent_timeout_cwnd (Round 19) in the search.
#[test]
fn syn_sent_timeout_cwnd_search() {
    let rep = search();
    holds(&rep, "syn_sent_timeout_cwnd");
}

/// syn_sent_timeout_cwnd, targeted: a SYN-SENT row (Reno or CUBIC, ECN and
/// Timestamps on or off, data queued or not) whose SYN times out
/// `rtos` times, with an ICMP Packet Too Big quoting ISS (MTU 1280, 576,
/// 296, 68) before or between the timeouts. After every step: SYN-SENT and
/// recovery Timeout -> cwnd <= SMSS.
#[test]
fn syn_sent_timeout_keeps_cwnd_at_most_smss() {
    use fictionet_interface_datagrams::IcmpMessage;
    let too_big = |mtu: u16| {
        let m = mtu.to_be_bytes();
        IcmpMessage {
            kind: 3,
            code: 4,
            rest: [0, 0, m[0], m[1]],
        }
    };
    let mut checked = 0u64;
    let mut timeout_seen = 0u64;
    for opts in 0..16u8 {
        for mtu in [0u16, 1280, 576, 296, 68] {
            for icmp_at in 0..4u64 {
                let mut a = made(65536, 9 + u32::from(opts));
                if opts & 1 != 0 {
                    a.rows[0].set_congestion_control(Algorithm::Cubic);
                }
                a.rows[0].set_ecn(opts & 2 != 0);
                a.rows[0].set_timestamps(opts & 4 != 0);
                let ends = Ends {
                    network: A_TO_B,
                    local_port: 10000,
                    remote_port: 80,
                };
                a.connect(0, ends, 1).unwrap();
                if opts & 8 != 0 {
                    let _ = row_send(&mut a, 0, &[7; 3000]);
                }
                let _ = drain(&mut a, 1);
                let mut check = |a: &Host, what: &str| {
                    let r = a.rows[0].incarnation;
                    checked += 1;
                    if r.state == State::SynSent && r.congestion.recovery == Recovery::Timeout {
                        timeout_seen += 1;
                        assert!(
                            r.congestion.cwnd <= r.congestion.mss,
                            "opts {opts:#x} mtu {mtu} icmp_at {icmp_at} {what}: cwnd {} > SMSS {}",
                            r.congestion.cwnd,
                            r.congestion.mss
                        );
                    }
                };
                check(&a, "connect");
                for k in 0..4u64 {
                    if mtu != 0 && k == icmp_at {
                        let iss = a.rows[0].incarnation.send.iss;
                        let _ = icmp_error(&mut a, 0, too_big(mtu), wire(iss));
                        check(&a, "icmp");
                    }
                    let now = a.rows[0].incarnation.timers.retransmit;
                    if now == FAR {
                        break;
                    }
                    a.fire_timers(now);
                    check(&a, "tick");
                    let _ = drain(&mut a, now);
                    check(&a, "drain");
                }
            }
        }
    }
    eprintln!("{checked} steps checked, {timeout_seen} in SYN-SENT with recovery Timeout");
    assert!(timeout_seen > 0);
}

/// seat_cwnd, targeted: a row whose ISS is still to be chosen, opened by
/// connect (SYN-SENT) or by accept_syn (SYN-RECEIVED, peer MSS 1, 12, 536,
/// 1460, none), Reno or CUBIC, ECN and Timestamps on or off, takes an ICMP
/// Packet Too Big quoting ISS (MTU 1280, 576, 296, 68) before its SYN
/// leaves: SMSS < cwnd before and after.
#[test]
fn unseated_rows_cwnd_above_smss_targeted() {
    use fictionet_interface_datagrams::IcmpMessage;
    let too_big = |mtu: u16| {
        let m = mtu.to_be_bytes();
        IcmpMessage {
            kind: 3,
            code: 4,
            rest: [0, 0, m[0], m[1]],
        }
    };
    let check = |r: &Incarnation, what: &str| {
        assert!(
            matches!(r.state, State::SynSent | State::SynReceived)
                && r.send.max == r.send.iss
                && matches!(r.isn, Isn::Due),
            "{what}: row not unseated ({:?})",
            r.state
        );
        assert!(
            r.congestion.mss < r.congestion.cwnd,
            "{what}: {:?} cwnd {} <= SMSS {}",
            r.state,
            r.congestion.cwnd,
            r.congestion.mss
        );
    };
    let mut checked = 0u64;
    for opts in 0..8u8 {
        for mtu in [0u16, 1280, 576, 296, 68] {
            // Active open.
            let mut a = made(65536, 21 + u32::from(opts));
            if opts & 1 != 0 {
                a.rows[0].set_congestion_control(Algorithm::Cubic);
            }
            a.rows[0].set_ecn(opts & 2 != 0);
            a.rows[0].set_timestamps(opts & 4 != 0);
            let ends = Ends {
                network: A_TO_B,
                local_port: 10000,
                remote_port: 80,
            };
            a.connect(0, ends, 1).unwrap();
            let what = format!("connect opts {opts:#x} mtu {mtu}");
            check(&a.rows[0].incarnation, &what);
            checked += 1;
            if mtu != 0 {
                let iss = a.rows[0].incarnation.send.iss;
                let _ = icmp_error(&mut a, 0, too_big(mtu), wire(iss));
                check(&a.rows[0].incarnation, &format!("{what} icmp"));
                checked += 1;
            }
            // Passive open.
            for peer in [None, Some(1u16), Some(12), Some(536), Some(1460)] {
                let mut b = made(65536, 41 + u32::from(opts));
                if opts & 1 != 0 {
                    b.rows[0].set_congestion_control(Algorithm::Cubic);
                }
                b.rows[0].set_ecn(opts & 2 != 0);
                b.rows[0].set_timestamps(opts & 4 != 0);
                b.listen(0, 80, Bound::Any).unwrap();
                let mut options = Summary::absent();
                options.mss = peer;
                if opts & 4 != 0 {
                    options.timestamps = Some(Timestamps { value: 1, echo: 0 });
                }
                let ecn = if opts & 2 != 0 { F_ECE | F_CWR } else { 0 };
                let out = Outgoing {
                    source_port: 10000,
                    destination_port: 80,
                    sequence: 5_000,
                    acknowledgment: 0,
                    flags: F_SYN | ecn,
                    window: 65535,
                    urgent: 0,
                    options,
                };
                let header = segment::encode(&A_TO_B, &out, &[]).expect("fits");
                let syn = header.bytes[..header.len as usize].to_vec();
                let _ = b.take(&A_TO_B, &syn, Syns::Taken, 2);
                let what = format!("accept opts {opts:#x} peer {peer:?} mtu {mtu}");
                check(&b.rows[0].incarnation, &what);
                checked += 1;
                if mtu != 0 {
                    let iss = b.rows[0].incarnation.send.iss;
                    let _ = icmp_error(&mut b, 0, too_big(mtu), wire(iss));
                    check(&b.rows[0].incarnation, &format!("{what} icmp"));
                    checked += 1;
                }
            }
        }
    }
    eprintln!("{checked} unseated rows checked");
}

/// mss_pos in the search.
#[test]
fn mss_pos_search() {
    let rep = search();
    holds(&rep, "mss_pos");
}

/// mss_pos, the crossing case: a SYN-SENT row offering Timestamps takes a
/// crossing SYN without Timestamps whose MSS option is `peer` (accepted:
/// Eff.snd.MSS = peer > 0), then the crossed SYN,ACK carrying Timestamps:
/// `crossing_syn_ack` takes Timestamps and lowers send MSS and SMSS by 12
/// with `sub0` before the fix; now Timestamps stay Off and SMSS is
/// the peer's MSS.
#[test]
fn crossing_syn_ack_with_timestamps_keeps_smss_positive() {
    for peer in [1u16, 12, 13, 536] {
        let mut a = made(65536, 5);
        let ends = Ends {
            network: A_TO_B,
            local_port: 10000,
            remote_port: 80,
        };
        a.connect(0, ends, 1).unwrap();
        a.rows[0].set_timestamps(true);
        let _ = drain(&mut a, 2);
        let iss = a.rows[0].incarnation.send.iss;
        let irs: u32 = 7_000;
        let seg = |flags: u8, ack: u32, ts: bool| {
            let mut options = Summary::absent();
            options.mss = Some(peer);
            if ts {
                options.timestamps = Some(Timestamps { value: 1, echo: 0 });
            }
            let out = Outgoing {
                source_port: 80,
                destination_port: 10000,
                sequence: irs,
                acknowledgment: ack,
                flags,
                window: 65535,
                urgent: 0,
                options,
            };
            let header = segment::encode(&B_TO_A, &out, &[]).expect("fits");
            header.bytes[..header.len as usize].to_vec()
        };
        let _ = a.take(&B_TO_A, &seg(F_SYN, 0, false), Syns::Taken, 3);
        let r = a.rows[0].incarnation;
        eprintln!(
            "peer {peer}: after crossing SYN {:?} send_mss {} SMSS {} cwnd {}",
            r.state, r.agreed.send_mss, r.congestion.mss, r.congestion.cwnd
        );
        if r.state != State::SynReceived {
            continue;
        }
        let _ = drain(&mut a, 4);
        let _ = a.take(
            &B_TO_A,
            &seg(F_SYN | F_ACK, wire(iss + 1), true),
            Syns::Taken,
            5,
        );
        let r = a.rows[0].incarnation;
        eprintln!(
            "peer {peer}: after crossed SYN,ACK {:?} crossing {:?} stamps {:?} send_mss {} SMSS {} cwnd {} una {} iss {}",
            r.state,
            r.send_cold.crossing,
            r.agreed.stamps,
            r.agreed.send_mss,
            r.congestion.mss,
            r.congestion.cwnd,
            r.send.una,
            r.send.iss
        );
        eprintln!(
            "peer {peer}: iss_guard reads: hold {} data end {} reduced_until {}",
            r.ecn.timer_hold,
            data_end(&r),
            r.ecn.reduced_until
        );
        // The crossing SYN without TSopt
        // decides Timestamps: the crossed SYN,ACK keeps Stamps Off, and the
        // send MSS and SMSS stay the peer's MSS, at least MIN_SEND_MSS.
        assert_eq!(r.state, State::SynReceived, "peer {peer}: {:?}", r.state);
        assert!(
            matches!(r.agreed.stamps, Stamps::Off),
            "peer {peer}: Timestamps on"
        );
        let floored = u64::from(peer).max(fictionet_layer_tcp::MIN_SEND_MSS);
        assert_eq!(r.agreed.send_mss, floored, "peer {peer}: send MSS");
        assert_eq!(r.congestion.mss, floored, "peer {peer}: SMSS");
    }
}

/// The same crossing with ECN on (ECN-setup SYN, ECN-setup SYN,ACK) and
/// the peer's MSS of 1 taken as MIN_SEND_MSS; then CLOSE (FIN-WAIT-1 at SND.UNA = ISS) and an
/// ECN-Echo ACK of ISS: prints whether `handle_ece` sets the timer hold at
/// SND.UNA = ISS (iss_guard / hold_iss_lt_una).
#[test]
fn crossing_smss_zero_then_ece_at_iss() {
    for close in [false, true] {
        let mut a = made(65536, 5);
        let ends = Ends {
            network: A_TO_B,
            local_port: 10000,
            remote_port: 80,
        };
        a.connect(0, ends, 1).unwrap();
        a.rows[0].set_timestamps(true);
        a.rows[0].set_ecn(true);
        let _ = drain(&mut a, 2);
        let iss = a.rows[0].incarnation.send.iss;
        let irs: u32 = 7_000;
        let seg = |seq: u32, flags: u8, ack: u32, ts: bool, mss: bool| {
            let mut options = Summary::absent();
            if mss {
                options.mss = Some(1);
            }
            if ts {
                options.timestamps = Some(Timestamps { value: 1, echo: 0 });
            }
            let out = Outgoing {
                source_port: 80,
                destination_port: 10000,
                sequence: seq,
                acknowledgment: ack,
                flags,
                window: 65535,
                urgent: 0,
                options,
            };
            let header = segment::encode(&B_TO_A, &out, &[]).expect("fits");
            header.bytes[..header.len as usize].to_vec()
        };
        let _ = a.take(
            &B_TO_A,
            &seg(irs, F_SYN | F_ECE | F_CWR, 0, false, true),
            Syns::Taken,
            3,
        );
        let _ = drain(&mut a, 4);
        let _ = a.take(
            &B_TO_A,
            &seg(irs, F_SYN | F_ACK | F_ECE, wire(iss + 1), true, true),
            Syns::Taken,
            5,
        );
        let r = a.rows[0].incarnation;
        eprintln!(
            "close {close}: {:?} ecn {:?} SMSS {} cwnd {} una-iss {} max-iss {}",
            r.state,
            r.agreed.ecn,
            r.congestion.mss,
            r.congestion.cwnd,
            r.send.una - r.send.iss,
            r.send.max - r.send.iss
        );
        // The crossing SYN without TSopt
        // decides Timestamps; the crossed SYN,ACK keeps Stamps Off and SMSS 48.
        assert_eq!(r.state, State::SynReceived, "close {close}: crossing lost");
        assert_eq!(r.congestion.mss, 48, "close {close}: SMSS changed");
        if close {
            a.rows[0].close().unwrap();
            let _ = drain(&mut a, 6);
        }
        let r = a.rows[0].incarnation;
        let ack = seg(irs.wrapping_add(1), F_ACK | F_ECE, wire(iss), true, false);
        let _ = a.take(&B_TO_A, &ack, Syns::Taken, 7);
        let q = a.rows[0].incarnation;
        eprintln!(
            "close {close}: {:?} -> {:?} una-iss {} hold {} data end-iss {} reduced_until {} SMSS {} cwnd {}",
            r.state,
            q.state,
            q.send.una.wrapping_sub(q.send.iss),
            q.ecn.timer_hold,
            data_end(&q).wrapping_sub(q.send.iss),
            q.ecn.reduced_until,
            q.congestion.mss,
            q.congestion.cwnd
        );
    }
}
