//! `Machines.Calls.NoHangs` (`crates/base/core/verification/proofs/LayerNoHangs.lean`)
//! against the TCP layer, with the bound and the rank `tcp_no_hangs` states
//! (`TcpLayer/Top/NoHangs.lean`): the moves the statement counts at one time
//! (`prepare` then `emit`, `unsent` or `deferred`; `pull` handing a report
//! up; the rest poll, `prepare` answering nothing then `pull` nothing),
//! driven at random between inputs until the layer rests.
//!
//! What each run checks, at every time it is polled:
//! * no more than `ticks` silent moves in a row (`unsent`, `deferred`, a rest
//!   whose wake has already come);
//! * a rest never leaves a wake that has come, other than `u64::MAX`;
//! * a due layer's silent moves and rests do not raise `rank`, and a rest a
//!   due layer ends with leaves no wake or a lower `rank`;
//! * the moves at one time end (a run of a million moves fails the check).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::collections::VecDeque;

use crate::common::{A_TO_B, B_TO_A, Heap, Opens, checksum, prepare};
use fictionet_core::layer::{Layer, Pulled, Rows, Takes};
use fictionet_interface_streams::tcp::{TcpBound, TcpHostCall, TcpName, TcpSetting};
use fictionet_layer_tcp::{
    Arenas, Bound, Config, Conn, Ends, FAR, NO_RESET, Run, Syns, Tcp, layout, runs_for,
};
use fictionet_proto_tcp::segment::{self, Outgoing, Summary};

type Host = Tcp<Heap>;

fn made(connections: usize, bytes: usize, resets: usize, seed: u32) -> Host {
    let config = Config {
        connections,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs: runs_for(bytes),
        early_runs: runs_for(bytes),
        resets,
    };
    let need = layout(&config);
    let rows = (0..need.rows)
        .map(|_| {
            Conn::closed_with_flight(
                vec![0; need.receive_bytes],
                vec![0; need.send_bytes],
                vec![Run::EMPTY; need.early],
                vec![Run::EMPTY; need.runs],
                vec![Run::EMPTY; fictionet_layer_tcp::flight_runs_for(bytes)],
            )
        })
        .collect();
    let arenas = Arenas {
        rows,
        owed: vec![NO_RESET; need.owed],
    };
    let mut key = [0; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(&config, arenas, key).expect("the arenas fit the layout")
}

/// One row's share of `tcpTicks` (`rowTicks`), from the capacity `cap` of
/// its send buffer: three times its largest flight `cap + 2` (the cursor
/// with a retransmission timeout due, the lost segments to resend, the path
/// repair; SND.MAX is within the send buffer's octets and one each for the
/// SYN and the FIN), its control segments, timers, probe and reset bits and
/// its deferral. Octets refused one at a time: the smallest send MSS a row
/// can reach is one octet (this end's own device MTU of 41; a peer's MSS
/// option counts at least `MIN_SEND_MSS`, a path at least 552).
fn row_ticks(cap: u64) -> u64 {
    3 * cap + 93
}

/// `rowTicks` counted in segments of at least `seg` octets rather than
/// octets: `3 * ceil((cap + 2) / seg) + 93`. Not proved; printed beside
/// the runs for the send MSS of 48 the floor leaves (`MIN_SEND_MSS`).
fn row_ticks_in_segments(cap: u64, seg: u64) -> u64 {
    3 * (cap + 2).div_ceil(seg) + 93
}

/// The send MSS a row can lose to size refusals at one time
/// (`sendMssBudget`): a connected row's send MSS fits the device MSS, at most
/// 65495 octets.
const SEND_MSS_BUDGET: u64 = 65495;

/// The bound `tcp_no_hangs` states on silent moves at one time (`tcpTicks`),
/// from the arenas of the host `Tcp::new` was given: per row its `rowTicks`
/// and `SEND_MSS_BUDGET`, per owed place its reset refused and the head
/// deferred, and one.
fn ticks(h: &Host) -> u64 {
    rows_ticks(h) + 2 * h.owed.len() as u64 + 1
}

/// The rows' share of `tcpTicks`.
fn rows_ticks(h: &Host) -> u64 {
    (0..h.rows.count())
        .filter_map(|at| h.rows.row(at))
        .map(|c| row_ticks(c.send_buffer.capacity() as u64) + SEND_MSS_BUDGET)
        .sum()
}

/// The rank `tcp_no_hangs` states: twice the time left before `FAR` on the
/// host's clock, and one while the host's own wake has come on its clock and
/// is before `FAR - 1`. A wake of `FAR - 1` (`earliest_near_max`) is not
/// counted: a host whose clock is `FAR - 1` rests with that wake, and no
/// poll the statement counts (`now < u64::MAX / 2`) reaches it
/// (`due_rest_at_far_clock_keeps_rank`).
fn rank(h: &Host) -> u128 {
    let w = Layer::wake(h);
    let due = u128::from(w <= h.clock && w < FAR - 1);
    2 * u128::from(FAR - h.clock) + due
}

/// The rank as first typed: one while the wake has come on the clock, at
/// any value.
fn rank_first(h: &Host) -> u128 {
    let due = u128::from(Layer::wake(h) <= h.clock);
    2 * u128::from(FAR - h.clock) + due
}

/// The measures `tcp_no_hangs` is proved from (`TcpLayer/Lemmas/NoHangs/Measure.lean`),
/// computed on the native host.
mod measure {
    use super::Host;
    use crate::conn::{Answered, Fin, Isn, KeepAlive, Probe, Resend, Reset, State};
    use crate::{COLD_DEFERRED, seq};
    use fictionet_core::layer::Rows;

    /// A row's largest flight (`rowFlight`): the octets its send buffer
    /// holds, and one each for the SYN and the FIN. SND.MAX is within the
    /// send buffer's octets and the FIN (`send_max_le_buf`), and the buffer
    /// starts at most one past SND.UNA (the SYN), so SND.MAX - SND.UNA is
    /// at most this.
    pub fn row_flight(c: &crate::Conn<Vec<u8>, Vec<crate::Run>>) -> u128 {
        c.send_buffer.len as u128 + 2
    }

    /// The time the moves at `now` run at: the host's clock, moved on to
    /// `now` (`step_clock`).
    pub fn eff(h: &Host, now: u64) -> u64 {
        seq::clock_at(now).max(h.clock)
    }

    /// A lower bound of the flight's `retry_end` (a field private to
    /// `flight.rs`): where the walk over the packets left to repair ends
    /// (`Flight::oversized` with an MSS of 0 answers every packet piece
    /// from the cursor to `retry_end`).
    pub fn retry_end_low(c: &crate::Conn<Vec<u8>, Vec<crate::Run>>) -> u64 {
        let una = c.incarnation.send.una;
        let mut cursor = c.flight.retry_at().max(una);
        while let Some(run) = c.flight.oversized(cursor, una, 0) {
            if run.end <= cursor {
                break;
            }
            cursor = run.end;
        }
        cursor
    }

    /// The path repair still owed, with `end` taken as the flight's
    /// `retry_end`: the octets from the repair cursor (`retry_at`, at least
    /// SND.UNA) to it (at most a flight past SND.UNA), and the FIN when it
    /// is repaired apart (`repairPart`). `retry_end`
    /// changes only when a path repair begins (an ICMP input) or ends, so
    /// within one move any fixed `end` reads the change of this part
    /// exactly while the repair goes on.
    pub fn repair(c: &crate::Conn<Vec<u8>, Vec<crate::Run>>, end: u64) -> u128 {
        if !c.flight.has_retry() {
            return 0;
        }
        let una = u128::from(c.incarnation.send.una);
        let from = u128::from(c.flight.retry_at()).max(una);
        u128::from(end)
            .min(una + row_flight(c))
            .saturating_sub(from)
            + u128::from(c.flight.retries_fin())
    }

    /// Per row, SND.MAX: at least `retry_end` (`Flight::assert_flights`).
    pub fn caps(h: &Host) -> Vec<u64> {
        (0..h.rows.count())
            .map(|at| h.rows.row(at).map_or(0, |c| c.incarnation.send.max))
            .collect()
    }

    /// Per row, `retry_end_low`: at most `retry_end`.
    pub fn lows(h: &Host) -> Vec<u64> {
        (0..h.rows.count())
            .map(|at| h.rows.row(at).map_or(0, retry_end_low))
            .collect()
    }

    /// Per row, whether it repairs its path.
    pub fn retrying(h: &Host) -> Vec<bool> {
        (0..h.rows.count())
            .map(|at| h.rows.row(at).is_some_and(|c| c.flight.has_retry()))
            .collect()
    }

    /// Per row, `repair` with `ends`.
    pub fn repairs(h: &Host, ends: &[u64]) -> Vec<u128> {
        (0..h.rows.count())
            .map(|at| h.rows.row(at).map_or(0, |c| repair(c, ends[at])))
            .collect()
    }

    fn reached(t: u64, clk: u64) -> u128 {
        u128::from(t < seq::FAR && t <= clk)
    }

    fn deferred(c: &crate::Conn<Vec<u8>, Vec<crate::Run>>) -> bool {
        (c.incarnation.cold_mask & COLD_DEFERRED) != 0
    }

    pub fn probe_ans_bit(c: &crate::Conn<Vec<u8>, Vec<crate::Run>>) -> u128 {
        (if c.reopen.from_tw { 2 } else { 0 })
            + u128::from(matches!(c.incarnation.probe_answered, Answered::Yes))
    }

    /// When the next probe of a closed window is due (`probeAt`).
    fn probe_at(c: &crate::Conn<Vec<u8>, Vec<crate::Run>>) -> u64 {
        let i = &c.incarnation;
        if i.retrans.probe_ms == 0 {
            i.retrans.una_since.saturating_add(c.rto_ms())
        } else {
            i.timers.persist
        }
    }

    /// The row has to ask its peer (`askWaits`): its window probe is owed or
    /// due, or, on a row that does not probe and has nothing in flight, a
    /// keep-alive is owed.
    fn ask_waits(c: &crate::Conn<Vec<u8>, Vec<crate::Run>>, clk: u64) -> bool {
        let i = &c.incarnation;
        if c.probing() {
            matches!(i.retrans.probe_owed, Probe::Owed) || reached(probe_at(c), clk) == 1
        } else {
            i.send.max == i.send.una && matches!(i.keep_alive_owed, KeepAlive::Owed)
        }
    }

    /// `probeWork clk row`: what the probes can still make ticks do.
    fn probe_work(clk: u64, c: &crate::Conn<Vec<u8>, Vec<crate::Run>>) -> u128 {
        let i = &c.incarnation;
        if matches!(i.state, State::Closed | State::Listen) || !c.probing() {
            0
        } else {
            let due = match i.retrans.probe_owed {
                _ if i.retrans.probe_ms != 0 => reached(i.timers.persist, clk),
                Probe::No => reached(probe_at(c).min(i.timers.persist), clk),
                Probe::Owed => 0,
            };
            due + u128::from(i.timers.ack != seq::FAR)
        }
    }

    /// `tickingCount clk row`, with `cold` the row's deferral mark.
    pub fn ticking(clk: u64, c: &crate::Conn<Vec<u8>, Vec<crate::Run>>, cold: bool) -> u128 {
        let i = &c.incarnation;
        if cold {
            return reached(i.timers.idle, clk);
        }
        reached(i.timers.time_wait, clk)
            + u128::from(
                matches!(i.state, State::TimeWait)
                    && i.timers.time_wait == seq::FAR
                    && i.tw_at_far
                    && clk == seq::FAR,
            )
            + reached(i.timers.idle, clk)
            + reached(i.timers.retransmit, clk)
            + reached(i.timers.ack, clk)
            + match i.state {
                State::Closed => 0,
                // The timeout sends SND.NXT back, and the SYN,ACK sent
                // again can make the user timeout due.
                State::SynReceived => {
                    1 + reached(i.timers.retransmit, clk)
                        + if i.send.next > i.send.una {
                            0
                        } else {
                            1 - reached(i.timers.idle, clk)
                        }
                }
                _ => 1,
            }
    }

    pub fn reset_bit(c: &crate::Conn<Vec<u8>, Vec<crate::Run>>) -> u128 {
        u128::from(!matches!(c.reset, Reset::None))
    }

    fn syn_unsent_bit(c: &crate::Conn<Vec<u8>, Vec<crate::Run>>) -> u128 {
        let i = &c.incarnation;
        u128::from(
            matches!(i.isn, Isn::Due)
                && matches!(i.state, State::SynSent | State::SynReceived)
                && i.send.max == i.send.iss,
        )
    }

    fn resend_rank(c: &crate::Conn<Vec<u8>, Vec<crate::Run>>) -> u128 {
        let i = &c.incarnation;
        match i.resend {
            Resend::No => 0,
            Resend::First => 1,
            Resend::Lost => 2 + u128::from(seq::LIMIT - i.send_cold.rxt.min(seq::LIMIT)),
        }
    }

    const LIMIT: u128 = seq::LIMIT as u128;

    fn row_send_progress(c: &crate::Conn<Vec<u8>, Vec<crate::Run>>) -> u128 {
        let i = &c.incarnation;
        syn_unsent_bit(c) * ((LIMIT + 1) * (8 * (LIMIT + 4)))
            + u128::from(seq::LIMIT - i.send.next.min(seq::LIMIT)) * (8 * (LIMIT + 4))
            + resend_rank(c) * 8
            + 4 * u128::from(matches!(i.retrans.probe_owed, Probe::Owed))
            + if matches!(i.keep_alive_owed, KeepAlive::Owed) {
                2
            } else {
                0
            }
            + u128::from(i.ack_owed)
    }

    fn mss_budget(c: &crate::Conn<Vec<u8>, Vec<crate::Run>>) -> u128 {
        match c.incarnation.state {
            State::Closed | State::Listen => 0,
            _ => u128::from(c.incarnation.agreed.send_mss),
        }
    }

    /// Pending reports of a row: each one `pull` hands up.
    pub fn reports(c: &crate::Conn<Vec<u8>, Vec<crate::Run>>) -> u128 {
        let r = &c.reports;
        u128::from(!matches!(r.close, crate::conn::CloseReport::None))
            + u128::from(r.urgent)
            + u128::from(r.icmp.active)
            + u128::from(r.r1)
            + u128::from(r.abandoned > 0)
    }

    fn rows(h: &Host) -> impl Iterator<Item = &crate::Conn<Vec<u8>, Vec<crate::Run>>> {
        (0..h.rows.count()).filter_map(|at| h.rows.row(at))
    }

    /// A row's `flightRetryWork`, with `end` taken as its `retry_end`:
    /// twice the octets from `retry_at` to it, and the FIN repaired apart.
    pub fn retry_work(c: &crate::Conn<Vec<u8>, Vec<crate::Run>>, end: u64) -> u128 {
        if !c.flight.has_retry() {
            return 0;
        }
        2 * u128::from(end.saturating_sub(c.flight.retry_at())) + u128::from(c.flight.retries_fin())
    }

    /// Per row, `retry_work` with `ends`.
    pub fn retry_works(h: &Host, ends: &[u64]) -> Vec<u128> {
        (0..h.rows.count())
            .map(|at| h.rows.row(at).map_or(0, |c| retry_work(c, ends[at])))
            .collect()
    }

    /// `nhWork`: `retryBurst` (its levels, highest first, the path repair
    /// budget `repairBudget` with each row's `retry_end` taken from `ends`),
    /// then the owed replies not deferred, the rows deferred that owe
    /// again, and the reports owed up. Compared lexicographically.
    pub fn work(h: &Host, ends: &[u64]) -> [u128; 10] {
        let clk = h.clock;
        let l5 = u128::from(h.deferred_mask != 0 && h.deferred_at < clk);
        let mut l4 = 0;
        let mut l3 = 0;
        let mut resets = 0;
        let mut l1_hi = 0u128;
        let mut l1_lo = 0u128;
        let mut mss = 0;
        let mut cold_owes = 0;
        let mut reps = 0;
        let mut retry = 0;
        for (at, c) in (0..h.rows.count()).filter_map(|at| h.rows.row(at).map(|c| (at, c))) {
            l4 += probe_ans_bit(c);
            l3 += ticking(clk, c, deferred(c)) + probe_work(clk, c);
            resets += reset_bit(c);
            let (lo, carry) = l1_lo.overflowing_add(row_send_progress(c));
            l1_lo = lo;
            l1_hi += u128::from(carry);
            mss += mss_budget(c);
            cold_owes += u128::from(deferred(c) && c.owes);
            reps += reports(c);
            retry += retry_work(c, ends.get(at).copied().unwrap_or(c.incarnation.send.max));
        }
        let l2 = h.owed_len as u128 + resets;
        let owed_live = l2.saturating_sub(h.chosen_owed() as u128);
        [
            u128::from(seq::FAR - clk),
            l5,
            l4,
            l3,
            l2,
            l1_hi,
            l1_lo,
            mss,
            retry,
            owed_live * 1_000_000 + cold_owes * 1_000 + reps,
        ]
    }

    /// `nhSilent now`: what silent moves at `now` can still do, per row
    /// and per owed reply. Its parts, summed.
    pub fn silent_parts(h: &Host, now: u64, ends: &[u64]) -> Vec<(&'static str, u128)> {
        let e = eff(h, now);
        let marks_now = h.deferred_at == e;
        let mut parts = Vec::new();
        let owed_waiting = if marks_now { h.chosen_owed() } else { 0 };
        parts.push(("owed", h.owed_len as u128));
        parts.push((
            "owed not deferred",
            h.owed_len.saturating_sub(owed_waiting) as u128,
        ));
        for (at, c) in (0..h.rows.count()).filter_map(|at| h.rows.row(at).map(|c| (at, c))) {
            let i = &c.incarnation;
            let cold = marks_now && deferred(c);
            parts.push(("deferral", u128::from(c.owes || !cold)));
            parts.push(("ticking", 8 * ticking(e, c, cold)));
            parts.push(("probe", 8 * probe_ans_bit(c)));
            parts.push(("reset", 4 * reset_bit(c)));
            let live = !matches!(i.state, State::Closed | State::Listen);
            if live {
                let flight = row_flight(c);
                let una = u128::from(i.send.una);
                let next = u128::from(i.send.next);
                let max = u128::from(i.send.max);
                parts.push(("cursor", (una + flight).saturating_sub(next).min(flight)));
                // A retransmission timeout due moves SND.NXT back to
                // SND.UNA: the cursor rises by SND.NXT - SND.UNA.
                parts.push((
                    "rto",
                    if !cold && reached(i.timers.retransmit, e) == 1 {
                        next.saturating_sub(una).min(flight)
                    } else {
                        0
                    },
                ));
                parts.push((
                    "rxt",
                    match i.resend {
                        Resend::Lost => {
                            1 + max
                                .saturating_sub(una.max(u128::from(i.send_cold.rxt)))
                                .min(flight)
                        }
                        Resend::First => 1,
                        Resend::No => 0,
                    },
                ));
                parts.push((
                    "repair",
                    repair(c, ends.get(at).copied().unwrap_or(i.send.max)),
                ));
                // A probe that becomes due takes a waiting ACK along.
                parts.push((
                    "ack",
                    2 * u128::from(i.ack_owed || i.timers.ack != seq::FAR),
                ));
                parts.push(("keep-alive", 2 * u128::from(ask_waits(c, e))));
                parts.push(("syn", 2 * syn_unsent_bit(c)));
                parts.push((
                    "fin",
                    2 * u128::from(match i.send.fin {
                        Fin::None => false,
                        Fin::Queued => true,
                        Fin::Sent(at) => i.send.next <= at,
                    }),
                ));
            }
        }
        parts
    }

    pub fn silent(h: &Host, now: u64, ends: &[u64]) -> u128 {
        silent_parts(h, now, ends).iter().map(|p| p.1).sum()
    }

    /// The flight bound the cursor part reads: SND.MAX - SND.UNA is at most
    /// `row_flight` and SND.UNA <= SND.NXT <= SND.MAX on every row that
    /// sends.
    pub fn flight_ok(h: &Host) -> Option<String> {
        for c in rows(h) {
            let i = &c.incarnation;
            if matches!(i.state, State::Closed | State::Listen) {
                continue;
            }
            let (u, n, m) = (i.send.una, i.send.next, i.send.max);
            if !(u <= n && n <= m && u128::from(m - u) <= row_flight(c)) {
                return Some(format!("una {u} next {n} max {m} state {:?}", i.state));
            }
            if c.flight.has_retry() && retry_end_low(c) > m {
                return Some(format!("repair walk end {} past max {m}", retry_end_low(c)));
            }
        }
        None
    }
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn chance(&mut self, percent: u64) -> bool {
        self.below(100) < percent
    }
}

/// How the layer below answers an offered segment in one run.
#[derive(Clone, Copy, Debug)]
enum Below {
    /// Sends it, or at random refuses or defers it.
    Mixed,
    /// Defers every segment (`Sending::Later` for ever).
    Defers,
    /// Refuses every segment (`Sending::Never`) for a reason that counts it as
    /// lost, so the next one is offered at once.
    Refuses,
    /// Refuses every segment for want of a route, so each row's waits.
    NoWay,
    /// Refuses every segment as too large (`SendRefusal::TooLarge`), with a
    /// limit at random below or above the row's segment size.
    TooLarge,
}

#[derive(Default, Debug)]
struct Seen {
    polls: u64,
    moves: u64,
    silent_max: u64,
    silent_max_ratio: f64,
    rests: u64,
    due_rests: u64,
    due_ends: u64,
    rank_falls: u64,
    hangs: Vec<String>,
    late_rests: Vec<String>,
    rank_raised: Vec<String>,
    rank_kept: Vec<String>,
    over_ticks: Vec<String>,
    work_kept: Vec<String>,
    work_repair: u64,
    silent_kept: Vec<String>,
    silent_over: Vec<String>,
    flight_bad: Vec<String>,
    silent_measure_max: u128,
    silent_measure_ratio: f64,
    repair_silent: u64,
    prepare_raised: Vec<String>,
    move_kept: Vec<String>,
    /// Size refusals that lowered a row's send MSS: the prepared segment is
    /// dropped and `nhSilent` kept, `nhWork` falls (`mssBudget`).
    size_lowered: u64,
}

const MOVES_CAP: usize = 1_000_000;

/// The moves at `now` with no input between them, until the layer rests
/// with a wake after `now` (or no wake). `out` is where emitted segments go.
#[allow(
    clippy::too_many_arguments,
    reason = "one poll's driver state, passed as is"
)]
fn poll(
    h: &mut Host,
    now: u64,
    below: Below,
    rng: &mut Rng,
    ticks: u64,
    wire: &mut VecDeque<Vec<u8>>,
    seen: &mut Seen,
    tag: &str,
) {
    seen.polls += 1;
    let mut silent = 0u64;
    let mut buf = vec![0u8; 70000];
    for moves in 0.. {
        if moves >= MOVES_CAP {
            seen.hangs.push(format!(
                "{tag}: {MOVES_CAP} moves at {now}, silent {silent}"
            ));
            return;
        }
        seen.moves += 1;
        let wake_before = Layer::wake(h);
        let due_before = wake_before <= now;
        let rank_before = rank(h);
        check_state(h, now, ticks, seen, tag);
        // A report owed goes up (`Step.up`).
        if h.reports_owed && rng.chance(50) {
            let w = Works::of(h);
            if let Pulled::Up(_) = Takes::pull(h, now) {
                check_work(&w, h, "up", seen, tag, now);
                silent = 0;
                continue;
            }
        }
        let work_before = Works::of(h);
        let caps = measure::caps(h);
        let lows = measure::lows(h);
        let retrying_before = measure::retrying(h);
        let repair_caps = measure::repairs(h, &caps);
        let repair_lows = measure::repairs(h, &lows);
        let silent_before = measure::silent(h, now, &caps);
        let parts_before = measure::silent_parts(h, now, &caps);
        let repairing = parts_before.iter().any(|p| p.0 == "repair" && p.1 > 0);
        let silent_move;
        match prepare(h, now) {
            Some((len, _)) => {
                // `prepare` alone does not raise `nhSilent now`; the silent
                // move after it lowers it from there.
                let prepared = measure::silent(h, now, &caps);
                if prepared > silent_before {
                    seen.prepare_raised.push(format!(
                        "{tag}: prepare at {now}: nhSilent {silent_before} -> {prepared}"
                    ));
                }
                let pick = match below {
                    Below::Mixed => rng.below(4),
                    Below::Defers => 3,
                    Below::Refuses | Below::NoWay | Below::TooLarge => 2,
                };
                match pick {
                    0 | 1 => {
                        Layer::emit(h, now, &mut buf[..len]);
                        check_work(&work_before, h, "emit", seen, tag, now);
                        if rng.chance(85) {
                            wire.push_back(buf[..len].to_vec());
                        }
                        silent = 0;
                        silent_move = false;
                    }
                    2 => {
                        let why = match below {
                            Below::TooLarge => {
                                fictionet_interface_datagrams::SendRefusal::TooLarge(
                                    [60u32, 100, 300, 576, 1000, 1500, 65535]
                                        [rng.below(7) as usize],
                                )
                            }
                            Below::NoWay => fictionet_interface_datagrams::SendRefusal::NoRoute,
                            Below::Mixed if rng.chance(50) => {
                                fictionet_interface_datagrams::SendRefusal::NoRoute
                            }
                            _ => fictionet_interface_datagrams::SendRefusal::LocalNetwork,
                        };
                        let mss_before = send_mss_sum(h);
                        let silent_mss_prepared = prepared + mss_left(h);
                        Layer::unsent(h, now, why);
                        check_work(&work_before, h, "unsent", seen, tag, now);
                        if send_mss_sum(h) < mss_before {
                            seen.size_lowered += 1;
                            // `lowered_silentMss_lt`: `nhSilentMss` falls from
                            // the prepared state.
                            let after = measure::silent(h, now, &caps) + mss_left(h);
                            if after >= silent_mss_prepared {
                                seen.move_kept.push(format!(
                                    "{tag}: size refusal at {now} lowered a send MSS: nhSilentMss {silent_mss_prepared} -> {after}"
                                ));
                            }
                        } else {
                            check_from_prepared(
                                prepared,
                                &caps,
                                &retrying_before,
                                h,
                                now,
                                "unsent",
                                seen,
                                tag,
                            );
                            check_silent(
                                &Before {
                                    silent: silent_before,
                                    parts: &parts_before,
                                    caps: &caps,
                                    retrying: &retrying_before,
                                    repair_caps: &repair_caps,
                                    repair_lows: &repair_lows,
                                },
                                h,
                                now,
                                "unsent",
                                seen,
                                tag,
                            );
                        }
                        silent_move = true;
                    }
                    _ => {
                        Layer::deferred(h, now);
                        check_from_prepared(
                            prepared,
                            &caps,
                            &retrying_before,
                            h,
                            now,
                            "deferred",
                            seen,
                            tag,
                        );
                        check_work(&work_before, h, "deferred", seen, tag, now);
                        check_silent(
                            &Before {
                                silent: silent_before,
                                parts: &parts_before,
                                caps: &caps,
                                retrying: &retrying_before,
                                repair_caps: &repair_caps,
                                repair_lows: &repair_lows,
                            },
                            h,
                            now,
                            "deferred",
                            seen,
                            tag,
                        );
                        silent_move = true;
                    }
                }
            }
            None => match Takes::pull(h, now) {
                Pulled::Up(_) => {
                    // Not a `Step`: `prepare` answered nothing first. The
                    // pull's own move still lowers the work.
                    silent = 0;
                    silent_move = false;
                }
                _ => {
                    // A rest.
                    seen.rests += 1;
                    let w = Layer::wake(h);
                    let r = rank(h);
                    if due_before {
                        seen.due_rests += 1;
                        if r > rank_before {
                            seen.rank_raised.push(format!(
                                "{tag}: rest at {now} raised rank {rank_before} -> {r}"
                            ));
                        }
                    }
                    if w <= now && w != u64::MAX {
                        seen.late_rests
                            .push(format!("{tag}: rest at {now} left wake {w}"));
                        silent += 1;
                        if silent > ticks {
                            seen.over_ticks
                                .push(format!("{tag}: {silent} > {ticks} at {now}"));
                            return;
                        }
                        continue;
                    }
                    if due_before {
                        seen.due_ends += 1;
                        if w != u64::MAX {
                            if r < rank_before {
                                seen.rank_falls += 1;
                            } else {
                                seen.rank_kept.push(format!(
                                    "{tag}: due at {now} (wake {wake_before}) rested with wake {w}, rank {rank_before} -> {r}"
                                ));
                            }
                        }
                    }
                    return;
                }
            },
        }
        if silent_move {
            silent += 1;
            seen.repair_silent += u64::from(repairing);
            if due_before && rank(h) > rank_before {
                seen.rank_raised.push(format!(
                    "{tag}: silent move at {now} raised rank {rank_before} -> {}",
                    rank(h)
                ));
            }
            if silent > seen.silent_max {
                seen.silent_max = silent;
            }
            let ratio = silent as f64 / ticks as f64;
            if ratio > seen.silent_max_ratio {
                seen.silent_max_ratio = ratio;
            }
            if silent > ticks {
                seen.over_ticks
                    .push(format!("{tag}: {silent} > {ticks} at {now}"));
                return;
            }
        }
    }
}

/// The state checks at every move: the silent measure is within `ticks`,
/// and the flight bound the measure reads holds.
fn check_state(h: &Host, now: u64, ticks: u64, seen: &mut Seen, tag: &str) {
    let m = measure::silent(h, now, &measure::caps(h));
    if m > seen.silent_measure_max {
        seen.silent_measure_max = m;
    }
    let ratio = m as f64 / ticks as f64;
    if ratio > seen.silent_measure_ratio {
        seen.silent_measure_ratio = ratio;
    }
    if m > u128::from(ticks) {
        seen.silent_over
            .push(format!("{tag}: nhSilent {m} > ticks {ticks} at {now}"));
    }
    if let Some(bad) = measure::flight_ok(h) {
        seen.flight_bad.push(format!("{tag}: at {now}: {bad}"));
    }
}

/// `nhWork` before a move, with each row's `retry_end` taken as its
/// SND.MAX then (`caps`), and the rows' repair budgets with that and with
/// `measure::lows`.
struct Works {
    work: [u128; 10],
    caps: Vec<u64>,
    retrying: Vec<bool>,
    retry_caps: Vec<u128>,
    retry_lows: Vec<u128>,
}

impl Works {
    fn of(h: &Host) -> Self {
        let caps = measure::caps(h);
        let lows = measure::lows(h);
        Self {
            work: measure::work(h, &caps),
            retrying: measure::retrying(h),
            retry_caps: measure::retry_works(h, &caps),
            retry_lows: measure::retry_works(h, &lows),
            caps,
        }
    }
}

/// Every move at one time lowers `nhWork`. The path repair budget is read
/// as `check_silent` reads the repair part: exactly with SND.MAX before the
/// move for a repair that goes on, and with the lower bound of `retry_end`
/// before the move for one that ends.
fn check_work(b: &Works, h: &Host, what: &str, seen: &mut Seen, tag: &str, now: u64) {
    let retrying = measure::retrying(h);
    let mut before = b.work;
    for (at, (&was, &is)) in b.retrying.iter().zip(retrying.iter()).enumerate() {
        if was && !is {
            before[8] -= b.retry_caps[at] - b.retry_lows[at];
            seen.work_repair += 1;
        }
    }
    let after = measure::work(h, &b.caps);
    if after < before {
        return;
    }
    seen.work_kept.push(format!(
        "{tag}: {what} at {now}: work {before:?} -> {after:?}"
    ));
}

/// What a silent move is checked against: `nhSilent now` before it, with
/// each row's `retry_end` taken as its SND.MAX then (`caps`), and the
/// path repair parts with that and with `measure::lows`.
struct Before<'a> {
    silent: u128,
    parts: &'a [(&'static str, u128)],
    caps: &'a [u64],
    retrying: &'a [bool],
    repair_caps: &'a [u128],
    repair_lows: &'a [u128],
}

/// Every silent move at one time lowers `nhSilent now`. A row whose path
/// repair goes on through the move keeps its `retry_end`, so its repair
/// part is read exactly with SND.MAX before the move in its place; a row
/// whose repair ended is counted before the move with the lower bound of
/// its `retry_end`. A move never begins a repair.
fn check_silent(b: &Before<'_>, h: &Host, now: u64, what: &str, seen: &mut Seen, tag: &str) {
    let retrying = measure::retrying(h);
    let mut before = b.silent;
    for (at, (&was, &is)) in b.retrying.iter().zip(retrying.iter()).enumerate() {
        if is && !was {
            seen.flight_bad.push(format!(
                "{tag}: {what} at {now}: row {at} began a path repair"
            ));
        }
        if was && !is {
            before -= b.repair_caps[at] - b.repair_lows[at];
        }
    }
    let after = measure::silent(h, now, b.caps);
    if after < before {
        return;
    }
    let parts_after = measure::silent_parts(h, now, b.caps);
    let changed: Vec<String> = b
        .parts
        .iter()
        .zip(parts_after.iter())
        .filter(|(x, y)| x.1 != y.1)
        .map(|(x, y)| format!("{} {} -> {}", x.0, x.1, y.1))
        .collect();
    seen.silent_kept.push(format!(
        "{tag}: {what} at {now}: nhSilent {before} -> {after} ({}; parts {} -> {})",
        changed.join(", "),
        b.parts.len(),
        parts_after.len()
    ));
}

/// The silent move alone, from the state `prepare` left, lowers
/// `nhSilent now`. A row whose repair the move ended counts as before
/// (`check_silent`) and is not compared here: `check_silent` reads it.
#[allow(clippy::too_many_arguments)]
fn check_from_prepared(
    prepared: u128,
    caps: &[u64],
    retrying_before: &[bool],
    h: &Host,
    now: u64,
    what: &str,
    seen: &mut Seen,
    tag: &str,
) {
    let retrying = measure::retrying(h);
    if retrying_before
        .iter()
        .zip(retrying.iter())
        .any(|(b, a)| *b && !*a)
    {
        return;
    }
    let after = measure::silent(h, now, caps);
    if after >= prepared {
        seen.move_kept.push(format!(
            "{tag}: {what} at {now} from the prepared state: nhSilent {prepared} -> {after}"
        ));
    }
}

/// The send MSS of every row, summed.
fn send_mss_sum(h: &Host) -> u64 {
    (0..h.rows.count())
        .filter_map(|at| h.rows.row(at))
        .map(|c| c.incarnation.agreed.send_mss)
        .sum()
}

/// `mssLeft`: the send MSS of every row whose state has its four-tuple
/// (`TcpLayer/Lemmas/NoHangs/MssLeft.lean`).
fn mss_left(h: &Host) -> u128 {
    use crate::conn::State;
    (0..h.rows.count())
        .filter_map(|at| h.rows.row(at))
        .filter(|c| !matches!(c.incarnation.state, State::Closed | State::Listen))
        .map(|c| u128::from(c.incarnation.agreed.send_mss))
        .sum()
}

/// A peer that answers as a normal host would: every segment it owes sent.
fn drain_peer(b: &mut Host, now: u64, wire: &mut VecDeque<Vec<u8>>) {
    let mut out = vec![0u8; 70000];
    for _ in 0..10_000 {
        let Some((len, _)) = prepare(b, now) else {
            break;
        };
        Layer::emit(b, now, &mut out[..len]);
        wire.push_back(out[..len].to_vec());
    }
    while let Pulled::Up(_) = Takes::pull(b, now) {}
}

fn name_of(h: &Host, at: usize) -> Option<TcpName> {
    h.rows.row(at).map(|c| TcpName {
        row: at,
        generation: c.generation,
    })
}

/// A segment from B to A with random ports, flags, numbers and options.
fn stray(rng: &mut Rng) -> Vec<u8> {
    let flags = [0x02u8, 0x10, 0x04, 0x14, 0x12, 0x11, 0x18, 0x01][rng.below(8) as usize];
    let mut options = Summary::absent();
    if flags & 0x02 != 0 && rng.chance(50) {
        options.mss = Some([536u16, 1460, 64, 9000][rng.below(4) as usize]);
    }
    let out = Outgoing {
        source_port: [80u16, 81, 82, 4000][rng.below(4) as usize],
        destination_port: [10000u16, 10001, 10002, 80, 81, 7][rng.below(6) as usize],
        sequence: rng.next() as u32,
        acknowledgment: rng.next() as u32,
        flags,
        window: [0u16, 1, 512, 65535][rng.below(4) as usize],
        urgent: 0,
        options,
    };
    let text_len = [0usize, 0, 1, 100][rng.below(4) as usize];
    let text = vec![0x5a; text_len];
    let header = segment::encode(&B_TO_A, &out, &text).expect("fits");
    let mut seg = header.bytes[..header.len as usize].to_vec();
    seg.extend_from_slice(&text);
    let sum = checksum(&B_TO_A, &seg);
    seg[16..18].copy_from_slice(&sum.to_be_bytes());
    seg
}

fn run(seed: u64, connections: usize, bytes: usize, resets: usize, below: Below, seen: &mut Seen) {
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let mut a = made(connections, bytes, resets, seed as u32);
    // Every other peer has little room and seldom reads: its window closes,
    // and the probes of a closed window run.
    let seldom_reads = seed.is_multiple_of(2);
    let room = if seldom_reads { 2048 } else { 65536 };
    let mut b = made(3, room, 4, (seed as u32).wrapping_mul(7).wrapping_add(11));
    for at in 0..3 {
        let _ = b.listen(at, 80 + at as u16, Bound::Any);
    }
    let ticks = ticks(&a);
    let tag = format!("seed {seed} rows {connections} bytes {bytes} resets {resets} {below:?}");
    let mut now: u64 = 1;
    let mut to_b: VecDeque<Vec<u8>> = VecDeque::new();
    let mut to_a: VecDeque<Vec<u8>> = VecDeque::new();
    let data = vec![0xa5u8; bytes];
    for step in 0..300 {
        match rng.below(13) {
            0 => {
                let gap =
                    [0u64, 1, 5, 40, 200, 1000, 3000, 60_000, 1_000_000][rng.below(9) as usize];
                now += gap;
            }
            1 => {
                let at = rng.below(connections as u64) as usize;
                if rng.chance(50) {
                    let ends = Ends {
                        network: A_TO_B,
                        local_port: 10000 + at as u16,
                        remote_port: 80 + rng.below(4) as u16,
                    };
                    let _ = a.connect(at, ends, now);
                } else {
                    let _ = a.host_call(
                        now,
                        TcpHostCall::OpenPassive {
                            row: at,
                            local_port: 10000 + at as u16,
                            bound: TcpBound::Any,
                        },
                    );
                }
            }
            2 | 3 => {
                let at = rng.below(connections as u64) as usize;
                if let Some(name) = name_of(&a, at) {
                    let want = [1usize, 100, 1460, bytes][rng.below(4) as usize];
                    let count = match a.send_room(name) {
                        Some((first, second)) => {
                            let n = first.len().min(want);
                            first[..n].copy_from_slice(&data[..n]);
                            let m = second.len().min(want - n);
                            second[..m].copy_from_slice(&data[..m]);
                            n + m
                        }
                        None => 0,
                    };
                    let _ = a.host_call(
                        now,
                        TcpHostCall::SendWritten {
                            name,
                            count,
                            urgent: rng.chance(5),
                        },
                    );
                }
            }
            4 => {
                let at = rng.below(connections as u64) as usize;
                if let Some(name) = name_of(&a, at) {
                    let (x, y) = a.readable(name);
                    let count = x.len() + y.len();
                    let _ = a.host_call(now, TcpHostCall::ReceiveRead { name, count });
                }
            }
            5 => {
                let at = rng.below(connections as u64) as usize;
                if let Some(name) = name_of(&a, at) {
                    let call = match rng.below(3) {
                        0 => TcpHostCall::Close { name },
                        1 => TcpHostCall::Abort { name },
                        _ => TcpHostCall::Release { name },
                    };
                    let _ = a.host_call(now, call);
                }
            }
            6 => {
                let seg = stray(&mut rng);
                let _ = a.take(&B_TO_A, &seg, Syns::Taken, now);
            }
            7 => Layer::unblocked(&mut a),
            12 => {
                // A router on the path answers one of A's segments on the
                // wire with a smaller MTU (RFC 1191, RFC 8201): the row
                // repairs its flight at the new size.
                if !to_b.is_empty() {
                    let seg = &to_b[rng.below(to_b.len() as u64) as usize];
                    let port = u16::from_be_bytes([seg[0], seg[1]]);
                    let seq = u32::from_be_bytes([seg[4], seg[5], seg[6], seg[7]]);
                    let at = usize::from(port.wrapping_sub(10000));
                    if at < connections && a.rows.row(at).is_some() {
                        let mtu = [576u16, 700, 1000, 1280][rng.below(4) as usize];
                        let m = mtu.to_be_bytes();
                        let too_big = fictionet_interface_datagrams::IcmpMessage {
                            kind: 3,
                            code: 4,
                            rest: [0, 0, m[0], m[1]],
                        };
                        let _ = crate::common::icmp_error(&mut a, at, too_big, seq);
                    }
                }
            }
            _ => {
                // The wire: some segments each way, some lost.
                for _ in 0..rng.below(6) {
                    if let Some(seg) = to_b.pop_front()
                        && rng.chance(90)
                    {
                        let _ = b.take(&A_TO_B, &seg, Syns::Taken, now);
                    }
                }
                for _ in 0..rng.below(6) {
                    if let Some(seg) = to_a.pop_front()
                        && rng.chance(90)
                    {
                        let _ = a.take(&B_TO_A, &seg, Syns::Taken, now);
                    }
                }
                // The peer reads what it got.
                for at in 0..3 {
                    if seldom_reads && !rng.chance(10) {
                        continue;
                    }
                    if let Some(name) = name_of(&b, at) {
                        let (x, y) = b.readable(name);
                        let count = x.len() + y.len();
                        if count > 0 {
                            let _ = b.host_call(now, TcpHostCall::ReceiveRead { name, count });
                        }
                    }
                }
            }
        }
        drain_peer(&mut b, now, &mut to_a);
        let below_now = match below {
            Below::Mixed => Below::Mixed,
            other if step % 3 == 0 => other,
            _ => Below::Mixed,
        };
        poll(
            &mut a, now, below_now, &mut rng, ticks, &mut to_b, seen, &tag,
        );
        // Polled again at its own wake when that has come by the next time.
        let w = Layer::wake(&a);
        if w > now && w < now + 5000 && rng.chance(40) {
            now = w;
            poll(
                &mut a, now, below_now, &mut rng, ticks, &mut to_b, seen, &tag,
            );
        }
    }
}

fn report(seen: &Seen) {
    println!(
        "size refusals that lowered a send MSS: {}",
        seen.size_lowered
    );
    println!(
        "polls {} moves {} rests {} due rests {} due ends {} rank falls {} silent max {} (ratio to ticks {:.4})",
        seen.polls,
        seen.moves,
        seen.rests,
        seen.due_rests,
        seen.due_ends,
        seen.rank_falls,
        seen.silent_max,
        seen.silent_max_ratio
    );
    println!(
        "nhSilent max {} (ratio to ticks {:.6}); path repairs ended by a move {}; silent moves while a path repair is owed {}; size refusals that lowered a send MSS {}",
        seen.silent_measure_max,
        seen.silent_measure_ratio,
        seen.work_repair,
        seen.repair_silent,
        seen.size_lowered
    );
    for (what, v) in [
        ("hangs", &seen.hangs),
        ("rests leaving a wake that has come", &seen.late_rests),
        ("rank raised", &seen.rank_raised),
        ("due rests that kept rank", &seen.rank_kept),
        ("silent runs over ticks", &seen.over_ticks),
        ("moves that kept nhWork", &seen.work_kept),
        ("silent moves that kept nhSilent", &seen.silent_kept),
        ("states with nhSilent over ticks", &seen.silent_over),
        ("rows past the flight bound", &seen.flight_bad),
        ("prepares that raised nhSilent", &seen.prepare_raised),
        (
            "silent moves that kept nhSilent from the prepared state",
            &seen.move_kept,
        ),
    ] {
        println!("{what}: {}", v.len());
        for line in v.iter().take(5) {
            println!("  {line}");
        }
    }
}

fn check(below: Below, seeds: u64) {
    let mut seen = Seen::default();
    for seed in 1..=seeds {
        for &(connections, bytes, resets) in
            &[(1usize, 2048usize, 4usize), (3, 4096, 2), (2, 16384, 1)]
        {
            run(seed, connections, bytes, resets, below, &mut seen);
        }
    }
    assert_ends(&seen);
}

/// The runs in `seen` ended, and every move lowered the measures.
fn assert_ends(seen: &Seen) {
    report(seen);
    assert!(seen.hangs.is_empty(), "moves at one time that never end");
    assert!(seen.over_ticks.is_empty(), "silent runs past ticks");
    assert!(
        seen.late_rests.is_empty(),
        "a rest left a wake that has come"
    );
    assert!(
        seen.rank_raised.is_empty(),
        "a due layer's move raised the rank"
    );
    assert!(
        seen.rank_kept.is_empty(),
        "a due layer rested later with its rank kept"
    );
    assert!(seen.work_kept.is_empty(), "a move kept nhWork");
    assert!(seen.silent_kept.is_empty(), "a silent move kept nhSilent");
    assert!(seen.silent_over.is_empty(), "nhSilent over ticks");
    assert!(seen.flight_bad.is_empty(), "a row past the flight bound");
    assert!(seen.prepare_raised.is_empty(), "prepare raised nhSilent");
    assert!(
        seen.move_kept.is_empty(),
        "a silent move kept nhSilent from the prepared state"
    );
}

#[test]
fn no_hangs_mixed_below() {
    check(Below::Mixed, 200);
}

#[test]
fn no_hangs_below_defers() {
    check(Below::Defers, 200);
}

#[test]
fn no_hangs_below_refuses() {
    check(Below::Refuses, 200);
}

#[test]
fn no_hangs_below_has_no_way() {
    check(Below::NoWay, 200);
}

#[test]
fn no_hangs_below_too_large() {
    check(Below::TooLarge, 200);
}

/// Size refusals one octet below the send MSS at one time. A row with a small
/// send buffer on a device of IP MTU 9000 (MSS 8960) holds one octet to send;
/// the layer below refuses every segment as too large, naming a limit that
/// lowers the send MSS by one octet. Each refusal drops the segment, the row
/// owes it again, and `prepare` chooses it again: a silent move for each
/// octet the send MSS falls. Without the send MSS a row can lose
/// (`SEND_MSS_BUDGET`), `tcpTicks` is below that run.
#[test]
fn size_refusals_one_octet_at_a_time() {
    use crate::common::{Opens, made_rows, row_send, settle};
    let mut a = made_rows(1, 256, 5);
    let mut b = made_rows(1, 65536, 6);
    a.set_device_mtu(9000);
    b.set_device_mtu(9000);
    b.listen(0, 80, Bound::Any).unwrap();
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect_on_device(0, ends, 1, 9000).unwrap();
    settle(&mut a, &mut b, 1);
    assert_eq!(
        a.rows[0].incarnation.state,
        fictionet_layer_tcp::State::Established
    );
    let start = a.rows[0].incarnation.agreed.send_mss;
    let options: u64 = match a.rows[0].incarnation.agreed.stamps {
        fictionet_layer_tcp::Stamps::On => 12,
        fictionet_layer_tcp::Stamps::Off => 0,
    };
    let _ = row_send(&mut a, 0, &[0x5au8]);
    let ticks = ticks(&a);
    let now = 2;
    let mut silent = 0u64;
    while prepare(&mut a, now).is_some() {
        let mss = a.rows[0].incarnation.agreed.send_mss;
        let cap = u32::try_from(mss + options + 20 - 1).unwrap();
        Layer::unsent(
            &mut a,
            now,
            fictionet_interface_datagrams::SendRefusal::TooLarge(cap),
        );
        silent += 1;
        if a.rows[0].incarnation.agreed.send_mss >= mss {
            break;
        }
    }
    let without = ticks - a.rows.count() as u64 * SEND_MSS_BUDGET;
    println!(
        "send MSS {start} -> {}: {silent} silent moves at {now}; tcpTicks {ticks}, {without} without the send MSS",
        a.rows[0].incarnation.agreed.send_mss
    );
    assert!(
        silent > without,
        "the run needs the send MSS a row can lose"
    );
    assert!(silent <= ticks, "the size refusals stay within tcpTicks");
}

/// `rank` at the clock's last value, `FAR - 1`, polled at a small `now`: a
/// due rest that keeps the rank. Row 0 enters TIME-WAIT at `FAR - 1000`, so
/// its 2 MSL deadline saturates at `FAR` and `earliest_near_max` answers
/// `FAR - 1` for it. Row 1 defers a segment at `FAR - 999`, and a reset
/// from the peer at `FAR - 1` closes it, leaving the deferral behind the
/// clock (wake 0). Polled at 5, the layer is due, rests (the deferral
/// cleared, row 1 closed, row 0 not yet due) and leaves the wake `FAR - 1`:
/// after `5`, not `u64::MAX`, and on the clock, so `rank_first` is `2 + 1`
/// before and after: `rank_rest_lt` with the rank as first typed (`w' =
/// U64.max ∨ rank s' < rank s`) is false here. `rank` falls from 3 to 2.
#[test]
fn due_rest_at_far_clock_keeps_rank() {
    use crate::common::{drain, drain_reports, made_rows, row_send, settle};
    use fictionet_layer_tcp::State;
    let mut a = made_rows(2, 4096, 3);
    let mut b = made_rows(2, 4096, 5);
    b.listen(0, 80, Bound::Any).unwrap();
    b.listen(1, 81, Bound::Any).unwrap();
    for at in 0..2usize {
        let ends = Ends {
            network: A_TO_B,
            local_port: 10000 + at as u16,
            remote_port: 80 + at as u16,
        };
        a.connect(at, ends, 1).unwrap();
    }
    settle(&mut a, &mut b, 1);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(a.rows[1].incarnation.state, State::Established);
    let t = FAR - 1000;
    let n0 = name_of(&a, 0).unwrap();
    let _ = a.host_call(t, TcpHostCall::Close { name: n0 });
    settle(&mut a, &mut b, t);
    let m0 = name_of(&b, 0).unwrap();
    let _ = b.host_call(t, TcpHostCall::Close { name: m0 });
    settle(&mut a, &mut b, t);
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    drain_reports(&mut a);
    drain_reports(&mut b);
    assert!(row_send(&mut a, 1, &[0x11; 100]).unwrap_or(0) > 0);
    assert!(prepare(&mut a, t + 1).is_some(), "row 1 offers its text");
    Layer::deferred(&mut a, t + 1);
    assert!(a.deferred_mask != 0 && a.deferred_at == t + 1);
    let m1 = name_of(&b, 1).unwrap();
    let _ = b.host_call(FAR - 1, TcpHostCall::Abort { name: m1 });
    for seg in drain(&mut b, FAR - 1) {
        let _ = a.take(&B_TO_A, &seg, Syns::Taken, FAR - 1);
    }
    assert_eq!(a.rows[1].incarnation.state, State::Closed);
    drain_reports(&mut a);
    assert_eq!(a.clock, FAR - 1);
    assert!(a.deferred_mask != 0 && a.deferred_at != a.clock);
    let now = 5;
    let wake_before = Layer::wake(&a);
    let first_before = rank_first(&a);
    let rank_before = rank(&a);
    assert!(wake_before <= now, "due at {now}: wake {wake_before}");
    assert!(prepare(&mut a, now).is_none(), "prepare answers nothing");
    assert!(
        matches!(Takes::pull(&mut a, now), Pulled::Nothing),
        "pull answers nothing"
    );
    let w = Layer::wake(&a);
    let first = rank_first(&a);
    let r = rank(&a);
    println!(
        "due at {now} (wake {wake_before}), rested with wake {w}, first rank {first_before} -> {first}, rank {rank_before} -> {r}"
    );
    assert!(
        w > now && w != u64::MAX,
        "the rest leaves a later wake that is not never"
    );
    assert_eq!(w, FAR - 1);
    assert_eq!(
        first, first_before,
        "the first rank is kept: 2 * 1 + 1 before and after"
    );
    assert!(
        r < rank_before,
        "the rank falls: the wake FAR - 1 is not counted"
    );
}

/// A listener's half-open connection whose peer does not answer, with a user
/// timeout before, at and after the first retransmission timeout: the SYN,ACK
/// sent again lets a user timeout that ran out end the connection at the same
/// time (`tickingCount`).
#[test]
fn no_hangs_half_open_user_timeout() {
    let mut seen = Seen::default();
    for below in [Below::Mixed, Below::Defers, Below::Refuses] {
        for seed in 1..=60 {
            for ms in [500, 1000, 1500, 4000] {
                let mut rng = Rng(seed);
                let mut a = made(1, 2048, 1, seed as u32);
                let mut b = made(1, 2048, 1, seed as u32 + 100);
                a.listen(0, 80, Bound::Any).expect("the row is closed");
                let name = name_of(&a, 0).expect("the row listens");
                let setting = TcpSetting::UserTimeoutMs(ms);
                let _ = a.host_call(1, TcpHostCall::Set { name, setting });
                let ends = Ends {
                    network: B_TO_A,
                    local_port: 1000,
                    remote_port: 80,
                };
                b.connect(0, ends, 1).expect("the row is closed");
                let mut syn = VecDeque::new();
                drain_peer(&mut b, 1, &mut syn);
                let _ = a.take(&B_TO_A, &syn[0], Syns::Taken, 1);
                let ticks = ticks(&a);
                let tag = format!("half-open, user timeout {ms}, seed {seed}, {below:?}");
                let mut wire = VecDeque::new();
                for now in [1, 501, 1001, 1002, 1501, 3001, 4001, 7001] {
                    poll(
                        &mut a, now, below, &mut rng, ticks, &mut wire, &mut seen, &tag,
                    );
                }
            }
        }
    }
    assert_ends(&seen);
}

/// A host with a full send buffer that the congestion window lets go as a
/// large flight, and the time: ESTABLISHED, with the window grown by several
/// acknowledged rounds and nothing in flight.
fn large_flight() -> (Host, u64) {
    use crate::common::{Opts, pair, row_send, settle};
    let (mut a, mut b) = pair(Opts::PLAIN, 41);
    let data = vec![0x33u8; 65536];
    let mut now = 2;
    for _ in 0..30 {
        let _ = row_send(&mut a, 0, &data);
        settle(&mut a, &mut b, now);
        crate::common::drain_reports(&mut b);
        if let Some(name) = name_of(&b, 0) {
            let (x, y) = b.readable(name);
            let count = x.len() + y.len();
            let _ = b.host_call(now, TcpHostCall::ReceiveRead { name, count });
        }
        settle(&mut a, &mut b, now);
        now += 10;
    }
    let _ = row_send(&mut a, 0, &data);
    (a, now)
}

/// A large flight refused one segment at a time, all at one time.
#[test]
fn no_hangs_large_flight_refused() {
    let mut seen = Seen::default();
    let (mut a, now) = large_flight();
    let ticks = ticks(&a);
    poll(
        &mut a,
        now,
        Below::Refuses,
        &mut Rng(7),
        ticks,
        &mut VecDeque::new(),
        &mut seen,
        "large flight",
    );
    report(&seen);
    assert!(
        seen.silent_max > 1,
        "the flight is refused segment by segment"
    );
    assert!(seen.over_ticks.is_empty() && seen.hangs.is_empty());
    assert!(seen.work_kept.is_empty() && seen.silent_kept.is_empty());
    assert!(seen.silent_over.is_empty() && seen.flight_bad.is_empty());
}

/// The same flight with no route for ever: each poll ends at the first
/// refusal, the next one is for a timer, and R2 ends the connection ("at
/// least 100 seconds", RFC 9293 section 3.8.3).
#[test]
fn no_hangs_large_flight_without_a_way() {
    let mut seen = Seen::default();
    let (mut a, start) = large_flight();
    let ticks = ticks(&a);
    let (mut now, mut wake) = (start, start);
    while a.rows[0].incarnation.state != crate::State::Closed {
        assert!(seen.polls < 60, "{} polls by {now}", seen.polls);
        now = wake;
        poll(
            &mut a,
            now,
            Below::NoWay,
            &mut Rng(7),
            ticks,
            &mut VecDeque::new(),
            &mut seen,
            "no way",
        );
        wake = Layer::wake(&a);
        assert!(wake > now, "a poll at {now} left the wake {wake}");
    }
    report(&seen);
    assert_eq!(seen.silent_max, 1, "a poll offers the segment once");
    let after = now - start;
    assert!((100_000..2_000_000).contains(&after), "over after {after}");
    assert!(seen.over_ticks.is_empty() && seen.hangs.is_empty());
    assert!(seen.work_kept.is_empty() && seen.silent_kept.is_empty());
    assert!(seen.silent_over.is_empty() && seen.flight_bad.is_empty());
}

/// A path repair refused segment by segment: a flight in the network, a
/// smaller path MTU for one of its segments (RFC 1191), then every segment
/// the repair offers at one time refused, deferred, or either at random.
/// `nhSilent` counts the repair still owed (`measure::repair`), and each
/// silent move lowers it.
#[test]
fn no_hangs_path_repair_refused() {
    use crate::common::{icmp_error, row_send, settle};
    let mut seen = Seen::default();
    for (round, below) in [
        Below::Refuses,
        Below::Defers,
        Below::Mixed,
        Below::Refuses,
        Below::NoWay,
    ]
    .into_iter()
    .enumerate()
    {
        let mut a = made(1, 65536, 2, 41 + round as u32);
        let mut b = made(1, 65536, 2, 43 + round as u32);
        b.listen(0, 80, Bound::Any).unwrap();
        let ends = Ends {
            network: A_TO_B,
            local_port: 10000,
            remote_port: 80,
        };
        a.connect(0, ends, 1).unwrap();
        settle(&mut a, &mut b, 1);
        let data = vec![0x44u8; 65536];
        let mut now = 2;
        for _ in 0..8 {
            let _ = row_send(&mut a, 0, &data);
            settle(&mut a, &mut b, now);
            if let Some(name) = name_of(&b, 0) {
                let (x, y) = b.readable(name);
                let count = x.len() + y.len();
                let _ = b.host_call(now, TcpHostCall::ReceiveRead { name, count });
            }
            settle(&mut a, &mut b, now);
            now += 10;
        }
        let _ = row_send(&mut a, 0, &data);
        let mut out = vec![0u8; 70000];
        let mut seqs = Vec::new();
        while let Some((n, _)) = crate::common::pull(&mut a, &mut out, now) {
            seqs.push(u32::from_be_bytes([out[4], out[5], out[6], out[7]]));
            assert!(n > 20);
        }
        assert!(seqs.len() > 3, "a flight of several segments");
        let too_big = fictionet_interface_datagrams::IcmpMessage {
            kind: 3,
            code: 4,
            rest: [0, 0, 0x02, 0x40],
        };
        let _ = icmp_error(&mut a, 0, too_big, seqs[1 + round % 2]);
        assert!(a.rows[0].flight.has_retry(), "the row repairs its path");
        let ticks = ticks(&a);
        let mut rng = Rng(11 + round as u64);
        let mut wire = VecDeque::new();
        poll(
            &mut a,
            now,
            below,
            &mut rng,
            ticks,
            &mut wire,
            &mut seen,
            "path repair",
        );
    }
    report(&seen);
    assert!(
        seen.repair_silent > 0,
        "silent moves while a path repair is owed"
    );
    assert!(seen.over_ticks.is_empty() && seen.hangs.is_empty());
    assert!(seen.silent_kept.is_empty() && seen.silent_over.is_empty());
    assert!(seen.flight_bad.is_empty());
}

/// The head reset deferred at the clock's ceiling. A host whose clock
/// is `FAR - 1` (an input at `FAR - 1`) owes a reset for a segment to a
/// closed port. Polled at 5 (`now < u64::MAX / 2`), `prepare` offers the
/// reset and the layer below defers it. No later time comes to wait for, so
/// `deferred` drops the reply as `unsent` does (`deferred_eq_unsent_ceiling`):
/// the owed ring empties, `DEFERRED_OWED` stays clear, and `nhWork` and
/// `nhSilent 5` fall. The poll with a layer below that defers everything
/// then ends.
#[test]
fn deferred_reset_at_far_clock_ends() {
    let mut a = made(1, 2048, 4, 3);
    let out = Outgoing {
        source_port: 4000,
        destination_port: 7,
        sequence: 1000,
        acknowledgment: 2000,
        flags: 0x10,
        window: 512,
        urgent: 0,
        options: Summary::absent(),
    };
    let header = segment::encode(&B_TO_A, &out, &[]).expect("fits");
    let mut seg = header.bytes[..header.len as usize].to_vec();
    let sum = checksum(&B_TO_A, &seg);
    seg[16..18].copy_from_slice(&sum.to_be_bytes());
    let _ = a.take(&B_TO_A, &seg, Syns::Taken, FAR - 1);
    assert_eq!(a.clock, FAR - 1);
    assert_eq!(
        a.owed_len, 1,
        "a reset is owed for the segment to a closed port"
    );
    let now = 5;
    let w0 = Works::of(&a);
    let s0 = measure::silent(&a, now, &w0.caps);
    assert!(prepare(&mut a, now).is_some(), "the reset is offered");
    let s1 = measure::silent(&a, now, &w0.caps);
    Layer::deferred(&mut a, now);
    let w2 = measure::work(&a, &w0.caps);
    let s2 = measure::silent(&a, now, &w0.caps);
    println!(
        "work {:?} -> {:?}; nhSilent {s0} -> prepared {s1} -> {s2}",
        w0.work, w2
    );
    assert_eq!(a.owed_len, 0, "the deferral at the ceiling drops the reply");
    assert_eq!(
        a.deferred_mask & crate::DEFERRED_OWED,
        0,
        "the head is not marked deferred"
    );
    assert!(w2 < w0.work, "deferred lowers nhWork");
    assert!(s1 <= s0, "prepare does not raise nhSilent");
    assert!(s2 < s1, "deferred lowers nhSilent from the prepared state");
    assert!(prepare(&mut a, now).is_none(), "nothing is offered again");
    // The poll the native check runs: the layer below defers everything.
    let mut a = made(1, 2048, 4, 3);
    let _ = a.take(&B_TO_A, &seg, Syns::Taken, FAR - 1);
    assert_eq!(a.owed_len, 1);
    let mut seen = Seen::default();
    let mut rng = Rng(5);
    let mut wire = VecDeque::new();
    let ticks = ticks(&a);
    poll(
        &mut a,
        now,
        Below::Defers,
        &mut rng,
        ticks,
        &mut wire,
        &mut seen,
        "far clock",
    );
    report(&seen);
    assert!(seen.moves > 0, "the reset is offered and deferred");
    assert!(seen.hangs.is_empty(), "the moves at one time end");
    assert!(seen.work_kept.is_empty() && seen.silent_kept.is_empty());
    assert!(seen.over_ticks.is_empty() && seen.silent_over.is_empty());
    assert!(seen.move_kept.is_empty() && seen.prepare_raised.is_empty());
    assert_eq!(a.owed_len, 0);
}

/// How a row is brought to a small send MSS.
#[derive(Clone, Copy, Debug)]
enum Floor {
    /// The peer's SYN,ACK carries an MSS option of 1 (Timestamps off):
    /// Eff.snd.MSS is `MIN_SEND_MSS`, 48 (`send_mss_for`).
    PeerMss,
    /// An ICMP "fragmentation needed" reports the smallest IPv4 MTU, 68
    /// (`path_mtu`), after the window has grown: an MSS of 512, the path
    /// kept at 552 as IP keeps it, where 68 alone would leave 28.
    PathMtu,
    /// This end opens on a device whose IP MTU is 41: an MSS of 1, the
    /// smallest a row can reach.
    Device,
}

/// `seg`, a SYN, with its MSS option set to `mss`.
fn with_mss(seg: &[u8], mss: u16) -> Vec<u8> {
    use crate::common::{fix, header_len};
    let mut s = seg.to_vec();
    let end = header_len(&s);
    let mut i = 20;
    while i + 1 < end {
        match s[i] {
            0 => break,
            1 => i += 1,
            kind => {
                let len = (s[i + 1] as usize).max(2);
                if kind == 2 && len == 4 {
                    s[i + 2..i + 4].copy_from_slice(&mss.to_be_bytes());
                }
                i += len;
            }
        }
    }
    fix(&B_TO_A, &mut s);
    s
}

/// What `smallest_mss_run` saw of its row.
struct FloorRun {
    mss: u64,
    cap: u64,
    cwnd: u64,
    silent_max: u64,
    measure_max: u128,
    ticks: u64,
}

/// One row with a send buffer of `bytes`, ESTABLISHED and brought to a
/// small send MSS (`floor`) with its congestion window grown to the buffer,
/// then a full send buffer whose every segment IP refuses at one time.
fn smallest_mss_run(bytes: usize, floor: Floor) -> FloorRun {
    use crate::common::{F_SYN, flags_of, icmp_error, pull, row_send, settle};
    let mut seen = Seen::default();
    let mut a = made(1, bytes, 2, 41);
    let mut b = made(1, bytes, 2, 43);
    b.listen(0, 80, Bound::Any).unwrap();
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    let device = if matches!(floor, Floor::Device) {
        41
    } else {
        0
    };
    a.connect_on_device(0, ends, 1, device).unwrap();
    a.rows[0].set_timestamps(false);
    b.rows[0].set_timestamps(false);
    let mut out = vec![0u8; 70000];
    for _ in 0..4 {
        while let Some((n, _)) = pull(&mut a, &mut out, 1) {
            let _ = b.take(&A_TO_B, &out[..n], Syns::Taken, 1);
        }
        while let Some((n, _)) = pull(&mut b, &mut out, 1) {
            let mut s = out[..n].to_vec();
            if matches!(floor, Floor::PeerMss) && flags_of(&s) & F_SYN != 0 {
                s = with_mss(&s, 1);
            }
            let _ = a.take(&B_TO_A, &s, Syns::Taken, 1);
        }
    }
    settle(&mut a, &mut b, 1);
    assert_eq!(a.rows[0].incarnation.state, crate::conn::State::Established);
    a.rows[0].set_nagle(false);
    b.rows[0].set_nagle(false);
    match floor {
        Floor::PeerMss => assert_eq!(
            a.rows[0].incarnation.agreed.send_mss, 48,
            "the peer's MSS option of 1 taken as MIN_SEND_MSS"
        ),
        Floor::Device => assert_eq!(
            a.rows[0].incarnation.agreed.send_mss, 1,
            "the device MTU of 41 leaves an MSS of 1"
        ),
        Floor::PathMtu => {}
    }
    // The window grows over acknowledged rounds.
    let data = vec![0x55u8; bytes];
    let mut now = 2;
    for _ in 0..400 {
        if a.rows[0].incarnation.congestion.cwnd >= 2 * bytes as u64 {
            break;
        }
        let _ = row_send(&mut a, 0, &data);
        settle(&mut a, &mut b, now);
        if let Some(name) = name_of(&b, 0) {
            let (x, y) = b.readable(name);
            let count = x.len() + y.len();
            let _ = b.host_call(now, TcpHostCall::ReceiveRead { name, count });
        }
        settle(&mut a, &mut b, now);
        now += 250;
    }
    settle(&mut a, &mut b, now);
    let _ = row_send(&mut a, 0, &data);
    if matches!(floor, Floor::PathMtu) {
        // A few segments on the wire, one answered with the smallest MTU.
        let mut seqs = Vec::new();
        for _ in 0..4 {
            if let Some((_, _)) = pull(&mut a, &mut out, now) {
                seqs.push(u32::from_be_bytes([out[4], out[5], out[6], out[7]]));
            }
        }
        assert!(seqs.len() > 1, "segments on the wire");
        let too_big = fictionet_interface_datagrams::IcmpMessage {
            kind: 3,
            code: 4,
            rest: [0, 0, 0, 68],
        };
        let _ = icmp_error(&mut a, 0, too_big, seqs[1]);
        assert_eq!(
            a.rows[0].incarnation.agreed.send_mss, 512,
            "MSS at the smallest IPv4 MTU, kept at 552"
        );
    }
    let ticks = ticks(&a);
    let cwnd = a.rows[0].incarnation.congestion.cwnd;
    let mss = a.rows[0].incarnation.agreed.send_mss;
    let cap = a.rows[0].send_buffer.capacity() as u64;
    let mut rng = Rng(13);
    let mut wire = VecDeque::new();
    poll(
        &mut a,
        now,
        Below::Refuses,
        &mut rng,
        ticks,
        &mut wire,
        &mut seen,
        "smallest mss",
    );
    report(&seen);
    assert!(seen.over_ticks.is_empty() && seen.hangs.is_empty());
    assert!(seen.work_kept.is_empty() && seen.silent_kept.is_empty());
    assert!(seen.silent_over.is_empty() && seen.flight_bad.is_empty());
    assert!(seen.move_kept.is_empty() && seen.prepare_raised.is_empty());
    FloorRun {
        mss,
        cap,
        cwnd,
        silent_max: seen.silent_max,
        measure_max: seen.silent_measure_max,
        ticks,
    }
}

/// A row at a small send MSS refuses its whole send buffer at one time, for
/// send buffers of 64 KiB and 1 MiB: the longest silent run and the largest
/// `nhSilent` are within the row's `rowTicks` (`3 * cap + 93`), printed
/// beside the bound as first proved (`2 ^ 32 + 64` per row) and beside
/// `rowTicks` counted in segments of 48 octets.
#[test]
fn no_hangs_smallest_mss_refused() {
    println!(
        "buffer | floor | send MSS | cap | cwnd | silent run max | nhSilent max | rowTicks | in 48-octet segments | ticks | old per-row bound"
    );
    for bytes in [65536usize, 1 << 20] {
        for floor in [Floor::PeerMss, Floor::PathMtu, Floor::Device] {
            let r = smallest_mss_run(bytes, floor);
            println!(
                "{bytes} | {floor:?} | {} | {} | {} | {} | {} | {} | {} | {} | {}",
                r.mss,
                r.cap,
                r.cwnd,
                r.silent_max,
                r.measure_max,
                row_ticks(r.cap),
                row_ticks_in_segments(r.cap, 48),
                r.ticks,
                (1u64 << 32) + 64
            );
            assert!(r.silent_max > 1, "the flight is refused segment by segment");
            assert!(
                r.silent_max <= row_ticks(r.cap),
                "the silent run is within the row's bound"
            );
            assert!(
                r.measure_max <= u128::from(r.ticks),
                "nhSilent within ticks"
            );
        }
    }
}
