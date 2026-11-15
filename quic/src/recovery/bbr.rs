//! BBR version 3, draft-ietf-ccwg-bbr-03, on the events of RFC 9002
//! Appendix B.
//!
//! The functions are named for the draft's pseudocode in their comments.
//! Rates are in bytes per second, volumes in bytes, and gains in
//! hundredths. The draft's Infinity is the greatest `u64`.
//!
//! Where the draft leaves a choice to the transport:
//!
//! - A delivery rate sample is made once for each ACK frame, from the
//!   packets the frame newly acknowledged.
//! - Loss recovery starts at a congestion event and ends when a packet
//!   sent after that event is acknowledged, as in RFC 9002.
//! - The connection is application-limited while its holder says the
//!   sender is limited, and cwnd-limited in a round when a packet was sent
//!   with the window full.
//! - The two windowed maximum filters keep one value for the slot of time
//!   under way and one for the slot before it.
//! - `BBRAdaptLongTermModel` leaves the ACKS_PROBE_STOPPING phase once
//!   the round it waited for has started. As printed it would advance the
//!   BBR.max_bw filter on every round of ProbeBW_DOWN and ProbeBW_CRUISE,
//!   and the filter would hold two round trips, not the two cycles the
//!   draft says it holds.

use fictionet_core::{Fork, Time};

use super::control::{Controller, Flight, Flown, LEAST_DATAGRAM, initial_window, minimum_window};
use super::math::{SECOND, after, mul_div, since};

/// BBR.StartupPacingGain: 4 * ln(2).
const STARTUP_PACING_GAIN: u64 = 277;
/// BBR.DrainPacingGain.
const DRAIN_PACING_GAIN: u64 = 35;
/// The pacing gain of ProbeBW_DOWN.
const DOWN_PACING_GAIN: u64 = 90;
/// The pacing gain of ProbeBW_UP.
const UP_PACING_GAIN: u64 = 125;
/// BBR.DefaultCwndGain.
const DEFAULT_CWND_GAIN: u64 = 200;
/// The cwnd gain of ProbeBW_UP.
const UP_CWND_GAIN: u64 = 225;
/// BBR.ProbeRTTCwndGain.
const PROBE_RTT_CWND_GAIN: u64 = 50;
/// BBR.PacingMarginPercent.
const PACING_MARGIN: u64 = 1;
/// BBR.LossThresh, in hundredths.
const LOSS_THRESH: u64 = 2;
/// BBR.Beta, in hundredths.
const BETA: u64 = 70;
/// BBR.Headroom, in hundredths.
const HEADROOM: u64 = 15;
/// BBR.MinRTTFilterLen.
const MIN_RTT_FILTER: u64 = 10 * SECOND;
/// BBR.ProbeRTTInterval.
const PROBE_RTT_INTERVAL: u64 = 5 * SECOND;
/// BBR.ProbeRTTDuration.
const PROBE_RTT_DURATION: u64 = SECOND / 5;
/// BBR.ExtraAckedFilterLen, in round trips. Each of the filter's two
/// slots covers half of it.
const EXTRA_ACKED_FILTER: u32 = 10;
/// BBRStartupFullLossCnt.
const STARTUP_FULL_LOSS_COUNT: u32 = 6;
/// The most the send quantum may be.
const MOST_QUANTUM: u64 = 64 * 1024;
/// The draft's Infinity.
const INFINITY: u64 = u64::MAX;

/// BBR.state.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Fork)]
pub enum BbrState {
    /// Doubling the sending rate each round to find the bottleneck.
    Startup,
    /// Draining the queue Startup built.
    Drain,
    /// Sending below the bandwidth to leave headroom.
    ProbeBwDown,
    /// Sending at the bandwidth.
    ProbeBwCruise,
    /// Refilling the pipe before probing.
    ProbeBwRefill,
    /// Sending above the bandwidth to find more.
    ProbeBwUp,
    /// Holding little in flight to measure the round-trip time.
    ProbeRtt,
}

/// BBR.ack_phase.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Fork)]
enum AckPhase {
    /// Not waiting for anything.
    Init,
    ProbeStarting,
    ProbeStopping,
    Refilling,
    ProbeFeedback,
}

/// The per-packet state of the draft's sections 2.2 and 4.1.2.1.2.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Fork)]
pub struct BbrMark {
    /// P.delivered.
    delivered: u64,
    /// P.delivered_time.
    delivered_time: Time,
    /// P.first_sent_time.
    first_sent: Time,
    /// P.is_app_limited.
    app_limited: bool,
    /// P.tx_in_flight, counting the packet itself.
    tx_in_flight: u64,
    /// P.lost: C.lost when the packet was sent.
    lost: u64,
}

/// RS: the rate sample of the ACK frame being handled.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Fork)]
struct Sample {
    /// True once a packet has been put in the sample.
    has_data: bool,
    /// True once `delivery_rate` is a rate that can be trusted.
    valid: bool,
    prior_delivered: u64,
    is_app_limited: bool,
    send_elapsed: u64,
    ack_elapsed: u64,
    tx_in_flight: u64,
    lost: u64,
    newly_acked: u64,
    delivered: u64,
    delivery_rate: u64,
}

impl Sample {
    const EMPTY: Sample = Sample {
        has_data: false,
        valid: false,
        prior_delivered: 0,
        is_app_limited: false,
        send_elapsed: 0,
        ack_elapsed: 0,
        tx_in_flight: 0,
        lost: 0,
        newly_acked: 0,
        delivered: 0,
        delivery_rate: 0,
    };
}

/// The BBR congestion controller.
#[derive(Clone, Debug, PartialEq, Eq, Fork)]
pub struct Bbr {
    /// C.SMSS.
    datagram: u64,
    /// C.InitialCwnd.
    initial: u64,
    /// The state of the random stream the probe waits are drawn from.
    random: u64,
    /// True once the first packet has been sent and the clocks are set.
    started: bool,

    cwnd: u64,
    pacing_rate: u64,
    send_quantum: u64,

    /// C.delivered.
    delivered: u64,
    /// C.delivered_time.
    delivered_time: Time,
    /// C.first_sent_time.
    first_sent: Time,
    /// C.app_limited. Zero when not application-limited.
    app_limited: u64,
    /// C.lost.
    lost: u64,
    /// C.is_cwnd_limited: the window was full at some point in the last
    /// round trip or in the one under way.
    cwnd_limited: bool,
    /// The window was full at some point in the round trip under way.
    round_cwnd_limited: bool,
    rs: Sample,

    state: BbrState,
    pacing_gain: u64,
    cwnd_gain: u64,
    round_count: u64,
    round_start: bool,
    next_round_delivered: u64,
    idle_restart: bool,

    max_bw: u64,
    /// BBR.MaxBwFilter: the slot of this cycle and the slot of the last.
    bw_filter: [u64; 2],
    cycle_count: u64,
    bw_shortterm: u64,
    bw: u64,
    inflight_shortterm: u64,
    inflight_longterm: u64,
    max_inflight: u64,

    min_rtt: u64,
    min_rtt_stamp: Time,
    probe_rtt_min_delay: u64,
    probe_rtt_min_stamp: Time,
    probe_rtt_expired: bool,
    probe_rtt_done_stamp: Option<Time>,
    probe_rtt_round_done: bool,
    prior_cwnd: u64,

    extra_acked: u64,
    /// BBR.ExtraACKedFilter: the slot under way and the slot before it.
    extra_filter: [u64; 2],
    /// The rounds the slot under way has covered.
    extra_rounds: u32,
    extra_acked_interval_start: Time,
    extra_acked_delivered: u64,

    full_bw_reached: bool,
    full_bw_now: bool,
    full_bw: u64,
    full_bw_count: u32,

    bw_latest: u64,
    inflight_latest: u64,
    loss_round_delivered: u64,
    loss_round_start: bool,
    loss_in_round: bool,
    /// The bytes lost in the loss round under way.
    round_lost: u64,
    /// The loss detections in the loss round under way.
    round_loss_events: u32,

    ack_phase: AckPhase,
    bw_probe_samples: bool,
    bw_probe_up_rounds: u32,
    bw_probe_up_acks: u64,
    probe_up_cnt: u64,
    rounds_since_bw_probe: u64,
    bw_probe_wait: u64,
    cycle_stamp: Time,

    /// When loss recovery began, while in it.
    recovery: Option<Time>,
    /// BBR.round_count when loss recovery began.
    recovery_round: u64,
}

impl Bbr {
    /// A controller for datagrams of up to `datagram` bytes, which is
    /// taken as 1200 when it is less. `random` starts the stream its
    /// probe waits are drawn from (`BBROnInit`).
    pub fn new(datagram: u16, random: u64) -> Self {
        let datagram = u64::from(datagram.max(LEAST_DATAGRAM));
        let initial = initial_window(datagram);
        Bbr {
            datagram,
            initial,
            random,
            started: false,
            cwnd: initial,
            // BBRInitPacingRate, with no round-trip sample: the initial
            // window in one millisecond.
            pacing_rate: mul_div(initial.saturating_mul(1000), STARTUP_PACING_GAIN, 100),
            send_quantum: datagram.saturating_mul(2),
            delivered: 0,
            delivered_time: Time(0),
            first_sent: Time(0),
            app_limited: 0,
            lost: 0,
            cwnd_limited: false,
            round_cwnd_limited: false,
            rs: Sample::EMPTY,
            // BBREnterStartup.
            state: BbrState::Startup,
            pacing_gain: STARTUP_PACING_GAIN,
            cwnd_gain: DEFAULT_CWND_GAIN,
            // BBRInitRoundCounting.
            round_count: 0,
            round_start: false,
            next_round_delivered: 0,
            idle_restart: false,
            max_bw: 0,
            bw_filter: [0, 0],
            cycle_count: 0,
            // BBRResetShortTermModel.
            bw_shortterm: INFINITY,
            bw: 0,
            inflight_shortterm: INFINITY,
            inflight_longterm: INFINITY,
            max_inflight: initial,
            min_rtt: INFINITY,
            min_rtt_stamp: Time(0),
            probe_rtt_min_delay: INFINITY,
            probe_rtt_min_stamp: Time(0),
            probe_rtt_expired: false,
            probe_rtt_done_stamp: None,
            probe_rtt_round_done: false,
            prior_cwnd: 0,
            extra_acked: 0,
            extra_filter: [0, 0],
            extra_rounds: 0,
            extra_acked_interval_start: Time(0),
            extra_acked_delivered: 0,
            // BBRResetFullBW.
            full_bw_reached: false,
            full_bw_now: false,
            full_bw: 0,
            full_bw_count: 0,
            // BBRResetCongestionSignals.
            bw_latest: 0,
            inflight_latest: 0,
            loss_round_delivered: 0,
            loss_round_start: false,
            loss_in_round: false,
            round_lost: 0,
            round_loss_events: 0,
            ack_phase: AckPhase::ProbeStopping,
            bw_probe_samples: false,
            bw_probe_up_rounds: 0,
            bw_probe_up_acks: 0,
            probe_up_cnt: INFINITY,
            rounds_since_bw_probe: 0,
            bw_probe_wait: 0,
            cycle_stamp: Time(0),
            recovery: None,
            recovery_round: 0,
        }
    }

    /// BBR.state.
    pub fn state(&self) -> BbrState {
        self.state
    }

    /// BBR.max_bw: the estimated bottleneck bandwidth, in bytes per
    /// second. Zero before any sample.
    pub fn max_bw(&self) -> u64 {
        self.max_bw
    }

    /// BBR.min_rtt, in nanoseconds, once there is a sample.
    pub fn min_rtt(&self) -> Option<u64> {
        (self.min_rtt != INFINITY).then_some(self.min_rtt)
    }

    /// BBR.MinPipeCwnd.
    fn min_pipe(&self) -> u64 {
        self.datagram.saturating_mul(4)
    }

    /// The next value of the random stream (SplitMix64).
    fn draw(&mut self) -> u64 {
        self.random = self.random.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut mixed = self.random;
        mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        mixed ^ (mixed >> 31)
    }

    fn in_probe_bw(&self) -> bool {
        matches!(
            self.state,
            BbrState::ProbeBwDown
                | BbrState::ProbeBwCruise
                | BbrState::ProbeBwRefill
                | BbrState::ProbeBwUp
        )
    }

    /// `BBRIsProbingBW`.
    fn probing_bw(&self) -> bool {
        matches!(
            self.state,
            BbrState::Startup | BbrState::ProbeBwRefill | BbrState::ProbeBwUp
        )
    }

    /// `MarkConnectionAppLimited`.
    fn mark_app_limited(&mut self, in_flight: u64) {
        self.app_limited = self.delivered.saturating_add(in_flight).max(1);
    }

    // The round counter (draft section 5.5.1).

    /// `BBRStartRound`.
    fn start_round(&mut self) {
        self.next_round_delivered = self.delivered;
    }

    /// `BBRUpdateRound`.
    fn update_round(&mut self) {
        if self.rs.prior_delivered >= self.next_round_delivered {
            self.start_round();
            self.round_count = self.round_count.saturating_add(1);
            self.rounds_since_bw_probe = self.rounds_since_bw_probe.saturating_add(1);
            self.round_start = true;
            self.cwnd_limited = self.round_cwnd_limited;
            self.round_cwnd_limited = false;
        } else {
            self.round_start = false;
        }
    }

    // The delivery rate sample (draft section 4.1.2).

    /// `GenerateRateSample`, after `UpdateRateSample` has seen each newly
    /// acknowledged packet.
    fn generate_rate_sample(&mut self, flight: &Flight) {
        // Clear app-limited field if bubble is ACKed and gone.
        if self.app_limited != 0 && self.delivered > self.app_limited {
            self.app_limited = 0;
        }
        // Use the longer of the send_elapsed and ack_elapsed.
        let interval = self.rs.send_elapsed.max(self.rs.ack_elapsed);
        self.rs.delivered = self.delivered.saturating_sub(self.rs.prior_delivered);
        // An interval under the least round-trip time gives no reliable
        // sample.
        self.rs.valid = interval != 0 && interval >= flight.rtt.min;
        self.rs.delivery_rate = if self.rs.valid {
            mul_div(self.rs.delivered, SECOND, interval)
        } else {
            0
        };
    }

    // The model (draft section 5.5).

    /// `BBRUpdateMaxBw`. A sample that cannot be trusted moves the round
    /// counter and leaves the filter alone.
    fn update_max_bw(&mut self) {
        self.update_round();
        if self.rs.valid && (self.rs.delivery_rate >= self.max_bw || !self.rs.is_app_limited) {
            let slot = if self.cycle_count.is_multiple_of(2) {
                &mut self.bw_filter[0]
            } else {
                &mut self.bw_filter[1]
            };
            *slot = (*slot).max(self.rs.delivery_rate);
            self.max_bw = self.bw_filter[0].max(self.bw_filter[1]);
        }
    }

    /// `BBRAdvanceMaxBwFilter`: the cycle that begins takes the slot of
    /// the cycle before the last.
    fn advance_max_bw_filter(&mut self) {
        self.cycle_count = self.cycle_count.wrapping_add(1);
        if self.cycle_count.is_multiple_of(2) {
            self.bw_filter[0] = 0;
        } else {
            self.bw_filter[1] = 0;
        }
        self.max_bw = self.bw_filter[0].max(self.bw_filter[1]);
    }

    /// `BBRUpdateLatestDeliverySignals`.
    fn update_latest_delivery_signals(&mut self) {
        self.loss_round_start = false;
        self.bw_latest = self.bw_latest.max(self.rs.delivery_rate);
        self.inflight_latest = self.inflight_latest.max(self.rs.delivered);
        if self.rs.prior_delivered >= self.loss_round_delivered {
            self.loss_round_delivered = self.delivered;
            self.loss_round_start = true;
        }
    }

    /// `BBRAdvanceLatestDeliverySignals`.
    fn advance_latest_delivery_signals(&mut self) {
        if self.loss_round_start {
            self.bw_latest = self.rs.delivery_rate;
            self.inflight_latest = self.rs.delivered;
        }
    }

    /// `BBRResetCongestionSignals`.
    fn reset_congestion_signals(&mut self) {
        self.loss_in_round = false;
        self.bw_latest = 0;
        self.inflight_latest = 0;
    }

    /// `BBRUpdateCongestionSignals`.
    fn update_congestion_signals(&mut self) {
        self.update_max_bw();
        if !self.loss_round_start {
            return;
        }
        // BBRAdaptLowerBoundsFromCongestion: once per round, when not
        // probing for bandwidth.
        if !self.probing_bw() && self.loss_in_round {
            // BBRInitLowerBounds.
            if self.bw_shortterm == INFINITY {
                self.bw_shortterm = self.max_bw;
            }
            if self.inflight_shortterm == INFINITY {
                self.inflight_shortterm = self.cwnd;
            }
            // BBRLossLowerBounds.
            self.bw_shortterm = self.bw_latest.max(mul_div(self.bw_shortterm, BETA, 100));
            self.inflight_shortterm =
                self.inflight_latest
                    .max(mul_div(self.inflight_shortterm, BETA, 100));
        }
        self.loss_in_round = false;
    }

    /// `BBRResetShortTermModel`.
    fn reset_short_term_model(&mut self) {
        self.bw_shortterm = INFINITY;
        self.inflight_shortterm = INFINITY;
    }

    /// `BBRBoundBWForModel`.
    fn bound_bw_for_model(&mut self) {
        self.bw = self.max_bw.min(self.bw_shortterm);
    }

    /// `BBRUpdateACKAggregation`.
    fn update_ack_aggregation(&mut self, now: Time) {
        // Find excess ACKed beyond expected amount over this interval.
        let interval = since(now, self.extra_acked_interval_start);
        let mut expected = mul_div(self.bw, interval, SECOND);
        // Reset interval if ACK rate is below expected rate.
        if self.extra_acked_delivered <= expected {
            self.extra_acked_delivered = 0;
            self.extra_acked_interval_start = now;
            expected = 0;
        }
        self.extra_acked_delivered = self
            .extra_acked_delivered
            .saturating_add(self.rs.newly_acked);
        let extra = self
            .extra_acked_delivered
            .saturating_sub(expected)
            .min(self.cwnd);
        // In Startup the filter remembers one round.
        let rounds = if self.full_bw_reached {
            EXTRA_ACKED_FILTER / 2
        } else {
            1
        };
        if self.round_start {
            self.extra_rounds = self.extra_rounds.saturating_add(1);
            if self.extra_rounds >= rounds {
                self.extra_rounds = 0;
                self.extra_filter[1] = self.extra_filter[0];
                self.extra_filter[0] = 0;
            }
        }
        self.extra_filter[0] = self.extra_filter[0].max(extra);
        self.extra_acked = self.extra_filter[0].max(self.extra_filter[1]);
    }

    // Startup and Drain (draft sections 5.3.1 and 5.3.2).

    /// `BBRResetFullBW`.
    fn reset_full_bw(&mut self) {
        self.full_bw = 0;
        self.full_bw_count = 0;
        self.full_bw_now = false;
    }

    /// `BBRCheckFullBWReached`.
    fn check_full_bw_reached(&mut self) {
        if self.full_bw_now || !self.round_start || self.rs.is_app_limited || !self.rs.valid {
            return;
        }
        if self.rs.delivery_rate >= mul_div(self.full_bw, 125, 100) {
            // The bandwidth is still growing.
            self.reset_full_bw();
            self.full_bw = self.rs.delivery_rate;
            return;
        }
        // Another round without much growth.
        self.full_bw_count = self.full_bw_count.saturating_add(1);
        self.full_bw_now = self.full_bw_count >= 3;
        if self.full_bw_now {
            self.full_bw_reached = true;
        }
    }

    /// `BBRCheckStartupHighLoss` (draft section 5.3.1.3): after a full
    /// round in loss recovery, a round that lost more than BBR.LossThresh
    /// of what it delivered, in at least six loss detections, ends
    /// Startup.
    fn check_startup_high_loss(&mut self) {
        if !self.loss_round_start {
            return;
        }
        let high = self.round_loss_events >= STARTUP_FULL_LOSS_COUNT
            && self.round_lost > mul_div(self.inflight_latest, LOSS_THRESH, 100);
        if self.state == BbrState::Startup
            && self.recovery.is_some()
            && self.round_count > self.recovery_round
            && high
        {
            self.full_bw_reached = true;
            self.inflight_longterm = self.bdp(self.bw, 100).max(self.inflight_latest);
        }
        self.round_lost = 0;
        self.round_loss_events = 0;
    }

    /// `BBRCheckStartupDone`.
    fn check_startup_done(&mut self) {
        self.check_startup_high_loss();
        if self.state == BbrState::Startup && self.full_bw_reached {
            // BBREnterDrain.
            self.state = BbrState::Drain;
            self.pacing_gain = DRAIN_PACING_GAIN;
            self.cwnd_gain = DEFAULT_CWND_GAIN;
        }
    }

    /// `BBRCheckDrainDone`.
    fn check_drain_done(&mut self, now: Time, flight: &Flight) {
        if self.state == BbrState::Drain && flight.in_flight <= self.inflight(self.bw, 100) {
            // BBREnterProbeBW.
            self.cwnd_gain = DEFAULT_CWND_GAIN;
            self.start_probe_bw_down(now);
        }
    }

    // ProbeBW (draft section 5.3.3).

    /// `BBRPickProbeWait`.
    fn pick_probe_wait(&mut self) {
        // Decide the random round-trip bound for the wait: 0 or 1.
        self.rounds_since_bw_probe = self.draw() % 2;
        // Decide the random wall clock bound for the wait: 2 to 3 seconds.
        self.bw_probe_wait = SECOND
            .saturating_mul(2)
            .saturating_add(self.draw() % SECOND);
    }

    /// `BBRStartProbeBW_DOWN`.
    fn start_probe_bw_down(&mut self, now: Time) {
        self.reset_congestion_signals();
        // Not growing BBR.inflight_longterm.
        self.probe_up_cnt = INFINITY;
        self.pick_probe_wait();
        self.cycle_stamp = now;
        self.ack_phase = AckPhase::ProbeStopping;
        self.start_round();
        self.state = BbrState::ProbeBwDown;
        self.pacing_gain = DOWN_PACING_GAIN;
        self.cwnd_gain = DEFAULT_CWND_GAIN;
    }

    /// `BBRStartProbeBW_CRUISE`.
    fn start_probe_bw_cruise(&mut self) {
        self.state = BbrState::ProbeBwCruise;
        self.pacing_gain = 100;
        self.cwnd_gain = DEFAULT_CWND_GAIN;
    }

    /// `BBRStartProbeBW_REFILL`.
    fn start_probe_bw_refill(&mut self) {
        self.reset_short_term_model();
        self.bw_probe_up_rounds = 0;
        self.bw_probe_up_acks = 0;
        self.ack_phase = AckPhase::Refilling;
        self.start_round();
        self.state = BbrState::ProbeBwRefill;
        self.pacing_gain = 100;
        self.cwnd_gain = DEFAULT_CWND_GAIN;
    }

    /// `BBRStartProbeBW_UP`.
    fn start_probe_bw_up(&mut self) {
        self.ack_phase = AckPhase::ProbeStarting;
        self.start_round();
        self.reset_full_bw();
        self.full_bw = self.rs.delivery_rate;
        self.state = BbrState::ProbeBwUp;
        self.pacing_gain = UP_PACING_GAIN;
        self.cwnd_gain = UP_CWND_GAIN;
        self.raise_inflight_longterm_slope();
    }

    /// `BBRTargetInflight`.
    fn target_inflight(&self) -> u64 {
        self.bdp(self.bw, 100).min(self.cwnd)
    }

    /// `BBRIsTimeToProbeBW`.
    fn is_time_to_probe_bw(&mut self, now: Time) -> bool {
        // BBRHasElapsedInPhase and BBRIsRenoCoexistenceProbeTime.
        let waited = now > after(self.cycle_stamp, self.bw_probe_wait);
        let reno_rounds = (self.target_inflight() / self.datagram.max(1)).min(63);
        if waited || self.rounds_since_bw_probe >= reno_rounds {
            self.start_probe_bw_refill();
            return true;
        }
        false
    }

    /// `BBRIsTimeToCruise`.
    fn is_time_to_cruise(&self, flight: &Flight) -> bool {
        // Not enough headroom.
        if flight.in_flight > self.inflight_with_headroom() {
            return false;
        }
        flight.in_flight <= self.inflight(self.max_bw, 100)
    }

    /// `BBRIsTimeToGoDown`.
    fn is_time_to_go_down(&mut self) -> bool {
        if self.cwnd_limited && self.cwnd >= self.inflight_longterm {
            // The bandwidth is limited by BBR.inflight_longterm.
            self.reset_full_bw();
            self.full_bw = self.rs.delivery_rate;
            return false;
        }
        // We estimate we have fully used the path's bandwidth.
        self.full_bw_now
    }

    /// `BBRInflightWithHeadroom`.
    fn inflight_with_headroom(&self) -> u64 {
        if self.inflight_longterm == INFINITY {
            return INFINITY;
        }
        let headroom = mul_div(self.inflight_longterm, HEADROOM, 100).max(self.datagram);
        self.inflight_longterm
            .saturating_sub(headroom)
            .max(self.min_pipe())
    }

    /// `BBRRaiseInflightLongtermSlope`.
    fn raise_inflight_longterm_slope(&mut self) {
        let growth = self
            .datagram
            .checked_shl(self.bw_probe_up_rounds)
            .unwrap_or(INFINITY);
        self.bw_probe_up_rounds = self.bw_probe_up_rounds.saturating_add(1).min(30);
        self.probe_up_cnt = self.cwnd.checked_div(growth).unwrap_or(1).max(1);
    }

    /// `BBRProbeInflightLongtermUpward`. The count is in bytes: the limit
    /// grows by one datagram for every `probe_up_cnt` datagrams
    /// acknowledged.
    fn probe_inflight_longterm_upward(&mut self) {
        if !self.cwnd_limited || self.cwnd < self.inflight_longterm {
            // Not fully using BBR.inflight_longterm, so do not grow it.
            return;
        }
        self.bw_probe_up_acks = self.bw_probe_up_acks.saturating_add(self.rs.newly_acked);
        if self.bw_probe_up_acks >= self.probe_up_cnt.saturating_mul(self.datagram) {
            let delta = self
                .bw_probe_up_acks
                .checked_div(self.probe_up_cnt)
                .unwrap_or(0);
            self.bw_probe_up_acks = self
                .bw_probe_up_acks
                .saturating_sub(delta.saturating_mul(self.probe_up_cnt));
            self.inflight_longterm = self.inflight_longterm.saturating_add(delta);
        }
        if self.round_start {
            self.raise_inflight_longterm_slope();
        }
    }

    /// `IsInflightTooHigh`.
    fn is_inflight_too_high(lost: u64, tx_in_flight: u64) -> bool {
        lost > mul_div(tx_in_flight, LOSS_THRESH, 100)
    }

    /// `BBRAdaptLongTermModel`.
    fn adapt_long_term_model(&mut self) {
        if self.ack_phase == AckPhase::ProbeStarting && self.round_start {
            // Starting to get bandwidth probing samples.
            self.ack_phase = AckPhase::ProbeFeedback;
        }
        if self.ack_phase == AckPhase::ProbeStopping && self.round_start {
            // End of samples from the bandwidth probing phase. The phase
            // ends here, so that the filter advances once for each cycle
            // and holds two cycles, as the draft's section 2.11 says.
            self.bw_probe_samples = false;
            self.ack_phase = AckPhase::Init;
            if self.in_probe_bw() && !self.rs.is_app_limited {
                self.advance_max_bw_filter();
            }
        }
        if !Self::is_inflight_too_high(self.rs.lost, self.rs.tx_in_flight) {
            // The loss rate is safe. Adjust the upper bounds upward.
            if self.inflight_longterm == INFINITY {
                return;
            }
            if self.rs.tx_in_flight > self.inflight_longterm {
                self.inflight_longterm = self.rs.tx_in_flight;
            }
            if self.state == BbrState::ProbeBwUp {
                self.probe_inflight_longterm_upward();
            }
        }
    }

    /// `BBRUpdateProbeBWCyclePhase`.
    fn update_probe_bw_cycle_phase(&mut self, now: Time, flight: &Flight) {
        if !self.full_bw_reached {
            // Only handling steady-state behavior here.
            return;
        }
        self.adapt_long_term_model();
        match self.state {
            BbrState::ProbeBwDown => {
                if self.is_time_to_probe_bw(now) {
                    return;
                }
                if self.is_time_to_cruise(flight) {
                    self.start_probe_bw_cruise();
                }
            }
            BbrState::ProbeBwCruise => {
                self.is_time_to_probe_bw(now);
            }
            BbrState::ProbeBwRefill => {
                // After one round of REFILL, start UP.
                if self.round_start {
                    self.bw_probe_samples = true;
                    self.start_probe_bw_up();
                }
            }
            BbrState::ProbeBwUp => {
                if self.is_time_to_go_down() {
                    self.start_probe_bw_down(now);
                }
            }
            BbrState::Startup | BbrState::Drain | BbrState::ProbeRtt => {}
        }
    }

    /// `BBRHandleInflightTooHigh`.
    fn handle_inflight_too_high(&mut self, now: Time, tx_in_flight: u64, app_limited: bool) {
        // Only react once per bandwidth probe.
        self.bw_probe_samples = false;
        if !app_limited {
            self.inflight_longterm = tx_in_flight.max(mul_div(self.target_inflight(), BETA, 100));
        }
        if self.state == BbrState::ProbeBwUp {
            self.start_probe_bw_down(now);
        }
    }

    // ProbeRTT (draft section 5.3.4).

    /// `BBRUpdateMinRTT`.
    fn update_min_rtt(&mut self, now: Time, flight: &Flight) {
        self.probe_rtt_expired = now > after(self.probe_rtt_min_stamp, PROBE_RTT_INTERVAL);
        if let Some(rtt) = flight.sample
            && (rtt < self.probe_rtt_min_delay || self.probe_rtt_expired)
        {
            self.probe_rtt_min_delay = rtt;
            self.probe_rtt_min_stamp = now;
        }
        let min_rtt_expired = now > after(self.min_rtt_stamp, MIN_RTT_FILTER);
        if self.probe_rtt_min_delay < self.min_rtt || min_rtt_expired {
            self.min_rtt = self.probe_rtt_min_delay;
            self.min_rtt_stamp = self.probe_rtt_min_stamp;
        }
    }

    /// `BBRCheckProbeRTT`.
    fn check_probe_rtt(&mut self, now: Time, flight: &Flight) {
        if self.state != BbrState::ProbeRtt && self.probe_rtt_expired && !self.idle_restart {
            // BBREnterProbeRTT.
            self.state = BbrState::ProbeRtt;
            self.pacing_gain = 100;
            self.cwnd_gain = PROBE_RTT_CWND_GAIN;
            self.save_cwnd();
            self.probe_rtt_done_stamp = None;
            self.ack_phase = AckPhase::ProbeStopping;
            self.start_round();
        }
        if self.state == BbrState::ProbeRtt {
            self.handle_probe_rtt(now, flight);
        }
        if self.rs.delivered > 0 {
            self.idle_restart = false;
        }
    }

    /// `BBRHandleProbeRTT`.
    fn handle_probe_rtt(&mut self, now: Time, flight: &Flight) {
        // Ignore low rate samples during ProbeRTT.
        self.mark_app_limited(flight.in_flight);
        if self.probe_rtt_done_stamp.is_none() {
            if flight.in_flight <= self.probe_rtt_cwnd() {
                // Wait for at least ProbeRTTDuration to elapse, and for
                // at least one round.
                self.probe_rtt_done_stamp = Some(after(now, PROBE_RTT_DURATION));
                self.probe_rtt_round_done = false;
                self.start_round();
            }
            return;
        }
        if self.round_start {
            self.probe_rtt_round_done = true;
        }
        if self.probe_rtt_round_done {
            self.check_probe_rtt_done(now);
        }
    }

    /// `BBRCheckProbeRTTDone`.
    fn check_probe_rtt_done(&mut self, now: Time) {
        if self.probe_rtt_done_stamp.is_some_and(|done| now > done) {
            // Schedule the next ProbeRTT.
            self.probe_rtt_min_stamp = now;
            self.restore_cwnd();
            // BBRExitProbeRTT.
            self.reset_short_term_model();
            if self.full_bw_reached {
                self.start_probe_bw_down(now);
                self.start_probe_bw_cruise();
            } else {
                // BBREnterStartup.
                self.state = BbrState::Startup;
                self.pacing_gain = STARTUP_PACING_GAIN;
                self.cwnd_gain = DEFAULT_CWND_GAIN;
            }
        }
    }

    // The control parameters (draft section 5.6).

    /// `BBRSetPacingRateWithGain`.
    fn set_pacing_rate_with_gain(&mut self, gain: u64) {
        let rate = mul_div(mul_div(self.bw, gain, 100), 100 - PACING_MARGIN, 100);
        if self.full_bw_reached || rate > self.pacing_rate {
            self.pacing_rate = rate;
        }
    }

    /// `BBRSetSendQuantum`: what the pacing rate sends in a millisecond,
    /// between two datagrams and 64 kilobytes.
    fn set_send_quantum(&mut self) {
        self.send_quantum = (self.pacing_rate / 1000)
            .min(MOST_QUANTUM)
            .max(self.datagram.saturating_mul(2));
    }

    /// `BBRBDPMultiple`, for the bandwidth `bw`.
    fn bdp(&self, bw: u64, gain: u64) -> u64 {
        if self.min_rtt == INFINITY {
            // No valid round-trip samples yet.
            return self.initial;
        }
        mul_div(mul_div(bw, self.min_rtt, SECOND), gain, 100)
    }

    /// `BBRQuantizationBudget`.
    fn quantization_budget(&self, cap: u64) -> u64 {
        // BBRUpdateOffloadBudget: three send quanta.
        let cap = cap
            .max(self.send_quantum.saturating_mul(3))
            .max(self.min_pipe());
        if self.state == BbrState::ProbeBwUp {
            cap.saturating_add(self.datagram.saturating_mul(2))
        } else {
            cap
        }
    }

    /// `BBRInflight`, for the bandwidth `bw`.
    fn inflight(&self, bw: u64, gain: u64) -> u64 {
        self.quantization_budget(self.bdp(bw, gain))
    }

    /// `BBRSaveCwnd`.
    fn save_cwnd(&mut self) {
        self.prior_cwnd = if self.recovery.is_none() && self.state != BbrState::ProbeRtt {
            self.cwnd
        } else {
            self.prior_cwnd.max(self.cwnd)
        };
    }

    /// `BBRRestoreCwnd`.
    fn restore_cwnd(&mut self) {
        self.cwnd = self.cwnd.max(self.prior_cwnd);
    }

    /// `BBRProbeRTTCwnd`.
    fn probe_rtt_cwnd(&self) -> u64 {
        self.bdp(self.bw, PROBE_RTT_CWND_GAIN).max(self.min_pipe())
    }

    /// `BBRSetCwnd`.
    fn set_cwnd(&mut self) {
        // BBRUpdateMaxInflight.
        let cap = self
            .bdp(self.bw, self.cwnd_gain)
            .saturating_add(self.extra_acked);
        self.max_inflight = self.quantization_budget(cap);
        if self.full_bw_reached {
            self.cwnd = self
                .cwnd
                .saturating_add(self.rs.newly_acked)
                .min(self.max_inflight);
        } else if self.cwnd < self.max_inflight || self.delivered < self.initial {
            self.cwnd = self.cwnd.saturating_add(self.rs.newly_acked);
        }
        self.cwnd = self.cwnd.max(self.min_pipe());
        // BBRBoundCwndForProbeRTT.
        if self.state == BbrState::ProbeRtt {
            self.cwnd = self.cwnd.min(self.probe_rtt_cwnd());
        }
        // BBRBoundCwndForModel.
        let cap = match self.state {
            BbrState::ProbeBwDown | BbrState::ProbeBwRefill | BbrState::ProbeBwUp => {
                self.inflight_longterm
            }
            BbrState::ProbeRtt | BbrState::ProbeBwCruise => self.inflight_with_headroom(),
            BbrState::Startup | BbrState::Drain => INFINITY,
        };
        let cap = cap.min(self.inflight_shortterm).max(self.min_pipe());
        self.cwnd = self.cwnd.min(cap);
    }
}

impl Controller for Bbr {
    type Mark = BbrMark;

    fn sent(&mut self, now: Time, bytes: u64, flight: &Flight) -> BbrMark {
        if !self.started {
            self.started = true;
            self.min_rtt_stamp = now;
            self.probe_rtt_min_stamp = now;
            self.extra_acked_interval_start = now;
            self.cycle_stamp = now;
        }
        // CheckIfApplicationLimited.
        if flight.limited {
            self.mark_app_limited(flight.in_flight);
        }
        // BBROnTransmit: BBRHandleRestartFromIdle.
        if flight.in_flight == 0 && self.app_limited != 0 {
            self.idle_restart = true;
            self.extra_acked_interval_start = now;
            if self.in_probe_bw() {
                self.set_pacing_rate_with_gain(100);
            } else if self.state == BbrState::ProbeRtt {
                self.check_probe_rtt_done(now);
            }
        }
        // OnPacketSent, of the delivery rate sampler.
        if flight.in_flight == 0 {
            self.first_sent = now;
            self.delivered_time = now;
        }
        let tx_in_flight = flight.in_flight.saturating_add(bytes);
        if tx_in_flight.saturating_add(self.datagram) > self.cwnd {
            self.cwnd_limited = true;
            self.round_cwnd_limited = true;
        }
        BbrMark {
            delivered: self.delivered,
            delivered_time: self.delivered_time,
            first_sent: self.first_sent,
            app_limited: self.app_limited != 0,
            tx_in_flight,
            lost: self.lost,
        }
    }

    fn acked(&mut self, now: Time, packet: &Flown<BbrMark>, _flight: &Flight) {
        // Loss recovery ends when a packet sent after it began is
        // acknowledged.
        if self.recovery.is_some_and(|start| packet.sent > start) {
            self.recovery = None;
            self.restore_cwnd();
        }
        // UpdateRateSample.
        self.delivered = self.delivered.saturating_add(packet.bytes);
        self.delivered_time = now;
        // Packets come lowest number first, so one sent no earlier than
        // the last is the newest.
        if !self.rs.has_data || packet.sent >= self.first_sent {
            self.rs.has_data = true;
            self.rs.prior_delivered = packet.mark.delivered;
            self.rs.is_app_limited = packet.mark.app_limited;
            self.rs.send_elapsed = since(packet.sent, packet.mark.first_sent);
            self.rs.ack_elapsed = since(now, packet.mark.delivered_time);
            self.rs.tx_in_flight = packet.mark.tx_in_flight;
            self.rs.lost = self.lost.saturating_sub(packet.mark.lost);
            self.first_sent = packet.sent;
        }
        self.rs.newly_acked = self.rs.newly_acked.saturating_add(packet.bytes);
    }

    fn lost(&mut self, now: Time, packet: &Flown<BbrMark>, _flight: &Flight) {
        // BBRUpdateOnLoss: BBRHandleLostPacket.
        self.lost = self.lost.saturating_add(packet.bytes);
        self.round_lost = self.round_lost.saturating_add(packet.bytes);
        // BBRNoteLoss.
        if !self.loss_in_round {
            self.loss_round_delivered = self.delivered;
        }
        self.loss_in_round = true;
        if !self.bw_probe_samples {
            // Not a packet sent while probing bandwidth.
            return;
        }
        let tx_in_flight = packet.mark.tx_in_flight;
        let lost = self.lost.saturating_sub(packet.mark.lost);
        if Self::is_inflight_too_high(lost, tx_in_flight) {
            // BBRInflightLongtermFromLostPacket: the volume in flight at
            // which the losses crossed BBR.LossThresh.
            let inflight_prev = tx_in_flight.saturating_sub(packet.bytes);
            let lost_prev = lost.saturating_sub(packet.bytes);
            let lost_prefix = mul_div(
                inflight_prev
                    .saturating_mul(LOSS_THRESH)
                    .saturating_sub(lost_prev.saturating_mul(100)),
                1,
                100 - LOSS_THRESH,
            );
            let inflight_at_loss = inflight_prev.saturating_add(lost_prefix);
            self.handle_inflight_too_high(now, inflight_at_loss, packet.mark.app_limited);
        }
    }

    fn congestion(&mut self, now: Time, sent: Time, _flight: &Flight) {
        self.round_loss_events = self.round_loss_events.saturating_add(1);
        if self.recovery.is_some_and(|start| sent <= start) {
            return;
        }
        // BBROnEnterFastRecovery.
        self.save_cwnd();
        self.recovery = Some(now);
        self.recovery_round = self.round_count;
    }

    fn persistent(&mut self, _now: Time, flight: &Flight) {
        // BBROnEnterRTO: room for one more packet, not under QUIC's
        // minimum window.
        self.save_cwnd();
        self.cwnd = flight
            .in_flight
            .saturating_add(self.datagram)
            .max(minimum_window(self.datagram));
    }

    fn ack_end(&mut self, now: Time, flight: &Flight) {
        if !self.rs.has_data {
            // Nothing was delivered on this ACK.
            return;
        }
        // BBRUpdateOnACK.
        self.generate_rate_sample(flight);
        // BBRUpdateModelAndState.
        self.update_latest_delivery_signals();
        self.update_congestion_signals();
        self.update_ack_aggregation(now);
        self.check_full_bw_reached();
        self.check_startup_done();
        self.check_drain_done(now, flight);
        self.update_probe_bw_cycle_phase(now, flight);
        self.update_min_rtt(now, flight);
        self.check_probe_rtt(now, flight);
        self.advance_latest_delivery_signals();
        self.bound_bw_for_model();
        // BBRUpdateControlParameters.
        self.set_pacing_rate_with_gain(self.pacing_gain);
        self.set_send_quantum();
        self.set_cwnd();
        self.rs = Sample::EMPTY;
    }

    fn window(&self) -> u64 {
        self.cwnd
    }

    fn pace(&self) -> Option<u64> {
        Some(self.pacing_rate)
    }
}

#[cfg(kani)]
mod proofs {
    use super::*;
    use crate::recovery::rtt::Rtt;

    fn any_time() -> Time {
        Time(kani::any())
    }

    fn any_flight() -> Flight {
        Flight {
            in_flight: kani::any(),
            limited: kani::any(),
            rtt: Rtt {
                min: kani::any(),
                ..Rtt::new()
            },
            sample: kani::any(),
        }
    }

    fn any_state() -> BbrState {
        match kani::any::<u8>() % 7 {
            0 => BbrState::Startup,
            1 => BbrState::Drain,
            2 => BbrState::ProbeBwDown,
            3 => BbrState::ProbeBwCruise,
            4 => BbrState::ProbeBwRefill,
            5 => BbrState::ProbeBwUp,
            _ => BbrState::ProbeRtt,
        }
    }

    fn any_phase() -> AckPhase {
        match kani::any::<u8>() % 5 {
            0 => AckPhase::Init,
            1 => AckPhase::ProbeStarting,
            2 => AckPhase::ProbeStopping,
            3 => AckPhase::Refilling,
            _ => AckPhase::ProbeFeedback,
        }
    }

    fn any_mark() -> BbrMark {
        BbrMark {
            delivered: kani::any(),
            delivered_time: any_time(),
            first_sent: any_time(),
            app_limited: kani::any(),
            tx_in_flight: kani::any(),
            lost: kani::any(),
        }
    }

    fn any_packet() -> Flown<BbrMark> {
        Flown {
            sent: any_time(),
            bytes: u64::from(kani::any::<u16>()),
            mark: any_mark(),
        }
    }

    /// A state in which every field takes any value of its type.
    fn any_bbr() -> Bbr {
        let datagram = u64::from(kani::any::<u16>().max(LEAST_DATAGRAM));
        Bbr {
            datagram,
            initial: initial_window(datagram),
            random: kani::any(),
            started: kani::any(),
            cwnd: kani::any(),
            pacing_rate: kani::any(),
            send_quantum: kani::any(),
            delivered: kani::any(),
            delivered_time: any_time(),
            first_sent: any_time(),
            app_limited: kani::any(),
            lost: kani::any(),
            cwnd_limited: kani::any(),
            round_cwnd_limited: kani::any(),
            rs: Sample {
                has_data: kani::any(),
                valid: kani::any(),
                prior_delivered: kani::any(),
                is_app_limited: kani::any(),
                send_elapsed: kani::any(),
                ack_elapsed: kani::any(),
                tx_in_flight: kani::any(),
                lost: kani::any(),
                newly_acked: kani::any(),
                delivered: kani::any(),
                delivery_rate: kani::any(),
            },
            state: any_state(),
            pacing_gain: kani::any(),
            cwnd_gain: kani::any(),
            round_count: kani::any(),
            round_start: kani::any(),
            next_round_delivered: kani::any(),
            idle_restart: kani::any(),
            max_bw: kani::any(),
            bw_filter: kani::any(),
            cycle_count: kani::any(),
            bw_shortterm: kani::any(),
            bw: kani::any(),
            inflight_shortterm: kani::any(),
            inflight_longterm: kani::any(),
            max_inflight: kani::any(),
            min_rtt: kani::any(),
            min_rtt_stamp: any_time(),
            probe_rtt_min_delay: kani::any(),
            probe_rtt_min_stamp: any_time(),
            probe_rtt_expired: kani::any(),
            probe_rtt_done_stamp: kani::any::<bool>().then(any_time),
            probe_rtt_round_done: kani::any(),
            prior_cwnd: kani::any(),
            extra_acked: kani::any(),
            extra_filter: kani::any(),
            extra_rounds: kani::any(),
            extra_acked_interval_start: any_time(),
            extra_acked_delivered: kani::any(),
            full_bw_reached: kani::any(),
            full_bw_now: kani::any(),
            full_bw: kani::any(),
            full_bw_count: kani::any(),
            bw_latest: kani::any(),
            inflight_latest: kani::any(),
            loss_round_delivered: kani::any(),
            loss_round_start: kani::any(),
            loss_in_round: kani::any(),
            round_lost: kani::any(),
            round_loss_events: kani::any(),
            ack_phase: any_phase(),
            bw_probe_samples: kani::any(),
            bw_probe_up_rounds: kani::any(),
            bw_probe_up_acks: kani::any(),
            probe_up_cnt: kani::any(),
            rounds_since_bw_probe: kani::any(),
            bw_probe_wait: kani::any(),
            cycle_stamp: any_time(),
            recovery: kani::any::<bool>().then(any_time),
            recovery_round: kani::any(),
        }
    }

    /// From any state, sending a packet overflows nothing.
    #[kani::proof]
    fn sent_never_panics() {
        let mut bbr = any_bbr();
        bbr.sent(any_time(), u64::from(kani::any::<u16>()), &any_flight());
    }

    /// From any state, an acknowledged packet overflows nothing, and the
    /// bytes delivered never go down.
    #[kani::proof]
    fn acked_never_panics() {
        let mut bbr = any_bbr();
        let delivered = bbr.delivered;
        bbr.acked(any_time(), &any_packet(), &any_flight());
        assert!(bbr.delivered >= delivered);
    }

    /// From any state, a lost packet and a congestion event overflow
    /// nothing, and persistent congestion leaves at least kMinimumWindow.
    #[kani::proof]
    fn losses_never_panic() {
        let mut bbr = any_bbr();
        bbr.lost(any_time(), &any_packet(), &any_flight());
        bbr.congestion(any_time(), any_time(), &any_flight());
        bbr.persistent(any_time(), &any_flight());
        assert!(bbr.cwnd >= 2 * bbr.datagram);
    }

    /// From any state, the end of an ACK frame overflows nothing, and
    /// when the frame delivered something the window is left at
    /// BBR.MinPipeCwnd or more.
    #[kani::proof]
    fn ack_end_leaves_the_least_window() {
        let mut bbr = any_bbr();
        let had_data = bbr.rs.has_data;
        bbr.ack_end(any_time(), &any_flight());
        if had_data {
            assert!(bbr.cwnd >= 4 * bbr.datagram);
            assert!(!bbr.rs.has_data);
        }
    }
}
