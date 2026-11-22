//! The connection variables (`TcpSpec.Tcb`) that are numbers and flags, and
//! the rules that read only them. Byte queues live in `send` and `receive`.
//!
//! Sequence positions are the spec's lifted integers, held as `u64`. The
//! sending side's positions are the spec's own: the engine draws each ISS
//! and puts it at `2^32 + ISS`. The receiving side's are the spec's plus
//! `2^32`, so a position lifted up to half a cycle below the peer's first
//! sequence number is still positive. Either way the wire value is the low
//! 32 bits. A connection whose position or counter comes near `2^62` aborts
//! itself (`Tcb::spent`). The clock runs to `u64::MAX`, and a deadline that
//! would come after it is stored at `FAR`, which never comes.

use fictionet_core::TimerTable;
use fictionet_core::rtt::{Tcp as Estimator, TcpConfig};
use fictionet_core::serial;

use fictionet_core::Address;

use crate::types::{Route, State, Threshold};

/// Where the receiving side's positions start: the spec's positions plus
/// this.
pub const RECEIVE_BASE: u64 = 1 << 32;
/// One sequence cycle.
pub const CYCLE: u64 = 1 << 32;
/// Half a cycle (RFC 9293 section 3.4).
pub const HALF: u64 = 1 << 31;
/// No position or counter of a live connection reaches this.
pub const LIMIT: u64 = 1 << 62;
/// The machine's horizon (`TcpSpec.horizon`): a position or counter here
/// spends the connection.
pub const HORIZON: u64 = LIMIT - 4 * CYCLE;
/// Deadlines stop here, and a deadline here never comes, like the later
/// one the spec computes: the clock may reach it, but no time is after it.
pub const FAR: u64 = u64::MAX;

/// `at + duration`, or `FAR` when that is later.
pub fn later(at: u64, duration: u64) -> u64 {
    at.saturating_add(duration)
}

/// Whether a deadline `at` has come by `now`: it is at or before `now`, and
/// it is not `FAR`, which never comes.
pub fn reached(at: u64, now: u64) -> bool {
    (at <= now) & (at < FAR)
}
/// RFC 7323 section 2.3: the largest window a peer can advertise.
pub const LARGEST_WINDOW: u64 = 65535 << 14;

pub fn min64(a: u64, b: u64) -> u64 {
    if a < b { a } else { b }
}

pub fn max64(a: u64, b: u64) -> u64 {
    if a < b { b } else { a }
}

/// Natural-number subtraction: zero when `b` exceeds `a`.
pub fn sub0(a: u64, b: u64) -> u64 {
    if a < b { 0 } else { a - b }
}

/// RFC 9293 section 3.4: the wire value of a position.
pub fn wire(position: u64) -> u32 {
    (position & 0xffff_ffff) as u32
}

/// RFC 9293 section 3.4 (`TcpSpec.liftSeq`): the position of `s` nearest
/// `base`, half a cycle away counting as below.
pub fn lift_seq(base: u64, s: u32) -> u64 {
    let d = ((s as u64) + CYCLE - (base & 0xffff_ffff)) & 0xffff_ffff;
    if d < HALF {
        base + d
    } else {
        sub0(base + d, CYCLE)
    }
}

/// RFC 9293 section 3.4 (`TcpSpec.liftSeq`, exactly): the position of `s`
/// nearest `base`, signed, from core's serial displacement (RFC 1982); half
/// a cycle away (no displacement) counts as below. FromIp 0 only for a
/// `base` within half a cycle of 0, where `lift_seq` stops at 0.
pub fn lift_signed(base: u64, s: u32) -> i128 {
    let d = match serial::signed_distance::<32>(wire(base) as u64, s as u64) {
        Some(d) => d,
        None => -(HALF as i128),
    };
    base as i128 + d
}

/// RFC 9293 section 3.4: `s` is at or after `base` in sequence space
/// (`base <= TcpSpec.liftSeq base s`), for every `base`, 0 included.
pub fn at_or_after(base: u64, s: u32) -> bool {
    match serial::signed_distance::<32>(wire(base) as u64, s as u64) {
        Some(d) => 0 <= d,
        None => false,
    }
}

/// RFC 9293 section 3.10.7.4 (`TcpSpec.inWindow`).
pub fn in_window(next: u64, window: u64, position: u64) -> bool {
    (next <= position) & (position < next + window)
}

/// Rows of the timer table: every deadline the spec services by polling
/// except R2, whose service depends on R1 (`TcpSpec.deadlines`).
pub const APPLICATION: usize = 0;
pub const TIME_WAIT: usize = 1;
pub const RETRANSMIT: usize = 2;
pub const ACK_DUE: usize = 3;
pub const PROBE: usize = 4;
pub const OVERRIDE: usize = 5;
pub const KEEP: usize = 6;
pub const TIMERS: usize = 7;

/// RFC 5681 sections 2 and 3 (`TcpSpec.Congestion`), in octets.
#[derive(Clone, Copy)]
pub struct Congestion {
    pub cwnd: u64,
    pub ssthresh: u64,
    pub mss: u64,
    pub initial: u64,
    pub duplicate_acks: u64,
    pub fast_recovery: bool,
    pub timeout_recovery: bool,
    pub limited_sent: u64,
    pub limited_allowance: u64,
    pub bytes_acked: u64,
    /// SND.NXT when congestion avoidance last raised cwnd. The next raise
    /// waits for an ACK from SND.UNA at or past it: every octet it
    /// acknowledges was sent after the last raise, so cwnd grows at most
    /// once between a segment's transmission and its ACK (RFC 5681 section
    /// 3.1, `TcpProtoSpec.CaPerRttOk`).
    pub round_end: u64,
}

impl Congestion {
    pub fn new() -> Self {
        Self {
            cwnd: 2 * 536,
            ssthresh: LARGEST_WINDOW,
            mss: 536,
            initial: 2 * 536,
            duplicate_acks: 0,
            fast_recovery: false,
            timeout_recovery: false,
            limited_sent: 0,
            limited_allowance: 0,
            bytes_acked: 0,
            round_end: 0,
        }
    }
}

impl Default for Congestion {
    fn default() -> Self {
        Self::new()
    }
}

/// RFC 6298 section 3: the segment timed for an RTT sample.
#[derive(Clone, Copy)]
pub struct Timed {
    pub start: u64,
    pub stop: u64,
    pub sent_at: u64,
}

/// RFC 5681 section 3.1 (`TcpSpec.pick`): a choice within `[low, high]`;
/// `None` is `high`.
pub fn pick(choice: Option<u64>, low: u64, high: u64) -> u64 {
    match choice {
        None => high,
        Some(x) => min64(high, max64(low, x)),
    }
}

/// RFC 5681 section 3.1 (`TcpSpec.initialWindow`).
pub fn initial_window(mss: u64) -> u64 {
    if mss > 2190 {
        2 * mss
    } else if mss > 1095 {
        3 * mss
    } else {
        4 * mss
    }
}

/// RFC 5681 section 3.1, equation (4) (`TcpSpec.lossThreshold`).
pub fn loss_threshold(flight: u64, mss: u64) -> u64 {
    max64(flight / 2, 2 * mss)
}

/// The congestion values RFC 5681 bounds only from above, and the other
/// choices RFC 9293 leaves to the implementation (`TcpSpec.Choice`). The
/// engine makes the same choice at every step.
#[derive(Clone, Copy)]
pub struct Choice {
    pub ack_delay: Option<u64>,
    pub initial_window: Option<u64>,
    pub loss_threshold: Option<u64>,
    pub one_segment: Option<u64>,
    pub restart_window: Option<u64>,
    pub growth: Option<u64>,
    pub close_ok: bool,
}

/// RFC 5681 section 3.1 (`TcpSpec.chosenThreshold`).
pub fn chosen_threshold(choice: &Choice, flight: u64, mss: u64) -> u64 {
    pick(choice.loss_threshold, 1, loss_threshold(flight, mss))
}

/// RFC 5681 sections 3.1 and 3.2 (`TcpSpec.newAck`): an ACK that moves
/// SND.UNA from `una`, acknowledging `bytes` octets of text, with SND.NXT at
/// `next`. Slow start runs while cwnd is below ssthresh; at or above it,
/// congestion avoidance, where "cwnd MUST NOT be increased by more than SMSS
/// bytes per RTT" (`round_end`). An ACK that acknowledges only the FIN
/// (`bytes` zero) still ends fast recovery: it "acknowledges previously
/// unacknowledged data" in rfc/tcp's sense (`acksNew`), so cwnd deflates to
/// ssthresh (section 3.2 step 6); it grows nothing.
pub fn new_ack(
    c: Congestion,
    choice: &Choice,
    byte_counting: bool,
    bytes: u64,
    una: u64,
    next: u64,
) -> Congestion {
    let mut reset = c;
    reset.duplicate_acks = 0;
    reset.timeout_recovery = false;
    reset.fast_recovery = false;
    reset.limited_sent = 0;
    reset.limited_allowance = 0;
    if c.fast_recovery {
        reset.cwnd = c.ssthresh;
        reset.bytes_acked = 0;
        return reset;
    }
    if bytes == 0 {
        return reset;
    }
    if c.cwnd < c.ssthresh {
        reset.cwnd = c.cwnd + pick(choice.growth, 0, min64(bytes, c.mss));
        reset.bytes_acked = 0;
        return reset;
    }
    let fresh = c.round_end <= una;
    if byte_counting {
        if fresh & (c.cwnd <= c.bytes_acked + bytes) {
            reset.cwnd = c.cwnd + pick(choice.growth, 0, c.mss);
            reset.bytes_acked = c.bytes_acked + bytes - c.cwnd;
            reset.round_end = next;
        } else {
            reset.bytes_acked = c.bytes_acked + bytes;
        }
        return reset;
    }
    if !fresh {
        return reset;
    }
    // Equation (3). A peer's zero MSS can leave cwnd at zero; the spec's
    // natural-number quotient is then zero.
    let quotient = if c.cwnd == 0 {
        0
    } else {
        c.mss * c.mss / c.cwnd
    };
    reset.cwnd = c.cwnd + min64(c.mss, max64(1, quotient));
    reset.round_end = next;
    reset
}

/// RFC 5681 section 3.2 (`TcpSpec.duplicateAck`).
pub fn duplicate_ack(
    c: Congestion,
    choice: &Choice,
    flight: u64,
    allow_limited: bool,
) -> Congestion {
    let count = c.duplicate_acks + 1;
    let mut next = c;
    next.duplicate_acks = count;
    if c.fast_recovery {
        next.cwnd = c.cwnd + c.mss;
        return next;
    }
    if count == 3 {
        let threshold = chosen_threshold(choice, sub0(flight, c.limited_sent), c.mss);
        next.fast_recovery = true;
        next.bytes_acked = 0;
        next.ssthresh = threshold;
        next.cwnd = no_raise_in_avoidance(c, threshold + 3 * c.mss);
        return next;
    }
    if allow_limited & (count <= 2) {
        next.limited_allowance = c.limited_allowance + c.mss;
    }
    next
}

/// The cwnd the third duplicate ACK (RFC 5681 section 3.2 step 3) or a
/// timeout (section 3.1) sets, `value`, kept at most cwnd in congestion
/// avoidance: `TcpProtoSpec.CaPerRttOk` counts those records there, and RFC
/// 5681 bounds both from above ("no more than").
pub fn no_raise_in_avoidance(c: Congestion, value: u64) -> u64 {
    if c.ssthresh <= c.cwnd {
        min64(c.cwnd, value)
    } else {
        value
    }
}

/// RFC 5681 section 3.2 step 1 (`TcpSpec.limitedTransmit`).
pub fn limited_transmit(c: &Congestion) -> u64 {
    if c.fast_recovery {
        0
    } else {
        c.limited_allowance
    }
}

/// RFC 5681 section 3.1 (`TcpSpec.congestionTimeout`).
pub fn congestion_timeout(c: Congestion, choice: &Choice, flight: u64) -> Congestion {
    let mut next = c;
    next.cwnd = no_raise_in_avoidance(c, pick(choice.one_segment, 1, c.mss));
    next.fast_recovery = false;
    next.duplicate_acks = 0;
    next.timeout_recovery = true;
    next.limited_sent = 0;
    next.limited_allowance = 0;
    next.bytes_acked = 0;
    if !c.timeout_recovery {
        next.ssthresh = chosen_threshold(choice, flight, c.mss);
    }
    next
}

/// RFC 5681 section 4.1 (`TcpSpec.idleRestart`): RW = min(IW, cwnd), with
/// IW at most the initial window of the SMSS now (`TcpProtoSpec.IdleRestartOk`),
/// which a smaller path MSS lowers below the one chosen at the handshake.
pub fn idle_restart(c: Congestion, choice: &Choice, idle_for: u64, rto: u64) -> Congestion {
    let mut next = c;
    if idle_for > rto {
        let iw = min64(c.initial, initial_window(c.mss));
        next.cwnd = pick(choice.restart_window, 1, min64(iw, c.cwnd));
    }
    next
}

/// RFC 9293 sections 3.3.2 and 3.10.7.4 (`TcpSpec.synchronized`).
pub fn synchronized(s: State) -> bool {
    match s {
        State::SynReceived
        | State::Established
        | State::FinWaitOne
        | State::FinWaitTwo
        | State::CloseWait
        | State::Closing
        | State::LastAck
        | State::TimeWait => true,
        State::Closed | State::Listen | State::SynSent => false,
    }
}

/// RFC 9293 section 3.10.2 (`TcpSpec.writable`).
pub fn writable(s: State) -> bool {
    match s {
        State::SynSent | State::SynReceived | State::Established | State::CloseWait => true,
        _ => false,
    }
}

/// RFC 9293 section 3.10.7.4 (`TcpSpec.readable`).
pub fn readable(s: State) -> bool {
    match s {
        State::Established | State::FinWaitOne | State::FinWaitTwo => true,
        _ => false,
    }
}

/// RFC 9293 section 3.3.2 (`TcpSpec.holdsSequence`).
pub fn holds_sequence(s: State) -> bool {
    match s {
        State::Closed | State::Listen => false,
        _ => true,
    }
}

/// RFC 7323 section 5.2 (`TcpSpec.olderTimestamp`).
pub fn older_timestamp(a: u32, b: u32) -> bool {
    let d = ((b as u64) + CYCLE - (a as u64)) & 0xffff_ffff;
    (0 < d) & (d < HALF)
}

/// RFC 9293 section 3.7.1 (`TcpSpec.effectiveMss`).
pub fn effective_mss(
    peer: Option<u16>,
    ipv6: bool,
    path_mtu: u64,
    ip_options: u64,
    tcp_options: u64,
) -> u64 {
    let default = if ipv6 { 1220 } else { 536 };
    let offered = match peer {
        Some(mss) => mss as u64,
        None => default,
    };
    let headers = if ipv6 { 60 } else { 40 };
    sub0(
        sub0(min64(offered, sub0(path_mtu, headers)), ip_options),
        tcp_options,
    )
}

/// The spec's `retryDuration`, compared with a bound without building the
/// sum past it: whether `rto` and its successive backoffs, `count` of
/// them, add up to less than `bound`. Once the backoff stops growing the
/// remaining terms are equal and counted at once. The RTO is the
/// estimator's own, in 128 bits (core stops it at 2^64): with a 64-bit
/// bound, stopping there never changes the answer
/// (`TcpSpec.retryDuration_clip`).
pub fn retry_below(rto: u128, ceiling: Option<u64>, count: u64, bound: u64) -> bool {
    let bound = bound as u128;
    let mut sum: u128 = 0;
    let mut current = rto;
    let mut left = count;
    while left > 0 {
        if sum.saturating_add(current) >= bound {
            return false;
        }
        let next = bound_rto_wide(ceiling, 2 * current);
        if next == current {
            // This term and every later one is `current`.
            return (bound - sum - 1) / current >= left as u128;
        }
        sum += current;
        current = next;
        left -= 1;
    }
    sum < bound
}

/// RFC 6298 sections 2.4 and 2.5 (`TcpSpec.boundRto`).
pub fn bound_rto_wide(ceiling: Option<u64>, x: u128) -> u128 {
    let floor = if x < 1000 { 1000 } else { x };
    match ceiling {
        None => floor,
        Some(cap) => {
            let cap = if cap < 60000 { 60000 } else { cap as u128 };
            if floor < cap { floor } else { cap }
        }
    }
}

/// A TIME-WAIT connection, kept while the new incarnation a reused SYN
/// opened is in SYN-RECEIVED (RFC 9293 section 3.6, RFC 6191 section 2;
/// `TcpSpec.Engine.previousTimeWait`): its TCB and where its received text
/// starts and ends in the receive buffer. SYN-RECEIVED takes no text into
/// the buffer, so the octets stay where they were.
#[derive(Clone, Copy)]
pub struct Saved {
    pub tcb: Tcb,
    pub start: u64,
    pub ready: u64,
}

/// The connection variables that are numbers and flags. Hot fields first:
/// the sequence and window state every segment reads.
#[derive(Clone, Copy)]
pub struct Tcb {
    pub snd_una: u64,
    pub snd_next: u64,
    pub rcv_next: u64,
    pub now: u64,
    pub snd_window: u64,
    pub rcv_window: u64,
    pub max_rcv_right: u64,
    pub last_ack_sent: u64,
    pub snd_wl1: u64,
    pub snd_wl2: u64,
    pub congestion: Congestion,
    pub state: State,
    pub passive: bool,
    pub scaling: bool,
    pub timestamps_active: bool,
    pub sack_peer: bool,
    /// The peer has sent a SACK option on this connection (`Tcb.sackReported`).
    pub sack_reported: bool,
    /// One modular block, left edge and length, that holds every SACK block
    /// the peer has sent on this connection, or none before the first; a
    /// length of `CYCLE` holds every block. A block not within it is new
    /// SACK information (`TcpProtoSpec.newSackInfo`).
    pub sack_cover: Option<(u32, u64)>,
    /// The segment under way carried new SACK information.
    pub sack_new: bool,
    pub ecn_active: bool,
    pub peer_fin: bool,
    pub end_sent: bool,
    pub close_queued: bool,
    pub syn_retransmitted: bool,
    /// How many segments with SYN the peer has sent this incarnation, up to
    /// two: with two, its SYN or our SYN-ACK was lost (RFC 5681 section
    /// 3.1, `TcpProtoSpec.synLost`).
    pub peer_syns: u64,
    pub send_scale: u8,
    pub receive_scale: u8,
    pub iss: u64,
    pub max_window: u64,
    pub peer_mss: Option<u16>,
    pub snd_up: Option<u64>,
    pub rcv_up: Option<u64>,
    pub held_fin: Option<u64>,
    pub fin_seq: Option<u64>,
    pub delivered: u64,
    pub last_sent_at: u64,
    pub user_deadline: Option<u64>,
    pub timers: TimerTable<TIMERS>,
    pub probe_interval: u64,
    pub unacked_bytes: u64,
    pub unacked_segments: u64,
    pub timing: Option<Timed>,
    pub challenge_start: u64,
    pub challenge_count: u64,
    pub rtt: Estimator,
    pub rtt_config: TcpConfig,
    pub ceiling: Option<u64>,
    pub ts_recent: Option<(u32, u64)>,
    pub last_peer_timestamp: Option<u32>,
    pub ts_last_sent: u32,
    pub ts_clock_start: i128,
    pub echo_ce: bool,
    pub cwr_pending: bool,
    pub congestion_end: u64,
    pub ecn_blocked_until: Option<u64>,
    pub sack_trigger: Option<u64>,
    pub sack_history: [(u64, u64); 4],
    pub sack_history_len: usize,
    pub keep_probes: u64,
    pub last_received: u64,
    pub quiet_until: Option<u64>,
    pub source_route: Option<Route>,
    // Settings (`TcpSpec.ValidConfig`), and the ones commands change.
    pub nagle: bool,
    pub keep_alive: bool,
    pub report_errors: bool,
    pub report_delivery: bool,
    pub route_from_user: bool,
    /// The local address the OPEN named, IP selected or the peer's
    /// segments were addressed to (RFC 9293 section 3.9.1.1, MUST-45).
    pub local_address: Option<Address>,
    /// The remote address the OPEN named or the peer's segments came from,
    /// the destination of the connection's segments (RFC 9293 section
    /// 3.9.1.1).
    pub remote_address: Option<Address>,
    /// The local and remote ports of the connection's socket pair (RFC
    /// 9293 section 3.9.1.1): the OPEN's, or those of the segment a
    /// connection in LISTEN took.
    pub local_port: u16,
    pub remote_port: u16,
    /// An active OPEN named no local address and IP has selected none:
    /// the first SYN waits for IP's selection (RFC 9293 section 3.9.1.1,
    /// MUST-44).
    pub source_wait: bool,
    pub byte_counting: bool,
    pub ipv6: bool,
    pub scale_enabled: bool,
    pub timestamps_enabled: bool,
    pub ecn_enabled: bool,
    pub sack_enabled: bool,
    pub ack_mitigation: bool,
    pub diffserv: u8,
    pub ttl: u8,
    pub offered_scale: u8,
    pub override_timeout: u64,
    pub r1: u64,
    pub r2: Option<Threshold>,
    pub r2_syn: Option<Threshold>,
    pub challenge_limit: u64,
    pub challenge_interval: u64,
    pub send_capacity: u64,
    pub receive_capacity: u64,
    pub local_mss: u64,
    pub mms_r: u64,
    pub send_fraction: (u64, u64),
    pub receive_fraction: (u64, u64),
    pub timer_slack: u64,
    pub initial_rto: u64,
    pub path_mtu: u64,
    /// An input of Eff.snd.MSS (`effective_mss`: the peer's MSS, the
    /// family, the path MTU, the route's IP options, the Timestamps
    /// option) changed since `congestion.mss` was last worked out from
    /// them: the next segment works it out again (`update_path`).
    pub path_stale: bool,
    pub ts_offset: u32,
    /// RFC 6528 section 3: `F()` of the connection's socket pair.
    pub iss_offset: u32,
    pub keep_idle: u64,
    pub keep_interval: u64,
    pub keep_limit: u64,
}

impl Tcb {
    /// The deadline in timer row `row`.
    pub fn deadline(&self, row: usize) -> Option<u64> {
        match self.timers.deadline(row) {
            Some(time) => Some(time.0),
            None => None,
        }
    }

    /// Sets or clears the deadline in timer row `row`. The table has a row
    /// for each timer, so arming never fails.
    #[inline(always)]
    pub fn set_deadline(&mut self, row: usize, deadline: Option<u64>) {
        let current = self.deadline(row);
        match deadline {
            None => {
                if current.is_some() {
                    self.timers.cancel(row);
                }
            }
            Some(at) => {
                let same = match current {
                    Some(old) => old == at,
                    None => false,
                };
                if !same {
                    let _ = self.timers.arm(row, fictionet_core::Time(at));
                }
            }
        }
    }

    /// RFC 6298: the current retransmission timeout.
    pub fn rto(&self) -> u64 {
        let rto = self.rtt.rto();
        if rto > (FAR as u128) { FAR } else { rto as u64 }
    }

    /// RFC 7323 section 2.4 rule 1 (`TcpSpec.honoredWindow`).
    pub fn honored_window(&self) -> u64 {
        max64(self.rcv_window, sub0(self.max_rcv_right, self.rcv_next))
    }

    /// RFC 7323 section 2.3 (`TcpSpec.advertised`).
    pub fn advertised(&self) -> u64 {
        min64(65535, self.rcv_window >> self.receive_scale)
    }

    /// RFC 7323 section 2.3 (`TcpSpec.windowCap`).
    pub fn window_cap(&self) -> u64 {
        65535u64 << self.receive_scale
    }

    /// RFC 7323 sections 4.1 and 5.4 (`TcpSpec.timestamp`): the low 32 bits
    /// of the clock plus the offset, taken from the clock's own low 32 bits
    /// so the sum cannot overflow at any time.
    pub fn timestamp(&self) -> u32 {
        wire((self.now & 0xffff_ffff) + self.ts_offset as u64)
    }

    /// RFC 7323 sections 5.2 and 5.5 (`TcpSpec.recentValid`).
    pub fn recent_valid(&self) -> bool {
        match self.ts_recent {
            Some((_, at)) => sub0(self.now, at) <= 24 * 24 * 60 * 60 * 1000,
            None => false,
        }
    }

    /// RFC 9293 section 3.10.7.4 (`TcpSpec.freshWindow`).
    pub fn fresh_window(&self, seq: u64, ack: u64) -> bool {
        if self.snd_wl1 < seq {
            return true;
        }
        (self.snd_wl1 == seq) & (self.snd_wl2 <= ack)
    }

    /// RFC 3168 section 6.1: the ECE bit of an outgoing segment
    /// (`TcpSpec.decorateFlags`). A SYN offers ECN, a SYN-ACK accepts it,
    /// and any other segment echoes a CE mark while ECN is in use.
    pub fn ece_bit(&self, syn: bool, rst: bool, ack: bool) -> bool {
        if syn {
            if ack {
                self.ecn_active
            } else {
                self.ecn_enabled
            }
        } else {
            !rst & self.ecn_active & self.echo_ce
        }
    }

    /// RFC 9293 section 3.8.5 (`TcpSpec.urgentField`).
    pub fn urgent_field(&self, start: u64) -> Option<u64> {
        match self.snd_up {
            Some(up) => {
                if start < up {
                    Some(min64(65535, up - start))
                } else {
                    None
                }
            }
            None => None,
        }
    }

    /// RFC 9293 section 3.8.5 (`TcpSpec.urgentField` at `TcpSpec.liftSeq
    /// SND.NXT s`): the urgent field of a segment that starts at wire
    /// position `s`, for every SND.NXT. A start lifted below 0 (an ACK before
    /// the first SYN, at SND.NXT 0) comes before every urgent pointer.
    pub fn urgent_at(&self, s: u32) -> Option<u64> {
        match self.snd_up {
            Some(up) => {
                let start = lift_signed(self.snd_next, s);
                let up = up as i128;
                if start < up {
                    let gap = up - start;
                    Some(if gap < 65535 { gap as u64 } else { 65535 })
                } else {
                    None
                }
            }
            None => None,
        }
    }

    /// RFC 9293 sections 3.10.2 and 3.10.4 (`TcpSpec.sending`).
    pub fn sending(&self) -> bool {
        match self.state {
            State::Established | State::CloseWait => true,
            State::FinWaitOne | State::LastAck | State::Closing => self.fin_seq.is_none(),
            _ => false,
        }
    }

    /// RFC 6298 section 5 (`TcpSpec.live`).
    pub fn live(&self) -> bool {
        holds_sequence(self.state) & (self.snd_una < self.snd_next)
    }

    /// RFC 9293 section 3.8.6.2.1: the usable right edge, from the send
    /// window and cwnd plus limited transmit. The allowance saturates: past
    /// a word it is above any SND.WND, so the minimum is SND.WND either way.
    pub fn usable_right(&self) -> u64 {
        let allowance = self
            .congestion
            .cwnd
            .saturating_add(limited_transmit(&self.congestion));
        self.snd_una + min64(self.snd_window, allowance)
    }

    /// RFC 9293 section 3.10.8 (`TcpSpec.advance`).
    pub fn advance(&mut self, time: u64) {
        self.now = max64(self.now, time);
    }

    /// Whether a position or a counter has come within a `CYCLE` of
    /// `HORIZON`, or `probe_interval` within a factor of two: the event
    /// that brought it there is followed by the connection's abort, which
    /// leaves a fresh closed TCB (`TcpSpec.Engine.Spent`,
    /// `TcpConnection::abort_spent`).
    ///
    /// The margin is room for the event that crosses the limit: one event
    /// moves a position or counter by less than a `CYCLE` and at most
    /// doubles `probe_interval`, and every event is followed by this test.
    /// The clock is not here: it is no position or counter, and every
    /// deadline computed from it stops at `FAR`.
    pub fn spent(&self) -> bool {
        let near = HORIZON - CYCLE;
        (self.snd_next >= near)
            | (self.rcv_next >= near)
            | (self.delivered >= near)
            | (self.congestion.cwnd >= near)
            | (self.congestion.duplicate_acks >= near)
            | (self.congestion.bytes_acked >= near)
            | (self.congestion.ssthresh >= near)
            | (self.congestion.limited_sent >= near)
            | (self.probe_interval >= HORIZON / 2)
    }
}

/// RFC 9293 section 3.8.6.3: a delayed-ACK time, in milliseconds, under
/// half a second even when its timer fires `slack` late (MUST-40), and not
/// zero; `None`, every ACK at once, is allowed.
pub fn ack_delay_allowed(delay: Option<u64>, slack: u64) -> bool {
    match delay {
        Some(d) => (d != 0) & (d < sub0(500, slack)),
        None => true,
    }
}
