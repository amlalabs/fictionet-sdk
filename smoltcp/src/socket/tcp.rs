use alloc::{vec, vec::Vec};
use core::fmt::Display;
use core::ops::ControlFlow;

use core::fmt;

use crate::iface::Context;
use crate::socket::PollAt;
use crate::storage::{Assembler, RingBuffer};
use crate::time::{Duration, Instant};
use crate::wire::{
    IpAddress, IpEndpoint, IpListenEndpoint, IpProtocol, IpRepr, TCP_HEADER_LEN,
    TCP_OPTIONS_MAX_LEN, TcpControl, TcpOption, TcpOptions, TcpRepr, TcpSeqNumber,
    TcpTimestampGenerator, TcpTimestampRepr,
};

mod reno;
#[cfg(test)]
mod tests;

/// Error returned by [`Socket::listen`]
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum ListenError {
    /// The socket is open and not already listening on this endpoint.
    InvalidState,
}

impl Display for ListenError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidState => write!(f, "invalid state"),
        }
    }
}

impl core::error::Error for ListenError {}

/// Error returned by [`Socket::connect`]
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum ConnectError {
    /// The socket is open, or, for [`Socket::with_options`], has segment
    /// options set.
    InvalidState,
    /// An endpoint's address is unspecified, or the two addresses are of
    /// different IP versions.
    Unaddressable,
}

impl Display for ConnectError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidState => write!(f, "invalid state"),
            Self::Unaddressable => write!(f, "unaddressable destination"),
        }
    }
}

impl core::error::Error for ConnectError {}

/// Error returned by [`Socket::send_slice`]
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum SendError {
    /// The connection is not established, or its transmit half is closed.
    InvalidState,
}

impl Display for SendError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidState => write!(f, "invalid state"),
        }
    }
}

impl core::error::Error for SendError {}

/// Error returned by [`Socket::recv`]
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum RecvError {
    /// The connection is not established and nothing is left to read.
    InvalidState,
    /// The peer closed its half with a FIN and every byte before it was read.
    Finished,
}

impl Display for RecvError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidState => write!(f, "invalid state"),
            Self::Finished => write!(f, "operation finished"),
        }
    }
}

impl core::error::Error for RecvError {}

/// Error returned by [`Socket::set_syn_options`], [`encode_options`] and
/// [`encode_options_within`].
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum SynOptionsError {
    /// They take more bytes than there is room for: [`SYN_OPTIONS_ROOM`]
    /// for a SYN.
    TooLong,
    /// One would not read back as itself: End of Option List, an unknown
    /// kind 0 or 1, or the bytes of a known option written as unknown.
    Unreadable,
}

impl Display for SynOptionsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::TooLong => write!(f, "options do not fit in a SYN"),
            Self::Unreadable => write!(f, "an option would not read back as written"),
        }
    }
}

impl core::error::Error for SynOptionsError {}

/// Encodes options for a SYN, SYN-ACK or RST, checking that they fit in
/// [`SYN_OPTIONS_ROOM`] and read back as themselves: whole options, with
/// no End of Option List and no padding.
///
/// # Errors
///
/// [`SynOptionsError::TooLong`] if they take more than
/// [`SYN_OPTIONS_ROOM`] bytes, and [`SynOptionsError::Unreadable`] if one
/// would not read back as written.
pub fn encode_options(options: &[TcpOption<'_>]) -> Result<Vec<u8>, SynOptionsError> {
    encode_options_within(options, SYN_OPTIONS_ROOM)
}

/// Encodes options as [`encode_options`] does, checking that they fit in
/// `room` bytes, such as [`SEGMENT_OPTIONS_ROOM`].
///
/// # Errors
///
/// [`SynOptionsError::TooLong`] if they take more than `room` bytes, or
/// more than 40, and [`SynOptionsError::Unreadable`] if one would not read
/// back as written.
pub fn encode_options_within(
    options: &[TcpOption<'_>],
    room: usize,
) -> Result<Vec<u8>, SynOptionsError> {
    let len = options
        .iter()
        .try_fold(0usize, |len, option| len.checked_add(option.buffer_len()))
        .ok_or(SynOptionsError::TooLong)?;
    if len > room.min(TCP_OPTIONS_MAX_LEN) {
        return Err(SynOptionsError::TooLong);
    }
    let mut encoded = vec![0; len];
    let mut rest = &mut encoded[..];
    for option in options {
        rest = option.emit(rest);
    }
    if !TcpOptions::new(&encoded)
        .map(Result::ok)
        .eq(options.iter().map(|&o| Some(o)))
    {
        return Err(SynOptionsError::Unreadable);
    }
    Ok(encoded)
}

/// The option bytes a SYN or SYN-ACK always has room for beside the
/// socket's own.
///
/// Maximum Segment Size (4), SACK-Permitted with Timestamps (12) and
/// Window Scale after a No-Operation (4) leave 20 of the 40.
pub const SYN_OPTIONS_ROOM: usize = TCP_OPTIONS_MAX_LEN - 20;

/// A TCP socket ring buffer.
pub type SocketBuffer<'a> = RingBuffer<'a>;

/// The state of a TCP socket, according to [RFC 793].
///
/// [RFC 793]: https://tools.ietf.org/html/rfc793
#[derive(Debug, PartialEq, Eq, Clone, Copy, Hash)]
pub enum State {
    /// No connection.
    Closed,
    /// Waiting for a SYN.
    Listen,
    /// Sent a SYN, waiting for the SYN-ACK.
    SynSent,
    /// Received a SYN and answered it, waiting for the ACK.
    SynReceived,
    /// The handshake is done: data flows both ways.
    Established,
    /// Closed the transmit half, waiting for the FIN to be acknowledged.
    FinWait1,
    /// The FIN was acknowledged, waiting for the peer's FIN.
    FinWait2,
    /// The peer sent its FIN, the transmit half is still open.
    CloseWait,
    /// Both sides sent a FIN at once, waiting for ours to be acknowledged.
    Closing,
    /// Closed after the peer's FIN, waiting for our FIN to be acknowledged.
    LastAck,
    /// Both FINs acknowledged, waiting out stray segments before closing.
    TimeWait,
}

/// RFC 6298: (2.1) Until a round-trip time (RTT) measurement has been made for a
/// segment sent between the sender and receiver, the sender SHOULD
/// set RTO <- 1 second,
const RTTE_INITIAL_RTO: u32 = 1000;

const RTTE_MIN_MARGIN: u32 = 5;

const RTTE_K: u32 = 4;

const RTTE_MIN_RTO: u32 = 1000;

const RTTE_MAX_RTO: u32 = 60_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct RttEstimator {
    have_measurement: bool,
    srtt: u32,
    rttvar: u32,
    rto: u32,
    timestamp: Option<(Instant, TcpSeqNumber)>,
    max_seq_sent: Option<TcpSeqNumber>,
    rto_count: u8,
}

impl Default for RttEstimator {
    fn default() -> Self {
        Self {
            have_measurement: false,
            srtt: 0,   // ignored, will be overwritten on first measurement.
            rttvar: 0, // ignored, will be overwritten on first measurement.
            rto: RTTE_INITIAL_RTO,
            timestamp: None,
            max_seq_sent: None,
            rto_count: 0,
        }
    }
}

impl RttEstimator {
    /// The estimator with the send time of its timed segment relative to
    /// `now`, or `None` if that does not fit.
    fn relative_to(&self, now: Instant) -> Option<Self> {
        Some(Self {
            timestamp: match self.timestamp {
                None => None,
                Some((at, seq)) => Some((relative_to(at, now)?, seq)),
            },
            ..*self
        })
    }

    fn retransmission_timeout(&self) -> Duration {
        Duration::from_micros(u64::from(self.rto) * 1000)
    }

    fn sample(&mut self, new_rtt: u32) {
        if self.have_measurement {
            let diff = u64::from(self.srtt.abs_diff(new_rtt));
            // Each is a weighted mean of two u32 values, so it fits a u32.
            self.rttvar =
                u32::try_from((u64::from(self.rttvar) * 3 + diff).div_ceil(4)).unwrap_or(u32::MAX);
            self.srtt = u32::try_from((u64::from(self.srtt) * 7 + u64::from(new_rtt)).div_ceil(8))
                .unwrap_or(u32::MAX);
        } else {
            self.have_measurement = true;
            self.srtt = new_rtt;
            self.rttvar = new_rtt / 2;
        }

        let margin = u64::from(RTTE_MIN_MARGIN).max(u64::from(self.rttvar) * u64::from(RTTE_K));
        self.rto = u32::try_from(u64::from(self.srtt) + margin)
            .unwrap_or(u32::MAX)
            .clamp(RTTE_MIN_RTO, RTTE_MAX_RTO);

        self.rto_count = 0;
    }

    fn on_send(&mut self, timestamp: Instant, seq: TcpSeqNumber) {
        if self
            .max_seq_sent
            .is_none_or(|max_seq_sent| seq > max_seq_sent)
        {
            self.max_seq_sent = Some(seq);
            if self.timestamp.is_none() {
                self.timestamp = Some((timestamp, seq));
            }
        }
    }

    fn on_ack(&mut self, timestamp: Instant, seq: TcpSeqNumber) {
        if let Some((sent_timestamp, sent_seq)) = self.timestamp
            && seq >= sent_seq
        {
            if let Some(elapsed) = timestamp.checked_duration_since(sent_timestamp) {
                self.sample(u32::try_from(elapsed.total_millis()).unwrap_or(u32::MAX));
            }
            self.timestamp = None;
        }
    }

    fn on_rto(&mut self) {
        self.rto = (self.rto * 2).min(RTTE_MAX_RTO);

        self.rto_count += 1;
        if self.rto_count >= 3 {
            self.rto_count = 0;
            self.have_measurement = false;
        }
    }

    const fn on_retransmit(&mut self) {
        self.timestamp = None;
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Timer {
    Idle {
        keep_alive_at: Option<Instant>,
    },
    Retransmit {
        expires_at: Option<Instant>,
    },
    FastRetransmit,
    ZeroWindowProbe {
        expires_at: Option<Instant>,
        delay: Duration,
    },
    Close {
        expires_at: Option<Instant>,
    },
}

const ACK_DELAY_DEFAULT: Duration = Duration::from_micros(10_000);

impl Timer {
    const fn new() -> Self {
        Self::Idle {
            keep_alive_at: None,
        }
    }

    fn should_keep_alive(&self, timestamp: Instant) -> bool {
        match *self {
            Self::Idle {
                keep_alive_at: Some(keep_alive_at),
            } if timestamp >= keep_alive_at => true,
            _ => false,
        }
    }

    fn should_retransmit(&self, timestamp: Instant) -> bool {
        match *self {
            Self::Retransmit {
                expires_at: Some(expires_at),
            } if timestamp >= expires_at => true,
            Self::FastRetransmit => true,
            _ => false,
        }
    }

    fn should_close(&self, timestamp: Instant) -> bool {
        match *self {
            Self::Close {
                expires_at: Some(expires_at),
            } if timestamp >= expires_at => true,
            _ => false,
        }
    }

    fn should_zero_window_probe(&self, timestamp: Instant) -> bool {
        match *self {
            Self::ZeroWindowProbe {
                expires_at: Some(expires_at),
                ..
            } if timestamp >= expires_at => true,
            _ => false,
        }
    }

    fn poll_at(&self) -> PollAt {
        match *self {
            Self::Idle { keep_alive_at: at }
            | Self::ZeroWindowProbe { expires_at: at, .. }
            | Self::Retransmit { expires_at: at }
            | Self::Close { expires_at: at } => at.map_or(PollAt::Ingress, PollAt::Time),
            Self::FastRetransmit => PollAt::Now,
        }
    }

    fn set_for_idle(&mut self, timestamp: Instant, interval: Option<Duration>) {
        *self = Self::Idle {
            keep_alive_at: interval.and_then(|interval| timestamp.checked_add(interval)),
        }
    }

    const fn set_keep_alive(&mut self) {
        if let Self::Idle { keep_alive_at } = self
            && keep_alive_at.is_none()
        {
            *keep_alive_at = Some(Instant::ZERO);
        }
    }

    fn rewind_keep_alive(&mut self, timestamp: Instant, interval: Option<Duration>) {
        if let Self::Idle { keep_alive_at } = self {
            *keep_alive_at = interval.and_then(|interval| timestamp.checked_add(interval));
        }
    }

    fn set_for_retransmit(&mut self, timestamp: Instant, delay: Duration) {
        match *self {
            Self::Idle { .. }
            | Self::FastRetransmit
            | Self::Retransmit { .. }
            | Self::ZeroWindowProbe { .. } => {
                *self = Self::Retransmit {
                    expires_at: timestamp.checked_add(delay),
                }
            }
            Self::Close { .. } => (),
        }
    }

    const fn set_for_fast_retransmit(&mut self) {
        *self = Self::FastRetransmit;
    }

    fn set_for_close(&mut self, timestamp: Instant, delay: Duration) {
        *self = Self::Close {
            expires_at: timestamp.checked_add(delay),
        }
    }

    fn set_for_zero_window_probe(&mut self, timestamp: Instant, delay: Duration) {
        *self = Self::ZeroWindowProbe {
            expires_at: timestamp.checked_add(delay),
            delay,
        }
    }

    fn rewind_zero_window_probe(&mut self, timestamp: Instant) {
        if let Self::ZeroWindowProbe { mut delay, .. } = *self {
            let limit = Duration::from_micros(u64::from(RTTE_MAX_RTO) * 1000);
            delay = delay.checked_mul(2).unwrap_or(limit).min(limit);
            *self = Self::ZeroWindowProbe {
                expires_at: timestamp.checked_add(delay),
                delay,
            }
        }
    }

    const fn is_idle(&self) -> bool {
        matches!(self, Self::Idle { .. })
    }

    const fn is_zero_window_probe(&self) -> bool {
        matches!(self, Self::ZeroWindowProbe { .. })
    }

    const fn is_retransmit(&self) -> bool {
        matches!(self, Self::Retransmit { .. } | Self::FastRetransmit)
    }

    /// The timer with its deadline relative to `now`, or `None` if that
    /// does not fit.
    fn relative_to(self, now: Instant) -> Option<Self> {
        Some(match self {
            Self::Idle { keep_alive_at } => Self::Idle {
                keep_alive_at: deadline_relative_to(keep_alive_at, now).ok()?,
            },
            Self::Retransmit { expires_at } => Self::Retransmit {
                expires_at: deadline_relative_to(expires_at, now).ok()?,
            },
            Self::FastRetransmit => Self::FastRetransmit,
            Self::ZeroWindowProbe { expires_at, delay } => Self::ZeroWindowProbe {
                expires_at: deadline_relative_to(expires_at, now).ok()?,
                delay,
            },
            Self::Close { expires_at } => Self::Close {
                expires_at: deadline_relative_to(expires_at, now).ok()?,
            },
        })
    }
}

#[derive(Debug, PartialEq, Eq, Clone, Copy, Hash)]
enum AckDelayTimer {
    Idle,
    Waiting(Option<Instant>),
    Immediate,
}

impl AckDelayTimer {
    /// The timer with its deadline relative to `now`, or `None` if that
    /// does not fit.
    fn relative_to(self, now: Instant) -> Option<Self> {
        Some(match self {
            Self::Waiting(at) => Self::Waiting(deadline_relative_to(at, now).ok()?),
            other => other,
        })
    }
}

#[derive(Debug, Copy, Clone, Eq, PartialEq, Hash)]
struct Tuple {
    local: IpEndpoint,
    remote: IpEndpoint,
}

/// A step of [`Socket::process`]: go on with a value, or stop and answer
/// the segment with this reply, if any.
type Step<T> = ControlFlow<Option<(IpRepr, TcpRepr<'static>)>, T>;

/// The text of an incoming segment that the socket takes: the part inside
/// the receive window.
struct Text<'p> {
    /// The bytes inside the window.
    payload: &'p [u8],
    /// Where they start, counted from the start of the window.
    offset: usize,
    /// The segment sent text into a closed window, such as a zero-window
    /// probe's. The text is dropped and the segment is answered with an ACK.
    dropped_probe: bool,
}

/// What an incoming segment's acknowledgment number acknowledges.
struct Acked {
    /// Bytes of the transmit buffer, not counting a SYN or FIN.
    len: usize,
    /// Whether it acknowledges our FIN.
    fin: bool,
    /// Whether it reaches the next sequence number to send.
    all: bool,
}

/// A socket that has a segment to send, as [`Socket::dispatch`] finds it.
struct Due {
    tuple: Tuple,
    /// The retransmission timer had expired.
    retrying: bool,
    /// The next sequence number to send before the timers ran.
    previous_frontier: TcpSeqNumber,
}

/// Which bytes of the transmit buffer a segment sends.
struct TextToSend {
    /// The first byte, counted from the start of the buffer.
    offset: usize,
    /// How many, at most.
    size: usize,
    /// They are a zero-window probe's.
    zero_window_probe: bool,
}

/// What [`Socket::dispatch`] remembers of a segment the emitter took.
struct Sent {
    seq_number: TcpSeqNumber,
    segment_len: usize,
    ack_number: Option<TcpSeqNumber>,
    window_len: u16,
    is_zero_window_probe: bool,
    is_keep_alive: bool,
}

/// Writes into `extra` the options `options` add to `segment`, or, with no
/// segment, to a RST the socket sends with none of its own. Options that
/// overflow their room are dropped.
fn write_segment_extra<O: SegmentOptions>(
    options: &mut O,
    segment: Option<&Outgoing<'_>>,
    extra: &mut Vec<u8>,
) {
    extra.clear();
    let room = if let Some(segment) = segment {
        options.sent(segment, extra);
        options.room().min(SEGMENT_OPTIONS_ROOM)
    } else {
        options.reset(extra);
        TCP_OPTIONS_MAX_LEN
    };
    if extra.len() > room {
        extra.clear();
    }
}

/// A Transmission Control Protocol socket.
///
/// A TCP socket may passively listen for connections or actively connect to another endpoint.
/// Note that, for listening sockets, there is no "backlog"; to be able to simultaneously
/// accept several connections, as many sockets must be allocated, or any new connection
/// attempts will be reset.
#[derive(Clone, Debug)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "each flag records a separate fact of the connection (FIN seen, peer SACK, \
              Nagle, timestamps, a pending fast retransmit), so no enum of states covers them"
)]
pub struct Socket<'a, O = NoSegments> {
    state: State,
    timer: Timer,
    rtte: RttEstimator,
    assembler: Assembler,
    rx_buffer: SocketBuffer<'a>,
    rx_fin_received: bool,
    tx_buffer: SocketBuffer<'a>,
    /// Interval after which, if no inbound packets are received, the connection is aborted.
    timeout: Option<Duration>,
    /// Interval at which keep-alive packets will be sent.
    keep_alive: Option<Duration>,
    /// The time-to-live (IPv4) or hop limit (IPv6) value used in outgoing packets.
    hop_limit: Option<u8>,
    /// The MSS its SYN or SYN-ACK advertises.
    syn_mss: SynMss,
    /// The MSS the peer's SYN advertised, if it had the option.
    remote_syn_mss: Option<u16>,
    /// Address passed to `listen()`. Listen address is set when `listen()` is called and
    /// used every time the socket is reset back to the LISTEN state.
    listen_endpoint: Option<IpListenEndpoint>,
    /// Current 4-tuple (local and remote endpoints).
    tuple: Option<Tuple>,
    /// The sequence number corresponding to the beginning of the transmit buffer.
    /// I.e. an `ACK(local_seq_no+n)` packet removes n bytes from the transmit buffer.
    local_seq_no: TcpSeqNumber,
    /// The sequence number corresponding to the beginning of the receive buffer.
    /// I.e. userspace reading n bytes adds n to `remote_seq_no`.
    remote_seq_no: TcpSeqNumber,
    /// The next sequence number to transmit or retransmit.
    remote_last_seq: TcpSeqNumber,
    /// The highest sequence number sent, including probes and control flags.
    local_seq_max: TcpSeqNumber,
    /// The last acknowledgement number sent.
    /// I.e. in an idle socket, `remote_seq_no+rx_buffer.len()`.
    remote_last_ack: Option<TcpSeqNumber>,
    /// The last window length sent.
    remote_last_win: u16,
    /// The furthest receive window edge.
    remote_win_end: Option<TcpSeqNumber>,
    /// The sending window scaling factor advertised to remotes which support RFC 1323.
    /// It is zero if the window <= 64KiB and/or the remote does not support it.
    remote_win_shift: u8,
    /// The remote window size, relative to `local_seq_no`
    /// I.e. we're allowed to send octets until `local_seq_no+remote_win_len`
    remote_win_len: usize,
    /// The receive window scaling factor for remotes which support RFC 1323, None if unsupported.
    remote_win_scale: Option<u8>,
    /// Whether or not the remote supports selective ACK as described in RFC 2018.
    remote_has_sack: bool,
    /// The maximum number of data octets that the remote side may receive.
    remote_mss: usize,
    /// The timestamp of the last packet received.
    remote_last_ts: Option<Instant>,
    /// The sequence number of the last packet received, used for sACK
    local_rx_last_seq: Option<TcpSeqNumber>,
    /// The ACK number of the last packet received.
    local_rx_last_ack: Option<TcpSeqNumber>,
    /// The number of packets received directly after
    /// each other which have the same ACK number.
    local_rx_dup_acks: u8,
    /// If a fast retransmit needs to occur
    pending_fast_retransmit: bool,
    /// Whether `close` left SYN-RECEIVED before the remote acknowledged our
    /// SYN. Until it does, the SYN still holds its sequence number in
    /// FIN-WAIT-1 or CLOSING, and the FIN waits behind it.
    closed_before_syn_ack: bool,

    /// Duration for Delayed ACK. If None no ACKs will be delayed.
    ack_delay: Option<Duration>,
    /// Delayed ack timer. If set, packets containing exclusively
    /// ACK or window updates (ie, no data) won't be sent until expiry.
    ack_delay_timer: AckDelayTimer,

    /// Used for rate-limiting: No more challenge ACKs will be sent until this instant.
    challenge_ack_timer: Instant,

    /// Nagle's Algorithm enabled.
    nagle: bool,

    /// The congestion control algorithm.
    congestion_controller: reno::Reno,

    /// Configured timestamp clock, retained when a peer declines timestamps.
    tsval_generator: Option<TcpTimestampGenerator>,
    /// Whether negotiation permits using the configured clock.
    timestamps_enabled: bool,
    timestamp_offset: u32,
    /// Private identification counter, when configured by the endpoint.
    ipv4_identification: Option<u16>,
    settings: Settings,

    /// 0 if not seen or timestamp not enabled
    last_remote_tsval: u32,

    /// Options added to this connection's SYN or SYN-ACK, encoded: see
    /// [`Socket::set_syn_options`].
    syn_options: Vec<u8>,
    syn_ipv4_options: crate::wire::Ipv4OptionBytes,
    syn_ipv4_destination: Option<core::net::Ipv4Addr>,

    /// What adds options to this connection's other segments: see
    /// [`Socket::set_segment_options`].
    segment_options: Option<O>,
    /// The options it gave the segment being sent.
    segment_extra: Vec<u8>,
    /// It asked for an ACK, which the next segment sent carries.
    ack_asked: bool,
    /// The options of the RST it asked for, encoded. `None` when the
    /// connection was aborted without any: the RST then carries what
    /// [`SegmentOptions::reset`] gives.
    rst_options: Option<Vec<u8>>,
}

/// Socket state for exploration without callbacks or an absolute timestamp clock.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "it holds the socket's own separate connection flags, one field for each"
)]
pub struct SocketState {
    state: State,
    timer: Timer,
    rtte: RttEstimator,
    assembler: Assembler,
    rx_buffer: (usize, usize, Vec<u8>),
    rx_fin_received: bool,
    tx_buffer: (usize, usize, Vec<u8>),
    timeout: Option<Duration>,
    keep_alive: Option<Duration>,
    hop_limit: Option<u8>,
    syn_mss: SynMss,
    remote_syn_mss: Option<u16>,
    listen_endpoint: Option<IpListenEndpoint>,
    tuple: Option<Tuple>,
    local_seq_no: TcpSeqNumber,
    remote_seq_no: TcpSeqNumber,
    remote_last_seq: TcpSeqNumber,
    local_seq_max: TcpSeqNumber,
    remote_last_ack: Option<TcpSeqNumber>,
    remote_last_win: u16,
    remote_win_end: Option<TcpSeqNumber>,
    remote_win_shift: u8,
    remote_win_len: usize,
    remote_win_scale: Option<u8>,
    remote_has_sack: bool,
    remote_mss: usize,
    remote_last_ts: Option<Instant>,
    local_rx_last_seq: Option<TcpSeqNumber>,
    local_rx_last_ack: Option<TcpSeqNumber>,
    local_rx_dup_acks: u8,
    pending_fast_retransmit: bool,
    closed_before_syn_ack: bool,
    ack_delay: Option<Duration>,
    ack_delay_timer: AckDelayTimer,
    challenge_ack_timer: Instant,
    nagle: bool,
    congestion_controller: reno::Reno,
    timestamps_enabled: bool,
    timestamp_offset: u32,
    ipv4_identification: Option<u16>,
    settings: Settings,
    last_remote_tsval: u32,
    syn_options: Vec<u8>,
    syn_ipv4_options: crate::wire::Ipv4OptionBytes,
    syn_ipv4_destination: Option<core::net::Ipv4Addr>,
    segment_extra: Vec<u8>,
    ack_asked: bool,
    rst_options: Option<Vec<u8>>,
}

impl<O: SegmentOptions> Socket<'_, O> {
    /// The endpoint the socket listens on, kept from [`listen`](Self::listen)
    /// until the socket is reset.
    pub const fn listener_endpoint(&self) -> Option<IpListenEndpoint> {
        self.listen_endpoint
    }

    /// When the socket's timer next fires: keep-alive, retransmission,
    /// zero-window probe or close. `None` if it is not set.
    pub const fn timer_at(&self) -> Option<Instant> {
        match self.timer {
            Timer::Idle { keep_alive_at } => keep_alive_at,
            Timer::Retransmit { expires_at }
            | Timer::ZeroWindowProbe { expires_at, .. }
            | Timer::Close { expires_at } => expires_at,
            Timer::FastRetransmit => None,
        }
    }

    /// Reads the state without external callback identity, its instants
    /// made relative to `now`. `None` if the socket has a timestamp
    /// generator or segment options, or an instant does not fit.
    pub fn explore_state(&self, now: Instant) -> Option<SocketState> {
        if self.tsval_generator.is_some() || self.segment_options.is_some() {
            return None;
        }
        Some(SocketState {
            state: self.state,
            timer: self.timer.relative_to(now)?,
            rtte: self.rtte.relative_to(now)?,
            assembler: self.assembler.clone(),
            rx_buffer: self.rx_buffer.state(),
            rx_fin_received: self.rx_fin_received,
            tx_buffer: self.tx_buffer.state(),
            timeout: self.timeout,
            keep_alive: self.keep_alive,
            hop_limit: self.hop_limit,
            syn_mss: self.syn_mss,
            remote_syn_mss: self.remote_syn_mss,
            listen_endpoint: self.listen_endpoint,
            tuple: self.tuple,
            local_seq_no: self.local_seq_no,
            remote_seq_no: self.remote_seq_no,
            remote_last_seq: self.remote_last_seq,
            local_seq_max: self.local_seq_max,
            remote_last_ack: self.remote_last_ack,
            remote_last_win: self.remote_last_win,
            remote_win_end: self.remote_win_end,
            remote_win_shift: self.remote_win_shift,
            remote_win_len: self.remote_win_len,
            remote_win_scale: self.remote_win_scale,
            remote_has_sack: self.remote_has_sack,
            remote_mss: self.remote_mss,
            remote_last_ts: self.relative_remote_last_ts(now).ok()?,
            local_rx_last_seq: self.local_rx_last_seq,
            local_rx_last_ack: self.local_rx_last_ack,
            local_rx_dup_acks: self.local_rx_dup_acks,
            pending_fast_retransmit: self.pending_fast_retransmit,
            closed_before_syn_ack: self.closed_before_syn_ack,
            ack_delay: self.ack_delay,
            ack_delay_timer: self.ack_delay_timer.relative_to(now)?,
            challenge_ack_timer: relative_to(self.challenge_ack_timer.max(now), now)?,
            nagle: self.nagle,
            congestion_controller: self.congestion_controller.clone(),
            timestamps_enabled: self.timestamps_enabled,
            timestamp_offset: self.timestamp_offset,
            ipv4_identification: self.ipv4_identification,
            settings: self.settings,
            last_remote_tsval: self.last_remote_tsval,
            syn_options: self.syn_options.clone(),
            syn_ipv4_options: self.syn_ipv4_options,
            syn_ipv4_destination: self.syn_ipv4_destination,
            segment_extra: self.segment_extra.clone(),
            ack_asked: self.ack_asked,
            rst_options: self.rst_options.clone(),
        })
    }

    /// When the last segment arrived, relative to `now`, as far as the
    /// timeout can tell: an arrival before the timeout's span counts as at
    /// its start, and without a timeout every arrival is alike.
    fn relative_remote_last_ts(&self, now: Instant) -> Result<Option<Instant>, OutOfRange> {
        Ok(match self.remote_last_ts {
            None => None,
            Some(_) if self.timeout.is_none() => Some(Instant::ZERO),
            Some(at) => {
                let cutoff = self.timeout.and_then(|timeout| now.checked_sub(timeout));
                let at = cutoff.map_or(at, |cutoff| at.max(cutoff));
                Some(relative_to(at, now).ok_or(OutOfRange)?)
            }
        })
    }
}

/// An instant that does not fit once made relative to another.
struct OutOfRange;

/// `at` as a time relative to `now`, or `None` if that does not fit.
fn relative_to(at: Instant, now: Instant) -> Option<Instant> {
    at.total_micros()
        .checked_sub(now.total_micros())
        .map(Instant::from_micros)
}

/// A deadline relative to `now`, one already past counting as `now`.
fn deadline_relative_to(at: Option<Instant>, now: Instant) -> Result<Option<Instant>, OutOfRange> {
    at.map(|at| relative_to(at.max(now), now).ok_or(OutOfRange))
        .transpose()
}

const DEFAULT_MSS: usize = 536;

/// The window scale shift that lets a receive buffer of `capacity` bytes
/// be advertised whole: the bits it needs beyond 16, at most 14 (RFC 7323
/// section 2.3).
fn window_shift_for(capacity: usize) -> u8 {
    const SHIFT_MAX: u8 = 14;
    let shift = capacity.bit_width().saturating_sub(16);
    u8::try_from(shift).map_or(SHIFT_MAX, |shift| shift.min(SHIFT_MAX))
}

/// Payload on a keep-alive probe, both forms permitted by RFC 1122 section 4.2.3.6.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum KeepAlivePayload {
    /// Send only the acknowledgment with the preceding sequence number.
    Empty,
    /// Include one garbage byte for peers that require it.
    OneByte,
}

/// The maximum segment size a socket advertises in its SYN or SYN-ACK
/// (RFC 9293 section 3.7.1).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum SynMss {
    /// The interface MTU less the IP and TCP headers (RFC 6691). The default.
    #[default]
    Interface,
    /// This value, whatever the interface.
    Fixed(u16),
    /// The MSS the peer's SYN advertised, or `max` when that is larger or
    /// the SYN had none. An outgoing SYN, before any peer MSS is known,
    /// advertises `max`.
    Peer {
        /// The largest value advertised.
        max: u16,
    },
}

/// Transport choices supplied by the world.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Settings {
    /// Order and padding of emitted options.
    pub layout: crate::wire::OptionLayout,
    /// Initial unscaled receive window, or the available buffer space.
    pub syn_window: Option<u16>,
    /// Initial window when timestamps were negotiated.
    pub syn_window_with_timestamps: Option<u16>,
    /// Advertised receive scale, or a scale derived from the buffer size.
    pub window_scale: Option<u8>,
    /// TIME-WAIT duration, normally twice the maximum segment lifetime.
    pub time_wait: Duration,
    /// Send the SYN-ACK again when the original SYN is repeated.
    pub repeat_syn_ack: bool,
    /// Lower bound on a peer MSS, with room for options and payload.
    pub minimum_mss: u16,
    /// Full segments of new data that trigger an immediate ACK.
    pub ack_segments: u8,
    /// ACK at the threshold, rather than only after exceeding it.
    pub ack_inclusive: bool,
    /// Window growth ratio that triggers an immediate window update.
    pub window_update_ratio: u16,
    /// Minimum interval between challenge acknowledgments on one socket.
    pub challenge_ack_interval: Duration,
    /// Whether keep-alive probes include a garbage byte.
    pub keep_alive_payload: KeepAlivePayload,
}

impl Default for Settings {
    fn default() -> Self {
        Self {
            layout: crate::wire::OptionLayout::default(),
            syn_window: None,
            syn_window_with_timestamps: None,
            window_scale: None,
            time_wait: Duration::from_micros(240_000_000),
            repeat_syn_ack: false,
            minimum_mss: MIN_REMOTE_MSS,
            ack_segments: 2,
            ack_inclusive: true,
            window_update_ratio: 2,
            challenge_ack_interval: Duration::from_micros(1_000_000),
            keep_alive_payload: KeepAlivePayload::OneByte,
        }
    }
}

/// Enough room for the largest option area, 40 bytes, and at least one
/// payload byte.
const MIN_REMOTE_MSS: u16 = 41;

/// The most option bytes a [`SegmentOptions`] may add to one segment: what
/// the 40 bytes of option space leave beside timestamps (10 bytes, padded
/// to 12).
pub const SEGMENT_OPTIONS_ROOM: usize = TCP_OPTIONS_MAX_LEN - 12;

/// A segment a socket sends once its handshake is done, as
/// [`SegmentOptions::sent`] sees it.
#[derive(Debug, Clone, Copy)]
pub struct Outgoing<'a> {
    /// Its sequence number.
    pub seq: u32,
    /// Its data. A keep-alive's one garbage byte is not shown.
    pub payload: &'a [u8],
    /// Whether it carries a FIN.
    pub fin: bool,
    /// Its acknowledgment number.
    pub ack: Option<u32>,
}

/// A segment a socket took once its handshake was done: one in the receive
/// window, as [`SegmentOptions::received`] sees it.
#[derive(Debug, Clone, Copy)]
pub struct Incoming<'a> {
    /// Its sequence number.
    pub seq: u32,
    /// Its data, all of it, as sent.
    pub payload: &'a [u8],
    /// Whether it carries a FIN.
    pub fin: bool,
    /// Its options, as they are on the wire.
    pub options: &'a [u8],
}

/// Options a connection carries on every segment after its handshake,
/// beside the socket's own.
///
/// One example is the DSS option of a Multipath TCP connection (RFC 8684
/// section 3.3). Set with [`Socket::set_segment_options`].
pub trait SegmentOptions: Send {
    /// The most bytes of options [`sent`](SegmentOptions::sent) writes for
    /// one segment, at most [`SEGMENT_OPTIONS_ROOM`]. Every segment with
    /// data leaves this much room.
    fn room(&self) -> usize;

    /// Writes the options for `segment`, which is about to be sent, into
    /// `out`, which is empty: whole options with no End of Option List,
    /// at most [`room`](SegmentOptions::room) bytes. More than that are
    /// not sent. Called for every segment but a RST, retransmissions
    /// included.
    fn sent(&mut self, segment: &Outgoing<'_>, out: &mut Vec<u8>);

    /// Sees a segment the socket took, in any order, before its data can
    /// be read, and says what the socket does with it.
    fn received(&mut self, segment: &Incoming<'_>) -> Verdict;

    /// Transforms newly contiguous subflow bytes into application bytes.
    /// May hold bytes until a complete mapping can be validated, then return
    /// them in data sequence order. Output must fit the receive buffer.
    fn arrived(&mut self, seq: u32, data: &[u8], room: usize, out: &mut Vec<u8>) -> Verdict {
        let _ = (seq, room);
        out.extend_from_slice(data);
        Verdict::Take
    }

    /// Releases held application bytes when a read opens receive room.
    fn drain(&mut self, room: usize, out: &mut Vec<u8>) -> Verdict {
        let _ = (room, out);
        Verdict::Take
    }

    /// Writes the options for a RST the socket sends with none of its own:
    /// when it is aborted, or must reset for a reason of its own. Whole
    /// options with no End of Option List, as an MPTCP host puts `MP_TCPRST`
    /// on every RST of a subflow (RFC 8684 section 3.6). Default none.
    fn reset(&mut self, out: &mut Vec<u8>) {
        let _ = out;
    }
}

/// What a socket does with a segment its [`SegmentOptions`] saw.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    /// Goes on as usual.
    Take,
    /// Acknowledges the segment at once, though it may carry no data, as
    /// an MPTCP host acknowledges a `DATA_FIN` (RFC 8684 section 3.3.3).
    Acknowledge,
    /// Resets the connection with a RST that carries these whole options,
    /// encoded, as an MPTCP host resets a subflow with `MP_TCPRST` (RFC 8684
    /// section 3.6). Nothing more of the segment is taken.
    Reset(Vec<u8>),
}

impl<'a> Socket<'a> {
    /// Create a socket using the given buffers.
    ///
    /// # Panics
    ///
    /// Panics if the receive buffer holds more than 1 GiB.
    #[must_use]
    pub fn new(rx_buffer: SocketBuffer<'a>, tx_buffer: SocketBuffer<'a>) -> Self {
        let rx_capacity = rx_buffer.capacity();

        assert!(
            rx_capacity <= (1 << 30),
            "receiving buffer too large, cannot exceed 1 GiB"
        );

        Socket {
            state: State::Closed,
            timer: Timer::new(),
            rtte: RttEstimator::default(),
            assembler: Assembler::new(),
            tx_buffer,
            rx_buffer,
            rx_fin_received: false,
            timeout: None,
            keep_alive: None,
            hop_limit: None,
            syn_mss: SynMss::Interface,
            remote_syn_mss: None,
            listen_endpoint: None,
            tuple: None,
            local_seq_no: TcpSeqNumber::default(),
            remote_seq_no: TcpSeqNumber::default(),
            remote_last_seq: TcpSeqNumber::default(),
            local_seq_max: TcpSeqNumber::default(),
            remote_last_ack: None,
            remote_last_win: 0,
            remote_win_end: None,
            remote_win_len: 0,
            remote_win_shift: window_shift_for(rx_capacity),
            remote_win_scale: None,
            remote_has_sack: false,
            remote_mss: DEFAULT_MSS,
            remote_last_ts: None,
            local_rx_last_ack: None,
            local_rx_last_seq: None,
            local_rx_dup_acks: 0,
            pending_fast_retransmit: false,
            closed_before_syn_ack: false,
            ack_delay: Some(ACK_DELAY_DEFAULT),
            ack_delay_timer: AckDelayTimer::Idle,
            challenge_ack_timer: Instant::ZERO,
            nagle: true,
            tsval_generator: None,
            timestamps_enabled: true,
            timestamp_offset: 0,
            ipv4_identification: None,
            settings: Settings::default(),
            last_remote_tsval: 0,
            congestion_controller: reno::Reno::new(),
            syn_options: Vec::new(),
            syn_ipv4_options: crate::wire::Ipv4OptionBytes::EMPTY,
            syn_ipv4_destination: None,
            segment_options: None,
            segment_extra: Vec::new(),
            ack_asked: false,
            rst_options: None,
        }
    }
}

impl<'a, O: SegmentOptions> Socket<'a, O> {
    /// Enable or disable TCP Timestamp. The generator receives the stack clock.
    pub fn set_tsval_generator(&mut self, generator: Option<TcpTimestampGenerator>) {
        self.tsval_generator = generator;
        self.timestamps_enabled = true;
    }

    /// Sets the MSS its SYN or SYN-ACK advertises.
    pub const fn set_syn_mss(&mut self, mss: SynMss) {
        self.syn_mss = mss;
    }

    /// Sets the transport choices before starting a connection.
    pub fn set_settings(&mut self, settings: Settings) {
        self.settings = settings;
        if let Some(scale) = settings.window_scale {
            self.remote_win_shift = scale.min(14);
        }
    }

    /// Keeps an offset for this connection's timestamp clock.
    pub const fn set_timestamp_offset(&mut self, offset: u32) {
        self.timestamp_offset = offset;
    }

    /// Uses a private IPv4 identification counter for this socket.
    /// Passive SYN and TIME-WAIT replies carry identification zero.
    pub const fn set_ipv4_identification(&mut self, initial: u16) {
        self.ipv4_identification = Some(initial);
    }

    const fn identify_ipv4(&self, ip: &mut IpRepr) {
        if !matches!(
            self.state,
            State::Listen | State::SynReceived | State::TimeWait
        ) && let (Some(id), IpRepr::Ipv4(ip)) = (self.ipv4_identification, ip)
        {
            ip.identification = id;
        }
    }

    const fn advance_ipv4_identification(&mut self, ip: &IpRepr) {
        if !matches!(
            self.state,
            State::Listen | State::SynReceived | State::TimeWait
        ) && matches!(ip, IpRepr::Ipv4(_))
            && let Some(id) = &mut self.ipv4_identification
        {
            *id = id.wrapping_add(1);
        }
    }

    /// Restores options negotiated by a stateless handshake.
    pub fn restore_cookie_options(
        &mut self,
        scale: Option<u8>,
        sack: bool,
        timestamp: Option<(TcpTimestampGenerator, u32, u32)>,
    ) {
        self.remote_win_scale = scale.map(|s| s.min(14));
        self.remote_win_shift = if scale.is_some() {
            self.settings
                .window_scale
                .unwrap_or_else(|| window_shift_for(self.rx_buffer.capacity()))
                .min(14)
        } else {
            0
        };
        self.remote_has_sack = sack;
        let window = if timestamp.is_some() {
            self.settings
                .syn_window_with_timestamps
                .or(self.settings.syn_window)
        } else {
            self.settings.syn_window
        };
        let window =
            window.unwrap_or_else(|| u16::try_from(self.rx_buffer.window()).unwrap_or(u16::MAX));
        self.remote_win_end = Some(self.remote_seq_no + usize::from(window));
        self.remote_last_win = window >> self.remote_win_shift;

        if let Some((generator, offset, remote)) = timestamp {
            self.tsval_generator = Some(generator);
            self.timestamps_enabled = true;
            self.timestamp_offset = offset;
            self.last_remote_tsval = remote;
        }
    }

    /// Return whether TCP Timestamp is enabled.
    pub fn timestamp_enabled(&self) -> bool {
        self.timestamp_generator().is_some()
    }

    fn timestamp_generator(&self) -> Option<TcpTimestampGenerator> {
        self.tsval_generator.filter(|_| self.timestamps_enabled)
    }

    /// Set IPv4 options on SYN segments, including retransmissions. The optional
    /// destination is the next source-route hop; TCP checksums retain the peer.
    ///
    /// # Errors
    ///
    /// Fails, changing nothing, if [`encode_ipv4_options`](crate::wire::encode_ipv4_options)
    /// cannot encode the options.
    pub fn set_syn_ipv4_options(
        &mut self,
        options: &[crate::wire::Ipv4Option],
        destination: Option<core::net::Ipv4Addr>,
    ) -> Result<(), crate::wire::Ipv4OptionsError> {
        let bytes = crate::wire::encode_ipv4_options(options)?;
        self.syn_ipv4_options = crate::wire::Ipv4OptionBytes::new(&bytes);
        self.syn_ipv4_destination = destination;
        Ok(())
    }

    /// Adds `options` to this connection's SYN or SYN-ACK, and to every
    /// retransmission of it, after the socket's own options. Set them
    /// once the connection exists: after [`connect`](Socket::connect), or
    /// once a SYN has moved a listening socket to SYN-RECEIVED. The socket
    /// drops them when it forgets the connection.
    ///
    /// # Errors
    ///
    /// Fails, changing nothing, if they take more than
    /// [`SYN_OPTIONS_ROOM`] bytes or one would not read back as written.
    pub fn set_syn_options(&mut self, options: &[TcpOption<'_>]) -> Result<(), SynOptionsError> {
        self.syn_options = encode_options(options)?;
        Ok(())
    }

    /// Has `options` add options to every segment this connection sends
    /// from now on but its SYN and RSTs, and see every segment it takes.
    /// Set it once the handshake is done. The socket drops it when it
    /// forgets the connection.
    pub fn set_segment_options(&mut self, options: O) {
        self.segment_options = Some(options);
    }

    /// Applies newly installed options to data carried by the handshake ACK.
    pub fn process_handshake_data(&mut self, seq: u32, options: &[u8]) {
        let data = self.unread();
        let Some(hook) = self.segment_options.as_mut() else {
            return;
        };
        let verdict = hook.received(&Incoming {
            seq,
            payload: &data,
            fin: false,
            options,
        });
        if self.heed(verdict) {
            return;
        }
        let after = self.assembler.iter_data().last().map_or(0, |(_, end)| end);
        let mut later = vec![0; after];
        self.rx_buffer.read_unallocated(0, &mut later);
        self.rx_buffer.clear();
        let wrote = self.rx_buffer.write_unallocated(0, &data);
        if wrote != data.len()
            || self.rx_buffer.write_unallocated(data.len(), &later) != later.len()
        {
            self.heed(Verdict::Reset(Vec::new()));
            return;
        }
        let verdict = self.arrived(TcpSeqNumber::new(seq), data.len());
        self.heed(verdict);
    }

    /// Resets the connection, as [`abort`](Socket::abort) does, with a RST
    /// that carries `options`, whole options encoded with
    /// [`encode_options`].
    ///
    /// # Errors
    ///
    /// Fails, changing nothing, with [`SynOptionsError::TooLong`] if the
    /// options take more than 40 bytes, and [`SynOptionsError::Unreadable`] if
    /// they do not read back as whole options with no End of Option List.
    pub fn abort_with(&mut self, options: Vec<u8>) -> Result<(), SynOptionsError> {
        if options.len() > TCP_OPTIONS_MAX_LEN {
            return Err(SynOptionsError::TooLong);
        }
        if TcpOptions::new(&options)
            .any(|option| option.is_err() || matches!(option, Ok(TcpOption::EndOfList)))
        {
            return Err(SynOptionsError::Unreadable);
        }
        self.rst_options = Some(options);
        self.abort();
        Ok(())
    }

    /// A copy of the bytes received and not yet read.
    fn unread(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.rx_buffer.len());
        while out.len() < self.rx_buffer.len() {
            let part = self
                .rx_buffer
                .get_allocated(out.len(), self.rx_buffer.len() - out.len());
            out.extend_from_slice(part);
        }
        out
    }

    /// Shows the segment options the bytes that just became contiguous,
    /// the first `contiguous` of the unallocated receive buffer starting at
    /// sequence number `seq`, and readies those they keep for reading. The
    /// rest are dropped, so the bytes received out of order after them
    /// move down to stay at their offsets, and the sequence number of the
    /// next byte expected stays where it was.
    fn arrived(&mut self, seq: TcpSeqNumber, contiguous: usize) -> Verdict {
        let Some(options) = self.segment_options.as_mut() else {
            self.rx_buffer.enqueue_unallocated(contiguous);
            return Verdict::Take;
        };
        let mut data = vec![0; contiguous];
        self.rx_buffer.read_unallocated(0, &mut data);
        let mut kept = Vec::new();
        let after = self.assembler.iter_data().last().map_or(0, |(_, end)| end);
        let room = self.rx_buffer.window().saturating_sub(after);
        let verdict = options.arrived(seq.to_bits(), &data, room, &mut kept);
        if matches!(verdict, Verdict::Reset(_)) {
            return verdict;
        }
        if kept.len() > room {
            let mut reset = Vec::new();
            options.reset(&mut reset);
            return Verdict::Reset(reset);
        }
        if kept.len() != contiguous || kept != data {
            let mut later = vec![0; after];
            self.rx_buffer.read_unallocated(contiguous, &mut later);
            let wrote = self.rx_buffer.write_unallocated(0, &kept);
            if wrote != kept.len() {
                return Verdict::Reset(Vec::new());
            }
            let wrote = self.rx_buffer.write_unallocated(kept.len(), &later);
            if wrote != later.len() {
                return Verdict::Reset(Vec::new());
            }
            self.remote_seq_no += contiguous;
            self.remote_seq_no = self.remote_seq_no - kept.len();
        }
        self.rx_buffer.enqueue_unallocated(kept.len());
        verdict
    }

    fn drain_received(&mut self) {
        let Some(options) = self.segment_options.as_mut() else {
            return;
        };
        let after = self.assembler.iter_data().last().map_or(0, |(_, end)| end);
        let room = self.rx_buffer.window().saturating_sub(after);
        let mut ready = Vec::new();
        let mut verdict = options.drain(room, &mut ready);
        if ready.len() > room && !matches!(verdict, Verdict::Reset(_)) {
            let mut reset = Vec::new();
            options.reset(&mut reset);
            verdict = Verdict::Reset(reset);
        }
        if self.heed(verdict) || ready.is_empty() {
            return;
        }
        let mut later = vec![0; after];
        self.rx_buffer.read_unallocated(0, &mut later);
        if self.rx_buffer.write_unallocated(ready.len(), &later) != later.len()
            || self.rx_buffer.write_unallocated(0, &ready) != ready.len()
        {
            self.heed(Verdict::Reset(Vec::new()));
            return;
        }
        self.rx_buffer.enqueue_unallocated(ready.len());
        self.remote_seq_no = self.remote_seq_no - ready.len();
    }

    /// Acts on what the segment options said of a segment. Returns whether
    /// the socket reset the connection.
    fn heed(&mut self, verdict: Verdict) -> bool {
        match verdict {
            Verdict::Take => false,
            Verdict::Acknowledge => {
                self.ack_asked = true;
                false
            }
            Verdict::Reset(options) => {
                self.remote_seq_no += self.rx_buffer.len();
                self.rx_buffer.clear();
                self.assembler = Assembler::new();
                self.rx_fin_received = false;
                if self.abort_with(options).is_err() {
                    self.abort();
                }
                true
            }
        }
    }

    /// Takes up a handshake that a listener answered without keeping any
    /// state: a SYN with sequence number `irs` from `remote` to `local`,
    /// answered by a SYN-ACK with sequence number `iss` that echoed
    /// nothing but a Maximum Segment Size, as a SYN cookie does (RFC 4987
    /// section 3.6). `remote_mss` is the peer's MSS as the cookie kept it,
    /// and `now` the time. The socket must be listening on `local`'s port.
    /// It is left in SYN-RECEIVED as if it had sent that SYN-ACK, with no
    /// window scaling, SACK or timestamps, so the ACK that returns the
    /// cookie, processed next, establishes the connection. The window it
    /// advertised is the receive buffer's capacity, at most 65,535.
    pub fn accept_syn_cookie(
        &mut self,
        local: IpEndpoint,
        remote: IpEndpoint,
        irs: u32,
        iss: u32,
        remote_mss: u16,
        now: Instant,
    ) {
        debug_assert_eq!(self.state, State::Listen);
        let (irs, iss) = (TcpSeqNumber::new(irs), TcpSeqNumber::new(iss));
        self.remote_mss = usize::from(
            remote_mss
                .max(self.settings.minimum_mss)
                .max(MIN_REMOTE_MSS),
        );
        self.congestion_controller.set_mss(self.remote_mss);
        self.remote_has_sack = false;
        self.remote_win_scale = None;
        self.remote_win_shift = 0;
        self.timestamps_enabled = false;
        self.tuple = Some(Tuple { local, remote });
        self.local_seq_no = iss;
        self.remote_seq_no = irs + 1;
        self.remote_last_seq = iss + 1;
        self.local_seq_max = iss + 1;
        self.remember_window(Some(irs + 1), self.scaled_window());
        self.set_state(State::SynReceived);
        self.timer.set_for_idle(now, self.keep_alive);
    }

    /// Return the timeout duration.
    ///
    /// See also the [`set_timeout`](#method.set_timeout) method.
    pub const fn timeout(&self) -> Option<Duration> {
        self.timeout
    }

    /// Return the current window field value, including scaling according to RFC 1323.
    ///
    /// Used in internal calculations as well as packet generation.
    #[inline]
    fn scaled_window(&self) -> u16 {
        u16::try_from(self.rx_buffer.window() >> self.remote_win_shift).unwrap_or(u16::MAX)
    }

    /// Return the scaled window remaining to the furthest advertised edge.
    /// Received data consumes this window even before it is acknowledged.
    #[inline]
    fn last_scaled_window(&self) -> Option<u16> {
        let window_end = self.remote_win_end?;
        let next_ack = self.remote_seq_no + self.rx_buffer.len();
        let last_win_adjusted = window_end.max(next_ack) - next_ack;

        Some(u16::try_from(last_win_adjusted >> self.remote_win_shift).unwrap_or(u16::MAX))
    }

    fn receive_window_end(&self) -> TcpSeqNumber {
        let start = self.remote_seq_no + self.rx_buffer.len();
        self.remote_win_end
            .unwrap_or(start)
            .min(self.remote_seq_no + self.rx_buffer.capacity())
            .max(start)
    }

    fn remember_window(&mut self, ack: Option<TcpSeqNumber>, window: u16) {
        self.remote_last_ack = ack;
        self.remote_last_win = window;
        if let Some(ack) = ack {
            let end = (ack + ((window as usize) << self.remote_win_shift))
                .min(self.remote_seq_no + self.rx_buffer.capacity());
            self.remote_win_end = Some(self.remote_win_end.map_or(end, |old| old.max(end)));
        }
    }

    /// Set the timeout duration.
    ///
    /// A socket with a timeout duration set will abort the connection if either of the following
    /// occurs:
    ///
    ///   * After a [connect](#method.connect) call, the remote endpoint does not respond within
    ///     the specified duration;
    ///   * After establishing a connection, there is data in the transmit buffer and the remote
    ///     endpoint exceeds the specified duration between any two packets it sends;
    ///   * After enabling [keep-alive](#method.set_keep_alive), the remote endpoint exceeds
    ///     the specified duration between any two packets it sends.
    pub const fn set_timeout(&mut self, duration: Option<Duration>) {
        self.timeout = duration;
    }

    /// Set the ACK delay duration.
    ///
    /// By default, the ACK delay is set to 10ms.
    pub const fn set_ack_delay(&mut self, duration: Option<Duration>) {
        self.ack_delay = duration;
    }

    /// Enable or disable Nagle's Algorithm.
    ///
    /// Also known as "tinygram prevention". By default, it is enabled.
    /// Disabling it is equivalent to Linux's `TCP_NODELAY` flag.
    ///
    /// When enabled, Nagle's Algorithm prevents sending segments smaller than MSS if
    /// there is data in flight (sent but not acknowledged). In other words, it ensures
    /// at most only one segment smaller than MSS is in flight at a time.
    ///
    /// It ensures better network utilization by preventing sending many very small packets,
    /// at the cost of increased latency in some situations, particularly when the remote peer
    /// has ACK delay enabled.
    pub const fn set_nagle_enabled(&mut self, enabled: bool) {
        self.nagle = enabled;
    }

    /// Set the keep-alive interval.
    ///
    /// An idle socket with a keep-alive interval set will transmit a "keep-alive ACK" packet
    /// every time it receives no communication during that interval. As a result, three things
    /// may happen:
    ///
    ///   * The remote endpoint is fine and answers with an ACK packet.
    ///   * The remote endpoint has rebooted and answers with an RST packet.
    ///   * The remote endpoint has crashed and does not answer.
    ///
    /// The keep-alive functionality together with the timeout functionality allows to react
    /// to these error conditions.
    pub const fn set_keep_alive(&mut self, interval: Option<Duration>) {
        self.keep_alive = interval;
        if self.keep_alive.is_some() {
            // If the connection is idle and we've just set the option, it would not take effect
            // until the next packet, unless we wind up the timer explicitly.
            self.timer.set_keep_alive();
        }
    }

    /// Starts the configured idle interval at `timestamp` for an established
    /// socket whose keep-alive setting changed outside packet processing.
    pub fn restart_keep_alive(&mut self, timestamp: Instant) {
        self.timer.rewind_keep_alive(timestamp, self.keep_alive);
    }

    /// Return the time-to-live (IPv4) or hop limit (IPv6) value used in outgoing packets.
    ///
    /// See also the [`set_hop_limit`](#method.set_hop_limit) method
    pub const fn hop_limit(&self) -> Option<u8> {
        self.hop_limit
    }

    /// Set the time-to-live (IPv4) or hop limit (IPv6) value used in outgoing packets.
    ///
    /// A socket without an explicitly set hop limit value uses the default [IANA recommended]
    /// value (64).
    ///
    /// # Panics
    ///
    /// This function panics if a hop limit value of 0 is given. See [RFC 1122 § 3.2.1.7].
    ///
    /// [IANA recommended]: https://www.iana.org/assignments/ip-parameters/ip-parameters.xhtml
    /// [RFC 1122 § 3.2.1.7]: https://tools.ietf.org/html/rfc1122#section-3.2.1.7
    pub fn set_hop_limit(&mut self, hop_limit: Option<u8>) {
        // A host MUST NOT send a datagram with a hop limit value of 0
        assert!(
            hop_limit != Some(0),
            "the time-to-live value of a packet must not be zero"
        );

        self.hop_limit = hop_limit;
    }

    /// Return the local endpoint, or None if not connected.
    #[inline]
    pub fn local_endpoint(&self) -> Option<IpEndpoint> {
        Some(self.tuple?.local)
    }

    /// Return the remote endpoint, or None if not connected.
    #[inline]
    pub fn remote_endpoint(&self) -> Option<IpEndpoint> {
        Some(self.tuple?.remote)
    }

    /// Return the connection state, in terms of the TCP state machine.
    #[inline]
    pub const fn state(&self) -> State {
        self.state
    }

    fn reset(&mut self) {
        self.rx_buffer.clear();
        self.rx_fin_received = false;
        self.forget_connection();
    }

    /// Closes the socket and forgets its connection, but keeps the bytes
    /// the application has not read, and the peer's FIN after them. Those
    /// bytes were acknowledged, so they stay readable until read.
    fn forget_connection(&mut self) {
        self.state = State::Closed;
        self.timer = Timer::new();
        self.rtte = RttEstimator::default();
        self.assembler = Assembler::new();
        self.tx_buffer.clear();
        self.listen_endpoint = None;
        self.tuple = None;
        self.local_seq_no = TcpSeqNumber::default();
        self.remote_seq_no = TcpSeqNumber::default();
        self.remote_last_seq = TcpSeqNumber::default();
        self.local_seq_max = TcpSeqNumber::default();
        self.remote_last_ack = None;
        self.remote_last_win = 0;
        self.remote_win_end = None;
        self.remote_win_len = 0;
        self.remote_win_scale = None;
        self.remote_win_shift = self
            .settings
            .window_scale
            .unwrap_or_else(|| window_shift_for(self.rx_buffer.capacity()))
            .min(14);
        self.remote_mss = DEFAULT_MSS;
        self.remote_syn_mss = None;
        self.remote_last_ts = None;
        self.timestamps_enabled = true;
        self.remote_has_sack = false;
        self.local_rx_last_seq = None;
        self.local_rx_last_ack = None;
        self.local_rx_dup_acks = 0;
        self.pending_fast_retransmit = false;
        self.ack_delay_timer = AckDelayTimer::Idle;
        self.challenge_ack_timer = Instant::ZERO;
        self.closed_before_syn_ack = false;
        self.last_remote_tsval = 0;
        self.congestion_controller = reno::Reno::new();
        self.syn_options = Vec::new();
        self.syn_ipv4_options = crate::wire::Ipv4OptionBytes::EMPTY;
        self.syn_ipv4_destination = None;
        self.segment_options = None;
        self.ack_asked = false;
        self.rst_options = None;
    }

    /// Start listening on the given endpoint.
    ///
    /// Every port is a literal wire port, including zero. An already open
    /// socket must still be listening on this endpoint.
    ///
    /// # Errors
    ///
    /// [`ListenError::InvalidState`] if the socket is open and not already
    /// listening on this endpoint.
    pub fn listen<T>(&mut self, local_endpoint: T) -> Result<(), ListenError>
    where
        T: Into<IpListenEndpoint>,
    {
        let local_endpoint = local_endpoint.into();
        if self.is_open() {
            // Listening again on the same endpoint preserves pending connections.
            if matches!(self.state, State::Listen) && self.listen_endpoint == Some(local_endpoint) {
                return Ok(());
            }
            return Err(ListenError::InvalidState);
        }

        self.reset();
        self.listen_endpoint = Some(local_endpoint);
        self.tuple = None;
        self.set_state(State::Listen);
        Ok(())
    }

    /// Connect to a given endpoint.
    ///
    /// Both endpoints must specify an address. Ports are literal wire ports,
    /// including zero.
    /// Returns an error if the socket is already open or either endpoint is invalid.
    ///
    /// ```
    /// # fn main() -> Result<(), &'static str> {
    /// use smoltcp::iface::{Config, Context};
    /// use smoltcp::socket::tcp::{Socket, SocketBuffer};
    /// use smoltcp::time::Instant;
    /// use core::net::Ipv4Addr;
    /// let local = Ipv4Addr::new(192, 0, 2, 1);
    /// let remote = Ipv4Addr::new(192, 0, 2, 2);
    /// let mut context = Context::new(Config {
    ///     ip_addr: local.into(), random_seed: 17,
    /// }, 1500, Instant::from_micros(0)).ok_or("context")?;
    /// let mut socket = Socket::new(
    ///     SocketBuffer::new(vec![0; 1200]),
    ///     SocketBuffer::new(vec![0; 1200]),
    /// );
    /// socket.connect(&mut context, (remote, 80), (local, 49152))
    ///     .map_err(|_| "connect")?;
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// [`ConnectError::InvalidState`] if the socket is open, and
    /// [`ConnectError::Unaddressable`] if an address is unspecified or the two
    /// are of different IP versions.
    pub fn connect<T, U>(
        &mut self,
        cx: &mut Context,
        remote_endpoint: T,
        local_endpoint: U,
    ) -> Result<(), ConnectError>
    where
        T: Into<IpEndpoint>,
        U: Into<IpEndpoint>,
    {
        let remote_endpoint: IpEndpoint = remote_endpoint.into();
        let local_endpoint: IpEndpoint = local_endpoint.into();

        if self.is_open() {
            return Err(ConnectError::InvalidState);
        }
        if remote_endpoint.addr.is_unspecified() {
            return Err(ConnectError::Unaddressable);
        }
        if local_endpoint.addr.is_unspecified() {
            return Err(ConnectError::Unaddressable);
        }

        if local_endpoint.addr.version() != remote_endpoint.addr.version() {
            return Err(ConnectError::Unaddressable);
        }

        self.reset();
        self.tuple = Some(Tuple {
            local: local_endpoint,
            remote: remote_endpoint,
        });
        self.set_state(State::SynSent);

        let seq = cx.initial_seq(local_endpoint, remote_endpoint);
        self.local_seq_no = seq;
        self.remote_last_seq = seq;
        self.local_seq_max = seq;
        Ok(())
    }

    /// Close the transmit half of the full-duplex connection.
    ///
    /// Note that there is no corresponding function for the receive half of the full-duplex
    /// connection; only the remote end can close it. If you no longer wish to receive any
    /// data and would like to reuse the socket right away, use [abort](#method.abort).
    pub const fn close(&mut self) {
        match self.state {
            // In the LISTEN state there is no established connection.
            State::Listen => self.set_state(State::Closed),
            // RFC 9293 section 3.10.4 closes SYN-SENT without sending a reset.
            State::SynSent => {
                self.tuple = None;
                self.set_state(State::Closed);
            }
            // In the SYN-RECEIVED, ESTABLISHED and CLOSE-WAIT states the transmit half
            // of the connection is open, and needs to be explicitly closed with a FIN.
            // A SYN not yet acknowledged goes first; the FIN follows its ACK.
            State::SynReceived => {
                self.set_state(State::FinWait1);
                self.closed_before_syn_ack = true;
            }
            State::Established => {
                self.start_talking();
                self.set_state(State::FinWait1);
            }
            State::CloseWait => {
                self.start_talking();
                self.set_state(State::LastAck);
            }
            // In the FIN-WAIT-1, FIN-WAIT-2, CLOSING, LAST-ACK, TIME-WAIT and CLOSED states,
            // the transmit half of the connection is already closed, and no further
            // action is needed.
            State::FinWait1
            | State::FinWait2
            | State::Closing
            | State::TimeWait
            | State::LastAck
            | State::Closed => (),
        }
    }

    /// The local endpoint is about to send its FIN. On a socket with nothing
    /// to send, which may have been quiet for long, the timeout then counts
    /// from the FIN, as it counts from the first data queued on such a
    /// socket, and not from the last packet received.
    const fn start_talking(&mut self) {
        if self.tx_buffer.is_empty() {
            self.remote_last_ts = None;
        }
    }

    /// Aborts the connection, if any.
    ///
    /// This function instantly closes the socket. One reset packet will be sent to the remote
    /// endpoint.
    ///
    /// In terms of the TCP state machine, the socket may be in any state and is moved to
    /// the `CLOSED` state.
    pub const fn abort(&mut self) {
        self.set_state(State::Closed);
    }

    /// Whether the SYN this socket sent still waits for its acknowledgement.
    const fn syn_unacked(&self) -> bool {
        match self.state {
            State::SynSent | State::SynReceived => true,
            State::FinWait1 | State::Closing => self.closed_before_syn_ack,
            _ => false,
        }
    }

    const fn is_open(&self) -> bool {
        !matches!(self.state, State::Closed | State::TimeWait)
    }

    const fn may_send(&self) -> bool {
        matches!(self.state, State::Established | State::CloseWait)
    }

    const fn may_recv(&self) -> bool {
        matches!(
            self.state,
            State::Established | State::FinWait1 | State::FinWait2
        ) || self.can_recv()
    }

    /// Return the maximum number of bytes inside the recv buffer.
    #[inline]
    pub fn recv_capacity(&self) -> usize {
        self.rx_buffer.capacity()
    }

    /// Return the maximum number of bytes inside the transmit buffer.
    #[inline]
    pub fn send_capacity(&self) -> usize {
        self.tx_buffer.capacity()
    }

    /// Check whether the receive buffer is not empty.
    #[inline]
    pub const fn can_recv(&self) -> bool {
        !self.rx_buffer.is_empty()
    }

    fn send_impl<'b, F, R>(&'b mut self, f: F) -> Result<R, SendError>
    where
        F: FnOnce(&'b mut SocketBuffer<'a>) -> (usize, R),
    {
        if !self.may_send() {
            return Err(SendError::InvalidState);
        }

        let old_length = self.tx_buffer.len();
        let (size, result) = f(&mut self.tx_buffer);
        if size > 0 {
            // Start the send timeout when queued data first leaves an idle socket.
            if old_length == 0 {
                self.remote_last_ts = None;
            }

            // if remote win is zero and we go from having no data to some data pending to
            // send, start the zero window probe timer.
            if self.remote_win_len == 0 && self.timer.is_idle() {
                let delay = self.rtte.retransmission_timeout();

                // We don't have access to the current time here, so use Instant::ZERO instead.
                // this will cause the first ZWP to be sent immediately, but that's okay.
                self.timer.set_for_zero_window_probe(Instant::ZERO, delay);
            }
        }
        Ok(result)
    }

    /// Enqueue a sequence of octets to be sent, and fill it from a slice.
    ///
    /// This function returns the amount of octets actually enqueued, which is limited
    /// by the amount of free space in the transmit buffer; down to zero.
    ///
    /// # Errors
    ///
    /// [`SendError::InvalidState`] if the connection is not established or its
    /// transmit half is closed.
    pub fn send_slice(&mut self, data: &[u8]) -> Result<usize, SendError> {
        self.send_impl(|tx_buffer| {
            let size = tx_buffer.enqueue_slice(data);
            (size, size)
        })
    }

    const fn recv_error_check(&self) -> Result<(), RecvError> {
        // Receive data only after the handshake; TCP Fast Open is not supported.
        if !self.may_recv() {
            if self.rx_fin_received {
                return Err(RecvError::Finished);
            }
            return Err(RecvError::InvalidState);
        }

        Ok(())
    }

    fn recv_impl<F, R>(&mut self, f: F) -> Result<R, RecvError>
    where
        F: FnOnce(&mut SocketBuffer<'a>) -> (usize, R),
    {
        self.recv_error_check()?;

        let (size, result) = f(&mut self.rx_buffer);
        self.remote_seq_no += size;
        if size > 0 {
            self.drain_received();
        }
        Ok(result)
    }

    /// Call `f` with the largest contiguous slice of octets in the receive buffer,
    /// and dequeue the amount of elements returned by `f`.
    ///
    /// # Errors
    ///
    /// This function errors if the receive half of the connection is not open.
    ///
    /// After FIN and buffered data, returns [`RecvError::Finished`].
    /// Other closed states return [`RecvError::InvalidState`].
    pub fn recv<F, R>(&mut self, f: F) -> Result<R, RecvError>
    where
        F: FnOnce(&mut [u8]) -> (usize, R),
    {
        self.recv_impl(|rx_buffer| rx_buffer.dequeue_many_with(f))
    }

    /// Dequeue a sequence of received octets, and fill a slice from it.
    ///
    /// This function returns the amount of octets actually dequeued, which is limited
    /// by the amount of occupied space in the receive buffer; down to zero.
    ///
    /// See also [recv](#method.recv).
    ///
    /// # Errors
    ///
    /// As [`recv`](Self::recv) fails.
    pub fn recv_slice(&mut self, data: &mut [u8]) -> Result<usize, RecvError> {
        self.recv_impl(|rx_buffer| {
            let size = rx_buffer.dequeue_slice(data);
            (size, size)
        })
    }

    /// Borrows up to size contiguous receive bytes without consuming them.
    ///
    /// # Errors
    ///
    /// As [`recv`](Self::recv) fails.
    pub fn peek(&mut self, size: usize) -> Result<&[u8], RecvError> {
        self.recv_error_check()?;
        Ok(self.rx_buffer.get_allocated(0, size))
    }

    /// Return the amount of octets queued in the transmit buffer.
    ///
    /// Note that the Berkeley sockets interface does not have an equivalent of this API.
    pub const fn send_queue(&self) -> usize {
        self.tx_buffer.len()
    }

    /// Number of octets transmitted but not yet `ACKed`.
    fn flight_size(&self) -> usize {
        self.remote_last_seq - self.local_seq_no
    }

    fn cwnd_remaining(&self) -> usize {
        self.congestion_controller
            .window()
            .saturating_sub(self.flight_size())
    }

    /// Return all queued receive bytes, including bytes across the ring boundary.
    pub const fn recv_queue(&self) -> usize {
        self.rx_buffer.len()
    }

    /// Whether received data is waiting for a gap to fill before it can be read.
    /// These bytes are not included in [`Self::recv_queue`].
    pub const fn has_pending_recv(&self) -> bool {
        !self.assembler.is_empty()
    }

    const fn set_state(&mut self, state: State) {
        self.state = state;
    }

    fn reply(ip_repr: &IpRepr, repr: &TcpRepr<'_>) -> (IpRepr, TcpRepr<'static>) {
        let reply_repr = TcpRepr {
            src_port: repr.dst_port,
            dst_port: repr.src_port,
            control: TcpControl::None,
            seq_number: TcpSeqNumber(0),
            ack_number: None,
            window_len: 0,
            window_scale: None,
            max_seg_size: None,
            sack_permitted: false,
            sack_ranges: [None, None, None],
            extra: &[],
            layout: crate::wire::OptionLayout {
                order: crate::wire::OptionOrder::WindowBeforeSack,
                align: false,
            },
            timestamp: None,
            payload: &[],
        };
        let ip_reply_repr = IpRepr::new(
            ip_repr.dst_addr(),
            ip_repr.src_addr(),
            IpProtocol::Tcp,
            reply_repr.buffer_len(),
            64,
        );
        (ip_reply_repr, reply_repr)
    }

    /// The RST that answers `repr`, a segment that is not a RST. It
    /// acknowledges a segment that had no ACK.
    #[must_use]
    pub fn rst_reply(ip_repr: &IpRepr, repr: &TcpRepr<'_>) -> (IpRepr, TcpRepr<'static>) {
        debug_assert_ne!(repr.control, TcpControl::Rst);

        let (ip_reply_repr, mut reply_repr) = Self::reply(ip_repr, repr);

        // A reset acknowledges segments that arrive without an ACK.
        reply_repr.control = TcpControl::Rst;
        reply_repr.seq_number = repr.ack_number.unwrap_or_default();
        if repr.ack_number.is_none() {
            reply_repr.ack_number = Some(repr.seq_number + repr.segment_len());
        }

        (ip_reply_repr, reply_repr)
    }

    /// Forms a reset carrying the listener's encoded options.
    ///
    /// # Errors
    ///
    /// [`SynOptionsError::TooLong`] if `options` take more than 40 bytes, and
    /// [`SynOptionsError::Unreadable`] if they do not read back as whole
    /// options with no End of Option List.
    pub fn rst_reply_with<'b>(
        ip_repr: &IpRepr,
        repr: &TcpRepr<'_>,
        options: &'b [u8],
    ) -> Result<(IpRepr, TcpRepr<'b>), SynOptionsError> {
        if options.len() > TCP_OPTIONS_MAX_LEN {
            return Err(SynOptionsError::TooLong);
        }
        if TcpOptions::new(options)
            .any(|option| option.is_err() || matches!(option, Ok(TcpOption::EndOfList)))
        {
            return Err(SynOptionsError::Unreadable);
        }
        let (mut ip, mut reply) = Self::rst_reply(ip_repr, repr);
        reply.extra = options;
        ip.set_payload_len(reply.buffer_len());
        Ok((ip, reply))
    }

    /// Closes a refused handshake without sending a segment.
    pub fn forget(&mut self) {
        self.reset();
    }

    fn ack_reply(
        &mut self,
        cx: &Context,
        ip_repr: &IpRepr,
        repr: &TcpRepr<'_>,
    ) -> (IpRepr, TcpRepr<'static>) {
        let (mut ip_reply_repr, mut reply_repr) = Self::reply(ip_repr, repr);
        reply_repr.timestamp = TcpTimestampRepr::generate_reply_with_tsval(
            self.timestamp_generator(),
            self.last_remote_tsval,
            cx.now(),
        )
        .map(|mut ts| {
            ts.tsval = ts.tsval.wrapping_add(self.timestamp_offset);
            ts
        });
        reply_repr.layout = self.settings.layout;

        // From RFC 793:
        // [...] an empty acknowledgment segment containing the current send-sequence number
        // and an acknowledgment indicating the next sequence number expected
        // to be received.
        reply_repr.seq_number = self.send_next();
        reply_repr.ack_number = Some(self.remote_seq_no + self.rx_buffer.len());

        // From RFC 1323:
        // The window field [...] of every outgoing segment, with the exception of SYN
        // segments, is right-shifted by [advertised scale value] bits[...]
        reply_repr.window_len = self.scaled_window();
        self.remember_window(reply_repr.ack_number, reply_repr.window_len);

        // If the remote supports selective acknowledgement, add the option to the outgoing
        // segment.
        if self.remote_has_sack {
            // RFC 2018: The first SACK block (i.e., the one immediately following the kind and
            // length fields in the option) MUST specify the contiguous block of data containing
            // the segment which triggered this ACK, unless that segment advanced the
            // Acknowledgment Number field in the header.
            reply_repr.sack_ranges[0] = None;

            let ack = reply_repr.ack_number.unwrap_or(TcpSeqNumber(0));

            if let Some(last_seg_seq) = self.local_rx_last_seq {
                reply_repr.sack_ranges[0] = self
                    .assembler
                    .iter_data()
                    .map(|(left, right)| (ack + left, ack + right))
                    .find(|&(left, right)| left <= last_seg_seq && right >= last_seg_seq)
                    .map(|(left, right)| (left.to_bits(), right.to_bits()));
            }

            if reply_repr.sack_ranges[0].is_none() {
                // The matching segment was removed from the assembler, meaning the acknowledgement
                // number has advanced, or there was no previous sACK.
                //
                // While the RFC says we SHOULD keep a list of reported sACK ranges, and iterate
                // through those, that is currently infeasible. Instead, we offer the range with
                // the lowest sequence number (if one exists) to hint at what segments would
                // most quickly advance the acknowledgement number.
                reply_repr.sack_ranges[0] = self
                    .assembler
                    .iter_data()
                    .map(|(left, right)| (ack + left, ack + right))
                    .next()
                    .map(|(left, right)| (left.to_bits(), right.to_bits()));
            }
        }

        // Since the sACK option may have changed the length of the payload, update that.
        ip_reply_repr.set_payload_len(reply_repr.buffer_len());
        self.identify_ipv4(&mut ip_reply_repr);
        self.advance_ipv4_identification(&ip_reply_repr);
        (ip_reply_repr, reply_repr)
    }

    /// The sequence number of a segment that occupies no sequence space:
    /// the highest one sent, which the peer may already have. An RTO rewinds
    /// `remote_last_seq` for retransmission, and a peer that has the
    /// rewound bytes finds that number behind its window.
    const fn send_next(&self) -> TcpSeqNumber {
        self.local_seq_max
    }

    fn challenge_ack_reply(
        &mut self,
        cx: &Context,
        ip_repr: &IpRepr,
        repr: &TcpRepr<'_>,
    ) -> Option<(IpRepr, TcpRepr<'static>)> {
        if cx.now() < self.challenge_ack_timer {
            return None;
        }

        self.challenge_ack_timer = cx
            .now()
            .checked_add(self.settings.challenge_ack_interval)
            .unwrap_or_else(|| Instant::from_micros(i64::MAX));

        Some(self.ack_reply(cx, ip_repr, repr))
    }

    /// Whether the segment is for this open socket: it matches the connection's
    /// endpoints, or, while listening, the listen endpoint, with no ACK or
    /// RST.
    pub fn accepts(&self, _cx: &mut Context, ip_repr: &IpRepr, repr: &TcpRepr<'_>) -> bool {
        if self.state == State::Closed {
            return false;
        }

        // If we're still listening for SYNs and the packet has an ACK or a RST,
        // it cannot be destined to this socket, but another one may well listen
        // on the same local endpoint.
        if self.state == State::Listen
            && (repr.ack_number.is_some() || repr.control == TcpControl::Rst)
        {
            return false;
        }

        match (&self.tuple, self.listen_endpoint) {
            // Reject packets not matching the 4-tuple
            (Some(tuple), _) => {
                ip_repr.dst_addr() == tuple.local.addr
                    && repr.dst_port == tuple.local.port
                    && ip_repr.src_addr() == tuple.remote.addr
                    && repr.src_port == tuple.remote.port
            }
            // We're listening, reject packets not matching the listen endpoint.
            (None, Some(endpoint)) => {
                endpoint.addr.is_none_or(|addr| ip_repr.dst_addr() == addr)
                    && repr.dst_port == endpoint.port
            }
            (None, None) => false,
        }
    }

    fn segment_in_window(
        repr: &TcpRepr<'_>,
        window_start: TcpSeqNumber,
        window_end: TcpSeqNumber,
    ) -> bool {
        let segment_start = repr.seq_number;
        let segment_end =
            segment_start + repr.payload.len() + usize::from(repr.control == TcpControl::Fin);
        match (segment_start == segment_end, window_start == window_end) {
            (true, _) if segment_end == window_start - 1 => false,
            // An empty segment in a closed window must sit at its start. So
            // must one with text, such as a probe: it is acceptable for its
            // ACK and window, and its text is dropped. RFC 9293 section
            // 3.10.7.4 asks that valid ACKs be accepted in a zero window.
            (_, true) => window_start == segment_start,
            (true, false) => {
                // A peer that filled the window sends its next ACK at the right edge.
                window_start <= segment_start
                    && (segment_start < window_end
                        || (segment_start == window_end
                            && repr.control.quash_psh() == TcpControl::None))
            }
            (false, false) => {
                (window_start <= segment_start && segment_start < window_end)
                    || (window_start < segment_end && segment_end <= window_end)
            }
        }
    }

    /// Takes a segment: `repr`, whose options are `options` as they
    /// are on the wire. Returns the segment to answer it with, if any.
    pub fn process(
        &mut self,
        cx: &mut Context,
        ip_repr: &IpRepr,
        repr: &TcpRepr<'_>,
        options: &[u8],
    ) -> Option<(IpRepr, TcpRepr<'static>)> {
        match self.process_steps(cx, ip_repr, repr, options) {
            ControlFlow::Break(reply) | ControlFlow::Continue(reply) => reply,
        }
    }

    /// The steps of [`process`](Self::process), each of which may end it.
    fn process_steps(
        &mut self,
        cx: &mut Context,
        ip_repr: &IpRepr,
        repr: &TcpRepr<'_>,
        options: &[u8],
    ) -> Step<Option<(IpRepr, TcpRepr<'static>)>> {
        self.screen(cx, ip_repr, repr)?;

        // Consider how much the sequence number space differs from the transmit buffer space.
        // A SYN not yet acknowledged sits before the data.
        let sent_syn = self.syn_unacked();
        // In FIN-WAIT-1, LAST-ACK, or CLOSING, we've just sent a FIN.
        let sent_fin = matches!(
            self.state,
            State::FinWait1 | State::LastAck | State::Closing
        );
        self.check_ack(cx, ip_repr, repr)?;

        let window_start = self.remote_seq_no + self.rx_buffer.len();
        let window_end = self.receive_window_end();
        let text = self.text_in_window(cx, ip_repr, repr, window_start, window_end)?;
        let acked = self.acknowledged(repr, sent_syn, sent_fin);

        // Disregard control flags we don't care about or shouldn't act on yet.
        let mut control = repr.control.quash_psh();

        // Ignore a FIN past a gap or outside the receive window.
        if control == TcpControl::Fin
            && (window_start < repr.seq_number
                || repr.seq_number + repr.payload.len() > window_end
                || self.rx_fin_received)
        {
            control = TcpControl::None;
        }
        let fin_taken = control == TcpControl::Fin;
        let state_control = if fin_taken { TcpControl::None } else { control };
        self.transition(cx, ip_repr, repr, state_control, acked.fin)?;

        // Update remote state.
        self.remote_last_ts = Some(cx.now());

        if let Some(segment_options) = self.segment_options.as_mut() {
            let verdict = segment_options.received(&Incoming {
                seq: repr.seq_number.to_bits(),
                payload: repr.payload,
                fin: fin_taken,
                options,
            });
            if self.heed(verdict) {
                return ControlFlow::Break(None);
            }
        }
        self.take_ack(cx.now(), repr, acked.len, sent_syn);

        // update last remote tsval
        if let Some(timestamp) = repr.timestamp {
            self.last_remote_tsval = timestamp.tsval;
        }

        self.update_ack_timer(cx.now(), acked.len, acked.all);
        ControlFlow::Continue(self.take_text(cx, ip_repr, repr, &text, fin_taken, window_start))
    }

    /// Ends processing of a segment the socket does not take, or that
    /// repeats or challenges its handshake.
    fn screen(&mut self, cx: &mut Context, ip_repr: &IpRepr, repr: &TcpRepr<'_>) -> Step<()> {
        if repr.payload.len() > usize::from(u16::MAX) || !self.accepts(cx, ip_repr, repr) {
            return ControlFlow::Break(None);
        }

        // A repeated SYN in SYN-RECEIVED sends the SYN-ACK again.
        if self.settings.repeat_syn_ack
            && self.state == State::SynReceived
            && repr.control == TcpControl::Syn
            && repr.ack_number.is_none()
            && repr.seq_number + 1 == self.remote_seq_no
        {
            self.remote_last_seq = self.local_seq_no;
            self.timer.set_for_idle(cx.now(), self.keep_alive);
            return ControlFlow::Break(None);
        }
        if repr.control == TcpControl::Syn && !matches!(self.state, State::Listen | State::SynSent)
        {
            return ControlFlow::Break(self.challenge_ack_reply(cx, ip_repr, repr));
        }
        ControlFlow::Continue(())
    }

    /// Rejects unacceptable acknowledgements.
    fn check_ack(&mut self, cx: &Context, ip_repr: &IpRepr, repr: &TcpRepr<'_>) -> Step<()> {
        match (self.state, repr.control, repr.ack_number) {
            // An RST received in response to initial SYN is acceptable if it acknowledges
            // the initial SYN.
            (State::SynSent, TcpControl::Rst, None) => {
                return ControlFlow::Break(None);
            }
            (State::SynSent, TcpControl::Rst, Some(ack_number)) => {
                if !self.acknowledges_syn(ack_number) {
                    return ControlFlow::Break(None);
                }
            }
            // Any other RST need only have a valid sequence number.
            // The initial SYN cannot contain an acknowledgement.
            // TCP simultaneous open.
            // This is required by RFC 9293, which states "A TCP implementation MUST support
            // simultaneous open attempts (MUST-10)."
            (_, TcpControl::Rst, _)
            | (State::Listen, _, None)
            | (State::SynSent, TcpControl::Syn, None) => (),
            // This case is handled in `accepts()`.
            (State::Listen, _, Some(_)) => unreachable!(),
            // SYN|ACK in the SYN-SENT state must have the exact ACK number.
            // ACK in the SYN-RECEIVED state must have the exact ACK number, or we RST it.
            (State::SynSent, TcpControl::Syn, Some(ack_number))
            | (State::SynReceived, _, Some(ack_number)) => {
                if !self.acknowledges_syn(ack_number) {
                    return ControlFlow::Break(Some(Self::rst_reply(ip_repr, repr)));
                }
            }
            // ACKs in the SYN-SENT state are invalid.
            (
                State::SynSent,
                TcpControl::None | TcpControl::Psh | TcpControl::Fin,
                Some(ack_number),
            ) => {
                // Ignore an ACK of our SYN without the peer's SYN.
                if self.acknowledges_syn(ack_number) {
                    return ControlFlow::Break(None);
                }

                return ControlFlow::Break(Some(Self::rst_reply(ip_repr, repr)));
            }
            // Anything else in the SYN-SENT state is invalid.
            // Every packet after the initial SYN must be an acknowledgement.
            (State::SynSent, _, _) | (_, _, None) => {
                return ControlFlow::Break(None);
            }
            // Every acknowledgement must be for transmitted but unacknowledged data.
            (_, _, Some(ack_number)) => {
                if !matches!(
                    ack_number.partial_cmp(&self.local_seq_max),
                    Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal)
                ) {
                    return ControlFlow::Break(self.challenge_ack_reply(cx, ip_repr, repr));
                }
            }
        }
        ControlFlow::Continue(())
    }

    /// The part of the segment's text inside the receive window, from
    /// `window_start` to `window_end`. Ends processing of a RST that is not
    /// at the window's start and of a segment outside the window.
    fn text_in_window<'p>(
        &mut self,
        cx: &Context,
        ip_repr: &IpRepr,
        repr: &TcpRepr<'p>,
        window_start: TcpSeqNumber,
        window_end: TcpSeqNumber,
    ) -> Step<Text<'p>> {
        let segment_start = repr.seq_number;
        let segment_end = repr.seq_number + repr.payload.len();

        if repr.control == TcpControl::Rst
            && self.state != State::SynSent
            && segment_start != window_start
        {
            return ControlFlow::Break(
                if window_start <= segment_start && segment_start < window_end {
                    self.challenge_ack_reply(cx, ip_repr, repr)
                } else {
                    None
                },
            );
        }

        let nothing = Text {
            payload: &[],
            offset: 0,
            dropped_probe: false,
        };
        // In LISTEN and SYN-SENT states, we have not yet synchronized with the remote end.
        if repr.control == TcpControl::Rst || matches!(self.state, State::Listen | State::SynSent) {
            return ControlFlow::Continue(nothing);
        }
        if !Self::segment_in_window(repr, window_start, window_end) {
            return ControlFlow::Break(self.out_of_window_reply(cx, ip_repr, repr));
        }
        let overlap_start = window_start.max(segment_start);
        let overlap_end = window_end.min(segment_end);

        // the checks done above imply this.
        debug_assert!(overlap_start <= overlap_end);

        self.local_rx_last_seq = Some(repr.seq_number);
        // Text sent into a closed window, such as a zero-window probe's, is
        // dropped; the segment counts for its ACK and is answered with one.
        let dropped_probe = window_start == window_end && !repr.payload.is_empty();

        if self.rx_fin_received {
            // RFC 9293 section 3.10.7.4: the remote sends nothing after its
            // FIN, so the text of a segment past it is ignored.
            return ControlFlow::Continue(Text {
                dropped_probe,
                ..nothing
            });
        }
        ControlFlow::Continue(Text {
            payload: &repr.payload[overlap_start - segment_start..overlap_end - segment_start],
            offset: overlap_start - window_start,
            dropped_probe,
        })
    }

    /// Answers a segment outside the receive window.
    fn out_of_window_reply(
        &mut self,
        cx: &Context,
        ip_repr: &IpRepr,
        repr: &TcpRepr<'_>,
    ) -> Option<(IpRepr, TcpRepr<'static>)> {
        // If we're in the TIME-WAIT state, restart the TIME-WAIT timeout, since
        // the remote end may not have realized we've closed the connection.
        if self.state == State::TimeWait {
            self.timer.set_for_close(cx.now(), self.settings.time_wait);
        }

        // ACK data and FIN retransmissions per RFC 9293 sections 3.10.7.4 and
        // 3.8.6.1; rate-limit other challenges per RFC 5961 sections 4.2 and 7.
        if repr.segment_len() > 0
            && matches!(
                repr.control,
                TcpControl::None | TcpControl::Psh | TcpControl::Fin
            )
        {
            return Some(self.ack_reply(cx, ip_repr, repr));
        }

        self.challenge_ack_reply(cx, ip_repr, repr)
    }

    /// Computes the amount of acknowledged octets, removing the SYN and FIN
    /// bits from the sequence space.
    fn acknowledged(&self, repr: &TcpRepr<'_>, sent_syn: bool, sent_fin: bool) -> Acked {
        let mut acked = Acked {
            len: 0,
            fin: false,
            all: false,
        };
        if repr.control != TcpControl::Rst
            && let Some(ack_number) = repr.ack_number
        {
            // Sequence number corresponding to the first byte in `tx_buffer`.
            // This normally equals `local_seq_no`, but is 1 higher if we have sent a SYN,
            // as the SYN occupies 1 sequence number "before" the data.
            let tx_buffer_start_seq = self.local_seq_no + usize::from(sent_syn);

            if ack_number >= tx_buffer_start_seq {
                acked.len = ack_number - tx_buffer_start_seq;

                // We could've sent data before the FIN, so only remove FIN from the sequence
                // space if all of that data is acknowledged.
                if sent_fin && self.tx_buffer.len() + 1 == acked.len {
                    acked.len -= 1;

                    acked.fin = true;
                }

                acked.all = self.remote_last_seq <= ack_number;
            }
        }
        acked
    }

    /// Moves the state on for the segment's `control` flag, a FIN taken
    /// aside. Ends processing of a segment the state does not take.
    fn transition(
        &mut self,
        cx: &mut Context,
        ip_repr: &IpRepr,
        repr: &TcpRepr<'_>,
        control: TcpControl,
        ack_of_fin: bool,
    ) -> Step<()> {
        match (self.state, control) {
            // RSTs are not accepted in the LISTEN state.
            (State::Listen, TcpControl::Rst) => return ControlFlow::Break(None),

            // RSTs in SYN-RECEIVED flip the socket back to the LISTEN state.
            // Here we need to additionally check `listen_endpoint`, because we want to make sure
            // that SYN-RECEIVED was actually converted from the LISTEN state (another possible
            // reason is TCP simultaneous open).
            // Nothing of the old peer's connection carries over to the next one.
            (State::SynReceived, TcpControl::Rst) if self.listen_endpoint.is_some() => {
                let listen_endpoint = self.listen_endpoint;
                self.reset();
                self.listen_endpoint = listen_endpoint;
                self.set_state(State::Listen);
                return ControlFlow::Break(None);
            }

            // RSTs in any other state close the socket.
            (_, TcpControl::Rst) => {
                self.set_state(State::Closed);
                self.tuple = None;
                return ControlFlow::Break(None);
            }

            // SYN packets in the LISTEN state change it to SYN-RECEIVED.
            (State::Listen, TcpControl::Syn) => self.open_from_listen(cx, ip_repr, repr),

            // ACK packets in the SYN-RECEIVED state change it to ESTABLISHED.
            (State::SynReceived, TcpControl::None) => {
                self.set_state(State::Established);
            }

            // SYN|ACK packets in the SYN-SENT state change it to ESTABLISHED.
            // SYN packets in the SYN-SENT state change it to SYN-RECEIVED.
            (State::SynSent, TcpControl::Syn) => self.open_from_syn_sent(repr),

            (
                State::Established | State::FinWait2 | State::CloseWait | State::TimeWait,
                TcpControl::None,
            ) => {}

            // ACK packets in FIN-WAIT-1 state change it to FIN-WAIT-2, if we've already
            // sent everything in the transmit buffer. If not, they reset the retransmit timer.
            (State::FinWait1, TcpControl::None) => {
                if ack_of_fin {
                    self.set_state(State::FinWait2);
                }
            }

            // ACK packets in CLOSING state change it to TIME-WAIT.
            (State::Closing, TcpControl::None) => {
                if ack_of_fin {
                    self.set_state(State::TimeWait);
                    self.timer.set_for_close(cx.now(), self.settings.time_wait);
                }
            }

            // ACK packets in LAST-ACK state change it to CLOSED.
            (State::LastAck, TcpControl::None) => {
                if ack_of_fin {
                    // Clear the remote endpoint, or we'll send an RST there.
                    self.set_state(State::Closed);
                    self.tuple = None;
                }
            }

            _ => {
                return ControlFlow::Break(None);
            }
        }
        ControlFlow::Continue(())
    }

    /// Takes a SYN in the LISTEN state: the socket moves to SYN-RECEIVED.
    fn open_from_listen(&mut self, cx: &mut Context, ip_repr: &IpRepr, repr: &TcpRepr<'_>) {
        self.negotiate_options(repr);

        let local = IpEndpoint::new(ip_repr.dst_addr(), repr.dst_port);
        let remote = IpEndpoint::new(ip_repr.src_addr(), repr.src_port);
        self.tuple = Some(Tuple { local, remote });
        self.local_seq_no = cx.initial_seq(local, remote);
        self.remote_seq_no = repr.seq_number + 1;
        self.remote_last_seq = self.local_seq_no;
        self.local_seq_max = self.local_seq_no;
        self.set_state(State::SynReceived);
        self.timer.set_for_idle(cx.now(), self.keep_alive);
    }

    /// Takes a SYN in the SYN-SENT state: a SYN|ACK moves the socket to
    /// ESTABLISHED, a SYN alone to SYN-RECEIVED.
    fn open_from_syn_sent(&mut self, repr: &TcpRepr<'_>) {
        self.negotiate_options(repr);

        // Our SYN may not have gone out yet; if not, the SYN|ACK is
        // still to send. The ACK below moves past a SYN it acknowledges.
        self.remote_seq_no = repr.seq_number + 1;
        self.remote_last_ack = Some(repr.seq_number);
        self.remote_win_end = Some(
            self.remote_seq_no
                + ((self.remote_last_win as usize) << self.remote_win_shift)
                    .min(self.rx_buffer.capacity()),
        );

        if repr.ack_number.is_some() {
            self.set_state(State::Established);
        } else {
            self.set_state(State::SynReceived);
        }
    }

    /// Takes the segment's window and acknowledgment: dequeues the
    /// `ack_len` acknowledged bytes and counts duplicate ACKs.
    fn take_ack(&mut self, now: Instant, repr: &TcpRepr<'_>, ack_len: usize, sent_syn: bool) {
        // RFC 1323: The window field (SEG.WND) in the header of every incoming segment, with the
        // exception of SYN segments, is left-shifted by Snd.Wind.Scale bits before updating SND.WND.
        let scale = match repr.control {
            TcpControl::Syn => 0,
            _ => self.remote_win_scale.unwrap_or(0),
        };
        let old_ack = repr.ack_number.is_some_and(|ack| ack < self.local_seq_no);
        let new_remote_win_len = if old_ack {
            self.remote_win_len
        } else {
            (repr.window_len as usize) << (scale as usize)
        };
        let is_duplicate_ack = self.is_duplicate_ack(repr, new_remote_win_len);
        let window_reopened = self.remote_win_len == 0 && new_remote_win_len != 0;
        self.remote_win_len = new_remote_win_len;

        self.congestion_controller
            .set_remote_window(new_remote_win_len);

        if ack_len > 0 {
            // Dequeue acknowledged octets.
            debug_assert!(self.tx_buffer.len() >= ack_len);

            self.tx_buffer.dequeue_allocated(ack_len);
        }

        let Some(ack_number) = repr.ack_number.filter(|_| !old_ack) else {
            return;
        };
        if is_duplicate_ack {
            self.local_rx_dup_acks = self.local_rx_dup_acks.saturating_add(1);
            if self.local_rx_dup_acks == 3 {
                self.timer.set_for_fast_retransmit();
            }
            self.congestion_controller.on_dup_ack(self.remote_mss);
        } else {
            self.local_rx_dup_acks = 0;
            self.local_rx_last_ack = Some(ack_number);
            self.rtte.on_ack(now, ack_number);
            self.congestion_controller.on_ack(ack_len);
        }

        if sent_syn && ack_number > self.local_seq_no {
            self.closed_before_syn_ack = false;
        }
        self.local_seq_no = ack_number;

        // Skip retransmissions of bytes already acknowledged.
        if self.remote_last_seq < self.local_seq_no {
            self.remote_last_seq = self.local_seq_no;
        }

        // Retry data the peer may have refused when its window closed.
        // Keep the running retransmission timer and congestion window.
        if window_reopened && !self.tx_buffer.is_empty() && self.local_seq_no < self.remote_last_seq
        {
            self.pending_fast_retransmit = true;
        }
    }

    /// Takes the segment's text, which starts `text.offset` bytes past
    /// `window_start`, and its FIN if `fin_taken`. Returns the ACK to send
    /// at once, if any.
    fn take_text(
        &mut self,
        cx: &Context,
        ip_repr: &IpRepr,
        repr: &TcpRepr<'_>,
        text: &Text<'_>,
        fin_taken: bool,
        window_start: TcpSeqNumber,
    ) -> Option<(IpRepr, TcpRepr<'static>)> {
        let (payload, payload_offset) = (text.payload, text.offset);
        let payload_len = payload.len();
        if payload_len == 0 {
            if fin_taken {
                self.assembler = Assembler::new();
                self.receive_fin(cx.now());
            }
            return text
                .dropped_probe
                .then(|| self.ack_reply(cx, ip_repr, repr));
        }

        let assembler_was_empty = self.assembler.is_empty();
        let retained = self.assembler.clone();

        // Try adding payload octets to the assembler.
        let Ok(contig_len) = self
            .assembler
            .add_then_remove_front(payload_offset, payload_len)
        else {
            return Some(self.ack_reply(cx, ip_repr, repr));
        };
        let contig_len = if fin_taken {
            self.assembler = Assembler::new();
            contig_len.min(payload_offset + payload_len)
        } else {
            contig_len
        };

        // Place payload octets into the buffer.
        if !self.retain_payload(payload_offset, payload, &retained) {
            self.assembler = retained;
            return Some(self.ack_reply(cx, ip_repr, repr));
        }

        if fin_taken {
            self.receive_fin(cx.now());
        }
        if contig_len != 0 {
            // Enqueue the contiguous data octets in front of the buffer, those
            // the segment options keep.
            let verdict = self.arrived(window_start, contig_len);

            if self.heed(verdict) {
                return None;
            }
        }

        self.delay_ack(cx.now(), ip_repr, repr);

        // Per RFC 5681, we should send an immediate ACK when either:
        //  1) an out-of-order segment is received, or
        //  2) a segment arrives that fills in all or part of a gap in sequence space.
        if !self.assembler.is_empty() || !assembler_was_empty {
            // Note that we change the transmitter state here.
            // This is fine because smoltcp assumes that it can always transmit zero or one
            // packets for every packet it receives.
            Some(self.ack_reply(cx, ip_repr, repr))
        } else {
            None
        }
    }

    /// Handles delayed ACKs after text arrived on a segment.
    fn delay_ack(&mut self, now: Instant, ip_repr: &IpRepr, repr: &TcpRepr<'_>) {
        if let Some(ack_delay) = self.ack_delay
            && self.ack_to_transmit()
        {
            self.ack_delay_timer = match self.ack_delay_timer {
                AckDelayTimer::Idle => AckDelayTimer::Waiting(now.checked_add(ack_delay)),
                AckDelayTimer::Waiting(_)
                    if self.immediate_ack_to_transmit(
                        ip_repr.payload_len() - TCP_HEADER_LEN - repr.payload.len(),
                    ) =>
                {
                    AckDelayTimer::Immediate
                }
                timer @ AckDelayTimer::Waiting(_) => timer,
                AckDelayTimer::Immediate => AckDelayTimer::Immediate,
            };
        }
    }

    fn retain_payload(&mut self, offset: usize, payload: &[u8], retained: &Assembler) -> bool {
        let Some(end) = offset.checked_add(payload.len()) else {
            return false;
        };
        let mut cursor = offset;
        for (start, next) in retained.iter_data().chain(core::iter::once((end, end))) {
            let until = start.min(end);
            if cursor < until {
                let Some(bytes) = payload.get(cursor - offset..until - offset) else {
                    return false;
                };
                if self.rx_buffer.write_unallocated(cursor, bytes) != bytes.len() {
                    return false;
                }
            }
            cursor = cursor.max(next).min(end);
            if cursor == end {
                break;
            }
        }
        true
    }

    /// Consumes the FIN's sequence number once all preceding text has
    /// been retained. Acknowledgement processing may already have moved
    /// FIN-WAIT-1 to FIN-WAIT-2 or SYN-RECEIVED to ESTABLISHED.
    fn receive_fin(&mut self, now: Instant) {
        let state = match self.state {
            State::Established => State::CloseWait,
            State::FinWait1 => State::Closing,
            State::FinWait2 => {
                self.timer.set_for_close(now, self.settings.time_wait);
                State::TimeWait
            }
            _ => return,
        };
        self.remote_seq_no += 1;
        self.rx_fin_received = true;
        self.set_state(state);
    }

    fn negotiate_options(&mut self, repr: &TcpRepr<'_>) {
        // A zero MSS leaves the default in place.
        if let Some(mss) = repr.max_seg_size.filter(|&mss| mss != 0) {
            self.remote_syn_mss = Some(mss);
            self.remote_mss = usize::from(mss.max(self.settings.minimum_mss).max(MIN_REMOTE_MSS));
            self.congestion_controller.set_mss(self.remote_mss);
        }
        self.remote_has_sack = repr.sack_permitted;
        self.remote_win_scale = repr.window_scale;
        if self.remote_win_scale.is_none() {
            self.remote_win_shift = 0;
        }
        if repr.timestamp.is_none() {
            self.timestamps_enabled = false;
        }
    }

    fn acknowledges_syn(&self, ack: TcpSeqNumber) -> bool {
        ack == self.local_seq_no + 1 && ack <= self.local_seq_max
    }

    fn update_ack_timer(&mut self, timestamp: Instant, ack_len: usize, ack_all: bool) {
        match self.timer {
            Timer::Retransmit { .. } | Timer::FastRetransmit => {
                if ack_all {
                    // RFC 6298: (5.2) ACK of all outstanding data turn off the retransmit timer.
                    self.timer.set_for_idle(timestamp, self.keep_alive);
                } else if ack_len > 0 {
                    // (5.3) ACK of new data in ESTABLISHED state restart the retransmit timer.
                    let rto = self.rtte.retransmission_timeout();
                    self.timer.set_for_retransmit(timestamp, rto);
                }
            }
            Timer::Idle { .. } => {
                // Accepted packets refresh the keep-alive timer.
                self.timer.set_for_idle(timestamp, self.keep_alive);
            }
            _ => {}
        }

        // Probe queued data without replacing an active retransmission timer.
        if self.remote_win_len == 0
            && !self.tx_buffer.is_empty()
            && (self.timer.is_idle() || self.timer.is_zero_window_probe() && ack_len > 0)
        {
            let delay = self.rtte.retransmission_timeout();

            self.timer.set_for_zero_window_probe(timestamp, delay);
        }
        if self.remote_win_len != 0 && self.timer.is_zero_window_probe() {
            self.timer.set_for_idle(timestamp, self.keep_alive);
        }
    }

    fn is_duplicate_ack(&self, repr: &TcpRepr<'_>, window: usize) -> bool {
        let Some(ack) = repr.ack_number else {
            return false;
        };
        let sack = self.remote_has_sack && repr.sack_ranges.iter().any(Option::is_some);
        repr.control.quash_psh() == TcpControl::None
            && repr.payload.is_empty()
            && !self.tx_buffer.is_empty()
            && ack == self.local_seq_no
            && ack < self.remote_last_seq
            && (sack || self.local_rx_last_ack == Some(ack))
            && (window == self.remote_win_len || sack && window != 0 && self.remote_win_len != 0)
    }

    /// Whether the socket waits for the remote endpoint to answer what it
    /// sent: its SYN or SYN-ACK, data, its FIN, or, with keep-alive on, a
    /// keep-alive. Only then does the timeout run, as
    /// [`set_timeout`](Socket::set_timeout) says. An idle connection
    /// with neither has no unacknowledged data (RFC 9293 section 3.9.1.2).
    const fn waits_for_answer(&self) -> bool {
        match self.state {
            State::SynSent
            | State::SynReceived
            | State::FinWait1
            | State::Closing
            | State::LastAck => true,
            State::Established | State::CloseWait => {
                !self.tx_buffer.is_empty() || self.keep_alive.is_some()
            }
            State::FinWait2 => self.keep_alive.is_some(),
            State::Listen | State::TimeWait | State::Closed => false,
        }
    }

    fn timed_out(&self, timestamp: Instant) -> bool {
        match (self.remote_last_ts, self.timeout) {
            (Some(remote_last_ts), Some(timeout)) => {
                self.waits_for_answer()
                    && remote_last_ts
                        .checked_add(timeout)
                        .is_some_and(|at| timestamp >= at)
            }
            (_, _) => false,
        }
    }

    fn seq_to_transmit(&self, cx: &Context) -> bool {
        // Fast retransmits should always send, even if later congestion checks would disallow
        if self.pending_fast_retransmit && !self.tx_buffer.is_empty() {
            return true;
        }

        let ip_header_len = match self.tuple.unwrap().local.addr {
            IpAddress::Ipv4(_) => crate::wire::IPV4_HEADER_LEN,

            IpAddress::Ipv6(_) => crate::wire::IPV6_HEADER_LEN,
        };

        // The effective max segment size, taking into account the options and the local and remote limits.
        let options_len = if self.timestamp_enabled() { 12 } else { 0 };

        let local_mss = cx.ip_mtu() - ip_header_len - TCP_HEADER_LEN;
        let effective_mss = local_mss.min(self.remote_mss).saturating_sub(options_len);

        // Have we sent data that hasn't been ACKed yet?
        let data_in_flight = self.remote_last_seq != self.local_seq_no;

        // If we want to send a SYN and we haven't done so, do it!
        if self.syn_unacked() && !data_in_flight {
            return true;
        }

        // max sequence number we can send.
        let max_send_seq =
            self.local_seq_no + core::cmp::min(self.remote_win_len, self.tx_buffer.len());

        // Max amount of octets we can send.
        let capped_send_seq = if max_send_seq >= self.remote_last_seq {
            max_send_seq - self.remote_last_seq
        } else {
            0
        };

        // compare max bytes allowed by cwnd with max bytes allowed by remote
        let max_send = capped_send_seq.min(self.cwnd_remaining());

        // Can we send at least 1 octet?
        let mut can_send = max_send != 0;
        // Can we send at least 1 full segment?
        let can_send_full = max_send >= effective_mss;

        // Do we have to send a FIN?
        let want_fin = match self.state {
            State::FinWait1 => true,
            State::Closing => true,
            State::LastAck => true,
            _ => false,
        };

        // If we're applying the Nagle algorithm we don't want to send more
        // until one of:
        // * There's no data in flight
        // * We can send a full packet
        // * We have all the data we'll ever send (we're closing send)
        if self.nagle && data_in_flight && !can_send_full && !want_fin {
            can_send = false;
        }

        // Can we actually send the FIN? We can send it if:
        // 1. We have unsent data that fits in the remote window.
        // 2. We have no unsent data.
        // This condition matches only if #2, because #1 is already covered by can_data and we're ORing them.
        let can_fin = want_fin && self.remote_last_seq == self.local_seq_no + self.tx_buffer.len();

        can_send || can_fin
    }

    fn delayed_ack_expired(&self, timestamp: Instant) -> bool {
        match self.ack_delay_timer {
            AckDelayTimer::Idle | AckDelayTimer::Immediate => true,
            AckDelayTimer::Waiting(t) => t.is_some_and(|at| at <= timestamp),
        }
    }

    fn ack_to_transmit(&self) -> bool {
        self.remote_last_ack.is_some_and(|remote_last_ack| {
            remote_last_ack < self.remote_seq_no + self.rx_buffer.len()
        })
    }

    /// Return whether to send ACK immediately due to the amount of unacknowledged data.
    ///
    /// RFC 9293 states "An ACK SHOULD be generated for at least every second full-sized segment or
    /// 2*RMSS bytes of new data (where RMSS is the MSS specified by the TCP endpoint receiving the
    /// segments to be acknowledged, or the default value if not specified) (SHLD-19)."
    ///
    fn immediate_ack_to_transmit(&self, options_len: usize) -> bool {
        self.remote_last_ack.is_some_and(|remote_last_ack| {
            // Options reduce a full segment's payload (RFC 6691 section 2).
            // Waiting for two unadjusted MSS values can stall a sender after
            // two full segments, contrary to RFC 5681 section 4.2.
            let threshold = self
                .remote_mss
                .saturating_sub(options_len)
                .max(1)
                .saturating_mul(usize::from(self.settings.ack_segments.max(1)));
            let threshold = threshold.saturating_sub(usize::from(self.settings.ack_inclusive));
            remote_last_ack + threshold < self.remote_seq_no + self.rx_buffer.len()
        })
    }

    /// Return whether we should send ACK immediately due to significant window updates.
    ///
    /// The world selects the growth ratio that warrants an update.
    ///
    /// Not before the handshake is done: a segment in SYN-SENT or
    /// SYN-RECEIVED repeats the SYN, whose window the world may set below
    /// the buffer (`Settings::syn_window`), and the larger window goes out
    /// with the first ACK after it.
    fn window_to_update(&self) -> bool {
        match self.state {
            State::Established | State::FinWait1 | State::FinWait2 => {
                let new_win = self.scaled_window();
                self.last_scaled_window().is_some_and(|last_win| {
                    new_win > 0 && new_win / self.settings.window_update_ratio.max(1) >= last_win
                })
            }
            _ => false,
        }
    }

    fn start_retransmit(&mut self, timestamp: Instant) {
        let probe_delay = self.rtte.retransmission_timeout();
        let in_flight = self.flight_size();
        if let Timer::Retransmit { .. } = self.timer {
            // An RTO restarts transmission at the oldest unacknowledged byte.
            self.congestion_controller.on_rto(in_flight);
            self.remote_last_seq = self.local_seq_no;
            self.rtte.on_rto();
        } else {
            // Fast retransmit resends only the oldest segment.
            self.congestion_controller.on_loss(in_flight);
            self.pending_fast_retransmit = true;
        }

        // Disarm the expired timer so a blocked sender does not spin.
        self.timer.set_for_idle(timestamp, self.keep_alive);
        if self.remote_win_len == 0 && !self.tx_buffer.is_empty() {
            self.remote_last_seq = self.local_seq_no;
            self.pending_fast_retransmit = false;
            self.timer = Timer::ZeroWindowProbe {
                expires_at: Some(timestamp),
                delay: probe_delay,
            };
        }
        self.rtte.on_retransmit();
    }

    /// Makes `repr` our SYN, or our SYN|ACK once the remote's SYN arrived.
    fn fill_syn(&self, repr: &mut TcpRepr<'_>) {
        repr.control = TcpControl::Syn;
        repr.seq_number = self.local_seq_no;
        // window len must NOT be scaled in SYNs.
        repr.window_len = if repr.timestamp.is_some() {
            self.settings
                .syn_window_with_timestamps
                .or(self.settings.syn_window)
        } else {
            self.settings.syn_window
        }
        .unwrap_or_else(|| u16::try_from(self.rx_buffer.window()).unwrap_or(u16::MAX));
        if self.state == State::SynSent {
            repr.ack_number = None;
            repr.window_scale = Some(self.remote_win_shift);
            repr.sack_permitted = true;
        } else {
            repr.sack_permitted = self.remote_has_sack;
            repr.window_scale = self.remote_win_scale.map(|_| self.remote_win_shift);
        }
    }

    /// Sends the segment the socket owes, if any, by handing it to `emit`.
    ///
    /// The socket's send state moves on only once `emit` takes the segment.
    ///
    /// # Errors
    ///
    /// Returns what `emit` returns when it refuses the segment. A refused
    /// retransmission is tried again when the retransmission timer next
    /// expires.
    pub fn dispatch<F, E>(&mut self, cx: &mut Context, emit: F) -> Result<(), E>
    where
        F: FnOnce(&mut Context, (IpRepr, TcpRepr<'_>)) -> Result<(), E>,
    {
        let Some(due) = self.due_to_send(cx) else {
            return Ok(());
        };
        let now = cx.now();
        let (mut ip_repr, mut repr) = self.empty_ack(due.tuple, now);
        let ControlFlow::Continue(text) = self.fill_control(cx, &ip_repr, &mut repr) else {
            return Ok(());
        };
        let mut is_zero_window_probe = false;
        if let Some(text) = text {
            if self.pending_fast_retransmit {
                repr.seq_number = self.local_seq_no;
            }
            repr.payload = self.tx_buffer.get_allocated(text.offset, text.size);
            is_zero_window_probe = text.zero_window_probe;
            // If we've sent everything we had in the buffer, follow it with the PSH or FIN
            // flags, depending on whether the transmit half of the connection is open.
            if text.offset + repr.payload.len() == self.tx_buffer.len() {
                self.end_text(&mut repr);
            }
        }

        // There might be more than one reason to send a packet. E.g. the keep-alive timer
        // has expired, and we also have data in transmit buffer. Since any packet that occupies
        // sequence space will elicit an ACK, we only need to send an explicit packet if we
        // couldn't fill the sequence space with anything.
        if repr.segment_len() == 0 {
            repr.seq_number = self.send_next();
        }
        let is_keep_alive = self.make_keep_alive(now, &mut repr);

        if repr.control == TcpControl::Syn {
            self.fill_syn_headers(cx, &mut ip_repr, &mut repr);
            repr.extra = &self.syn_options;
        } else if let (TcpControl::Rst, Some(options)) = (repr.control, &self.rst_options) {
            repr.extra = options;
        } else if let Some(options) = self.segment_options.as_mut() {
            let segment = (repr.control != TcpControl::Rst).then(|| Outgoing {
                seq: repr.seq_number.to_bits(),
                payload: if is_keep_alive { &[] } else { repr.payload },
                fin: repr.control == TcpControl::Fin,
                ack: repr.ack_number.map(TcpSeqNumber::to_bits),
            });
            write_segment_extra(options, segment.as_ref(), &mut self.segment_extra);
            repr.extra = &self.segment_extra;
        }

        // Advance send state only after the emitter accepts the packet.
        ip_repr.set_payload_len(repr.buffer_len());
        self.identify_ipv4(&mut ip_repr);
        let increment_id = !matches!(
            self.state,
            State::Listen | State::SynReceived | State::TimeWait
        ) && matches!(ip_repr, IpRepr::Ipv4(_));
        if let Err(error) = emit(cx, (ip_repr, repr)) {
            if due.retrying {
                self.remote_last_seq = due.previous_frontier;
                self.pending_fast_retransmit = false;
                self.timer
                    .set_for_retransmit(now, self.rtte.retransmission_timeout());
            }
            return Err(error);
        }
        if increment_id && let Some(id) = &mut self.ipv4_identification {
            *id = id.wrapping_add(1);
        }
        let sent = Sent {
            seq_number: repr.seq_number,
            segment_len: repr.segment_len(),
            ack_number: repr.ack_number,
            window_len: repr.window_len,
            is_zero_window_probe,
            is_keep_alive,
        };
        self.after_send(now, &sent);
        Ok(())
    }

    /// Runs the timers and says whether the socket has a segment to send:
    /// `None` if not.
    fn due_to_send(&mut self, cx: &Context) -> Option<Due> {
        let tuple = self.tuple?;
        let now = cx.now();
        if self.remote_last_ts.is_none() {
            // We get here in exactly two cases:
            //  1) This socket just transitioned into SYN-SENT.
            //  2) This socket had an empty transmit buffer and some data was added there.
            // Both are similar in that the socket has been quiet for an indefinite
            // period of time, it isn't anymore, and the local endpoint is talking.
            // So, we start counting the timeout not from the last received packet
            // but from the first transmitted one.
            self.remote_last_ts = Some(now);
        }

        let retrying = self.timer.should_retransmit(now);
        let previous_frontier = self.remote_last_seq;
        // Check if any state needs to be changed because of a timer.
        if self.timed_out(now) {
            // If a timeout expires, we should abort the connection.
            self.set_state(State::Closed);
        } else if self.timer.should_retransmit(now) {
            self.start_retransmit(now);
        }

        let should_send = self.seq_to_transmit(cx)
            || self.ack_to_transmit() && self.delayed_ack_expired(now)
            || self.window_to_update()
            || self.ack_asked
            || self.state == State::Closed
            || self.timer.should_keep_alive(now)
            || self.timer.should_zero_window_probe(now);
        if !should_send {
            if self.timer.should_close(now) {
                self.forget_connection();
            }
            return None;
        }
        Some(Due {
            tuple,
            retrying,
            previous_frontier,
        })
    }

    /// The IP header for a segment to the peer and the basic TCP
    /// representation, an empty ACK packet, which the caller adjusts to be
    /// more specific as needed.
    fn empty_ack(&self, tuple: Tuple, now: Instant) -> (IpRepr, TcpRepr<'static>) {
        // Construct the lowered IP representation.
        // We might need this to calculate the MSS, so do it early.
        let ip_repr = IpRepr::new(
            tuple.local.addr,
            tuple.remote.addr,
            IpProtocol::Tcp,
            0,
            self.hop_limit.unwrap_or(64),
        );
        let mut repr = TcpRepr {
            src_port: tuple.local.port,
            dst_port: tuple.remote.port,
            control: TcpControl::None,
            seq_number: self.remote_last_seq,
            ack_number: Some(self.remote_seq_no + self.rx_buffer.len()),
            window_len: self.scaled_window(),
            window_scale: None,
            max_seg_size: None,
            sack_permitted: false,
            sack_ranges: [None, None, None],
            extra: &[],
            layout: self.settings.layout,
            timestamp: TcpTimestampRepr::generate_reply_with_tsval(
                self.timestamp_generator(),
                self.last_remote_tsval,
                now,
            ),
            payload: &[],
        };
        if let Some(ts) = &mut repr.timestamp {
            ts.tsval = ts.tsval.wrapping_add(self.timestamp_offset);
        }
        (ip_repr, repr)
    }

    /// Sets the control flag the socket's state calls for, and says which
    /// text to send. `Break` if the state sends nothing.
    fn fill_control(
        &self,
        cx: &Context,
        ip_repr: &IpRepr,
        repr: &mut TcpRepr<'_>,
    ) -> ControlFlow<(), Option<TextToSend>> {
        match self.state {
            // We transmit an RST in the CLOSED state. If we ended up in the CLOSED state
            // with a specified endpoint, it means that the socket was aborted.
            State::Closed => {
                repr.control = TcpControl::Rst;
            }

            // We never transmit anything in the LISTEN state.
            State::Listen => return ControlFlow::Break(()),

            // We transmit a SYN in the SYN-SENT state.
            // We transmit a SYN|ACK in the SYN-RECEIVED state, and after a close there
            // until the remote acknowledges it.
            State::SynSent | State::SynReceived => self.fill_syn(repr),
            State::FinWait1 | State::Closing if self.closed_before_syn_ack => {
                self.fill_syn(repr);
            }

            // We transmit data in all states where we may have data in the buffer,
            // or the transmit half of the connection is still open.
            State::Established
            | State::FinWait1
            | State::Closing
            | State::CloseWait
            | State::LastAck => {
                return ControlFlow::Continue(Some(self.text_to_send(cx, ip_repr, repr)));
            }

            // In FIN-WAIT-2 and TIME-WAIT states we may only transmit ACKs for incoming data or FIN
            State::FinWait2 | State::TimeWait => {}
        }
        ControlFlow::Continue(None)
    }

    /// Which bytes of the transmit buffer to send: as many as the remote
    /// side can receive in this packet.
    fn text_to_send(&self, cx: &Context, ip_repr: &IpRepr, repr: &TcpRepr<'_>) -> TextToSend {
        // Maximum size we're allowed to send. This can be limited by 4 factors:
        // 1. remote window
        // 2. MSS the remote is willing to accept, probably determined by their MTU
        // 3. MSS we can send, determined by our MTU.
        // 4. Our congestion window
        let room = self
            .segment_options
            .as_ref()
            .map_or(0, |o| o.room().min(SEGMENT_OPTIONS_ROOM));
        let options_len = repr.header_len() - TCP_HEADER_LEN + room;
        let local_mss = cx.ip_mtu() - ip_repr.header_len() - TCP_HEADER_LEN;
        let effective_mss = local_mss.min(self.remote_mss).saturating_sub(options_len);

        if self.pending_fast_retransmit {
            return TextToSend {
                offset: 0,
                size: effective_mss.min(self.tx_buffer.len()),
                zero_window_probe: false,
            };
        }

        // Right edge of window, ie the max sequence number we're allowed to send.
        let win_right_edge = self.local_seq_no + self.remote_win_len;

        // Max amount of octets we're allowed to send according to the remote window.
        let mut win_limit = if win_right_edge >= self.remote_last_seq {
            win_right_edge - self.remote_last_seq
        } else {
            // This can happen if we've sent some data and later the remote side
            // has shrunk its window so that data is no longer inside the window.
            // This should be very rare and is strongly discouraged by the RFCs,
            // but it does happen in practice.
            // http://www.tcpipguide.com/free/t_TCPWindowManagementIssues.htm
            0
        };

        // To send a zero-window-probe, force the window limit to at least 1 byte.
        let zero_window_probe = win_limit == 0 && self.timer.should_zero_window_probe(cx.now());
        if zero_window_probe {
            win_limit = 1;
        }

        let size = if zero_window_probe {
            // Zero-window probes are exempt from the congestion window: they
            // are sent precisely when normal transmission is impossible, and
            // an empty segment elicits no reply, so capping the probe to a
            // zero length would stall the connection if a window update from
            // the remote got lost.
            win_limit.min(effective_mss)
        } else {
            win_limit.min(effective_mss).min(self.cwnd_remaining())
        };
        TextToSend {
            offset: self.flight_size(),
            size,
            zero_window_probe,
        }
    }

    /// Marks the segment that sends the last byte of the transmit buffer:
    /// with a FIN once the transmit half is closed, else with a PSH if it
    /// carries data.
    const fn end_text(&self, repr: &mut TcpRepr<'_>) {
        match self.state {
            State::FinWait1 | State::LastAck | State::Closing => {
                repr.control = TcpControl::Fin;
            }
            State::Established | State::CloseWait if !repr.payload.is_empty() => {
                repr.control = TcpControl::Psh;
            }
            _ => (),
        }
    }

    /// Makes `repr` a keep-alive if the keep-alive timer expired and it
    /// carries nothing else, and says whether it did.
    fn make_keep_alive(&self, now: Instant, repr: &mut TcpRepr<'_>) -> bool {
        if !(self.timer.should_keep_alive(now) && repr.is_empty()) {
            return false;
        }
        repr.seq_number = repr.seq_number - 1;
        repr.payload = match self.settings.keep_alive_payload {
            KeepAlivePayload::Empty => &[],
            KeepAlivePayload::OneByte => b"\x00",
        };
        true
    }

    /// Fills the headers of a SYN or SYN-ACK: the IPv4 options set for it
    /// and the MSS option.
    fn fill_syn_headers(&self, cx: &Context, ip_repr: &mut IpRepr, repr: &mut TcpRepr<'_>) {
        if let IpRepr::Ipv4(ip) = ip_repr {
            ip.options = self.syn_ipv4_options;
            ip.wire_dst = self.syn_ipv4_destination;
        }
        // Fill the MSS option. See RFC 6691 for an explanation of this calculation.
        let interface = cx.ip_mtu()
            - if matches!(ip_repr, IpRepr::Ipv4(_)) {
                20
            } else {
                40
            }
            - TCP_HEADER_LEN;
        repr.max_seg_size = Some(match self.syn_mss {
            // The option holds 16 bits: a larger interface advertises the most it can.
            SynMss::Interface => u16::try_from(interface).unwrap_or(u16::MAX),
            SynMss::Fixed(mss) => mss,
            SynMss::Peer { max } => self.remote_syn_mss.map_or(max, |mss| mss.min(max)),
        });
    }

    /// Moves the send state on once a segment went out.
    fn after_send(&mut self, now: Instant, sent: &Sent) {
        self.pending_fast_retransmit = false;
        self.local_seq_max = self.local_seq_max.max(sent.seq_number + sent.segment_len);

        // We've sent something, whether useful data or a keep-alive packet, so rewind
        // the keep-alive timer.
        self.timer.rewind_keep_alive(now, self.keep_alive);

        self.ack_delay_timer = AckDelayTimer::Idle;
        self.ack_asked = false;

        // Leave the rest of the state intact if sending a zero-window probe.
        if sent.is_zero_window_probe {
            self.timer.rewind_zero_window_probe(now);
            return;
        }

        // Leave the rest of the state intact if sending a keep-alive packet, since those
        // carry a fake segment.
        if sent.is_keep_alive {
            return;
        }

        // We've sent a packet successfully, so we can update the internal state now.
        // Use max() so a fast-retransmit segment (whose seq_number is local_seq_no, well
        // behind the current frontier) doesn't rewind the tracked "highest sent" sequence.
        // A segment with no sequence space sits at `send_next()` and moves nothing.
        let segment_end = sent.seq_number + sent.segment_len;
        self.remember_window(sent.ack_number, sent.window_len);

        if sent.segment_len > 0 {
            self.remote_last_seq = self.remote_last_seq.max(segment_end);
            self.rtte.on_send(now, segment_end);
        }

        if sent.segment_len > 0 && !self.timer.is_retransmit() {
            // RFC 6298 (5.1) Every time a packet containing data is sent (including a
            // retransmission), if the timer is not running, start it running
            // so that it will expire after RTO seconds.
            let rto = self.rtte.retransmission_timeout();
            self.timer.set_for_retransmit(now, rto);
        }

        if self.state == State::Closed {
            // When aborting a connection, forget about it after sending a single RST packet.
            self.tuple = None;
        }
    }

    /// When [`dispatch`](Self::dispatch) next has something to send.
    #[allow(clippy::if_same_then_else)]
    pub fn poll_at(&self, cx: &mut Context) -> PollAt {
        // The logic here mirrors the beginning of dispatch() closely.
        if self.tuple.is_none() {
            // No one to talk to, nothing to transmit.
            PollAt::Ingress
        } else if self.remote_last_ts.is_none() {
            // Socket stopped being quiet recently, we need to acquire a timestamp.
            PollAt::Now
        } else if self.state == State::Closed {
            // Socket was aborted, we have an RST packet to transmit.
            PollAt::Now
        } else if self.seq_to_transmit(cx) {
            // We have a data or flag packet to transmit.
            PollAt::Now
        } else if self.window_to_update() {
            // The receive window has been raised significantly.
            PollAt::Now
        } else if self.ack_asked {
            // The segment options asked for an ACK.
            PollAt::Now
        } else {
            let want_ack = self.ack_to_transmit();

            let delayed_ack_poll_at = match (want_ack, self.ack_delay_timer) {
                (false, _) => PollAt::Ingress,
                (true, AckDelayTimer::Idle | AckDelayTimer::Immediate) => PollAt::Now,
                (true, AckDelayTimer::Waiting(t)) => t.map_or(PollAt::Ingress, PollAt::Time),
            };

            let timeout_poll_at = match (self.remote_last_ts, self.timeout) {
                // If we're waiting for an answer, we need to poll at the moment
                // when the timeout would expire.
                (Some(remote_last_ts), Some(timeout)) if self.waits_for_answer() => remote_last_ts
                    .checked_add(timeout)
                    .map_or(PollAt::Ingress, PollAt::Time),
                // Otherwise we have no timeout.
                (_, _) => PollAt::Ingress,
            };

            // We wait for the earliest of our timers to fire.
            *[self.timer.poll_at(), timeout_poll_at, delayed_ack_poll_at]
                .iter()
                .min()
                .unwrap_or(&PollAt::Ingress)
        }
    }
}

impl<'a, O> Socket<'a, O> {
    /// Moves every retained instant with the caller's clock.
    pub fn shift_times(&mut self, mut shift: impl FnMut(Instant) -> Instant) {
        match &mut self.timer {
            Timer::Idle { keep_alive_at } => *keep_alive_at = keep_alive_at.map(&mut shift),
            Timer::Retransmit { expires_at }
            | Timer::ZeroWindowProbe { expires_at, .. }
            | Timer::Close { expires_at } => *expires_at = expires_at.map(&mut shift),
            Timer::FastRetransmit => {}
        }
        if let Some((at, _)) = &mut self.rtte.timestamp {
            *at = shift(*at);
        }
        if let AckDelayTimer::Waiting(at) = &mut self.ack_delay_timer {
            *at = at.map(&mut shift);
        }
        self.remote_last_ts = self.remote_last_ts.map(&mut shift);
        self.challenge_ack_timer = shift(self.challenge_ack_timer);
    }

    /// Changes the option type only while no options are installed.
    ///
    /// # Errors
    ///
    /// [`ConnectError::InvalidState`] if segment options are set.
    pub fn with_options<P>(self, options: Option<P>) -> Result<Socket<'a, P>, ConnectError> {
        if self.segment_options.is_some() {
            return Err(ConnectError::InvalidState);
        }
        Ok(Socket {
            state: self.state,
            timer: self.timer,
            rtte: self.rtte,
            assembler: self.assembler,
            rx_buffer: self.rx_buffer,
            rx_fin_received: self.rx_fin_received,
            tx_buffer: self.tx_buffer,
            timeout: self.timeout,
            keep_alive: self.keep_alive,
            hop_limit: self.hop_limit,
            syn_mss: self.syn_mss,
            remote_syn_mss: self.remote_syn_mss,
            listen_endpoint: self.listen_endpoint,
            tuple: self.tuple,
            local_seq_no: self.local_seq_no,
            remote_seq_no: self.remote_seq_no,
            remote_last_seq: self.remote_last_seq,
            local_seq_max: self.local_seq_max,
            remote_last_ack: self.remote_last_ack,
            remote_last_win: self.remote_last_win,
            remote_win_end: self.remote_win_end,
            remote_win_shift: self.remote_win_shift,
            remote_win_len: self.remote_win_len,
            remote_win_scale: self.remote_win_scale,
            remote_has_sack: self.remote_has_sack,
            remote_mss: self.remote_mss,
            remote_last_ts: self.remote_last_ts,
            local_rx_last_seq: self.local_rx_last_seq,
            local_rx_last_ack: self.local_rx_last_ack,
            local_rx_dup_acks: self.local_rx_dup_acks,
            pending_fast_retransmit: self.pending_fast_retransmit,
            closed_before_syn_ack: self.closed_before_syn_ack,
            ack_delay: self.ack_delay,
            ack_delay_timer: self.ack_delay_timer,
            challenge_ack_timer: self.challenge_ack_timer,
            nagle: self.nagle,
            congestion_controller: self.congestion_controller,
            tsval_generator: self.tsval_generator,
            timestamps_enabled: self.timestamps_enabled,
            timestamp_offset: self.timestamp_offset,
            ipv4_identification: self.ipv4_identification,
            settings: self.settings,
            last_remote_tsval: self.last_remote_tsval,
            syn_options: self.syn_options,
            syn_ipv4_options: self.syn_ipv4_options,
            syn_ipv4_destination: self.syn_ipv4_destination,
            segment_options: options,
            segment_extra: self.segment_extra,
            ack_asked: self.ack_asked,
            rst_options: self.rst_options,
        })
    }
}

/// The absence of segment options.
///
/// Its field is private and this crate never makes one, so a socket of
/// this type never has segment options set. Were it set, it would add no
/// options and take every segment as usual.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct NoSegments(());

impl SegmentOptions for NoSegments {
    fn room(&self) -> usize {
        0
    }
    fn sent(&mut self, _: &Outgoing<'_>, _: &mut Vec<u8>) {}
    fn received(&mut self, _: &Incoming<'_>) -> Verdict {
        Verdict::Take
    }
}
