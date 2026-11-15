use core::fmt::Display;

use core::{fmt, mem};

use crate::iface::Context;
use crate::socket::PollAt;
use crate::storage::Assembler;
use crate::time::{Duration, Instant};
use crate::wire::{
    IpAddress, IpEndpoint, IpListenEndpoint, IpProtocol, IpRepr, TCP_HEADER_LEN,
    TCP_OPTIONS_MAX_LEN, TcpControl, TcpOption, TcpOptions, TcpRepr, TcpSeqNumber,
    TcpTimestampGenerator, TcpTimestampRepr,
};

mod reno;
mod rx;
mod tx;
use self::rx::RxStore;
pub use self::rx::SEGMENTS;
use self::tx::TxStore;
pub use self::tx::{HEADROOM, Piece};
use fictionet_buf::Stream;
use fictionet_core::{AccountId, Backing, Buffer, Fork, Mem};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DispatchMode {
    All,
    Control,
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum ListenError {
    InvalidState,
}

impl Display for ListenError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match *self {
            ListenError::InvalidState => write!(f, "invalid state"),
        }
    }
}

impl core::error::Error for ListenError {}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum ConnectError {
    InvalidState,
    Unaddressable,
}

impl Display for ConnectError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match *self {
            ConnectError::InvalidState => write!(f, "invalid state"),
            ConnectError::Unaddressable => write!(f, "unaddressable destination"),
        }
    }
}

impl core::error::Error for ConnectError {}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum SendError {
    InvalidState,
    Full,
}

impl Display for SendError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match *self {
            SendError::InvalidState => write!(f, "invalid state"),
            SendError::Full => write!(f, "no room"),
        }
    }
}

impl core::error::Error for SendError {}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum RecvError {
    InvalidState,
    Finished,
}

impl Display for RecvError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match *self {
            RecvError::InvalidState => write!(f, "invalid state"),
            RecvError::Finished => write!(f, "operation finished"),
        }
    }
}

impl core::error::Error for RecvError {}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum SynOptionsError {
    TooLong,
    Unreadable,
}

impl Display for SynOptionsError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match *self {
            SynOptionsError::TooLong => write!(f, "options do not fit in a SYN"),
            SynOptionsError::Unreadable => write!(f, "an option would not read back as written"),
        }
    }
}

impl core::error::Error for SynOptionsError {}

pub fn encode_options(options: &[TcpOption]) -> Result<Vec<u8>, SynOptionsError> {
    encode_options_within(options, SYN_OPTIONS_ROOM)
}

pub fn encode_options_within(
    options: &[TcpOption],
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
        .map(|o| o.ok())
        .eq(options.iter().map(|&o| Some(o)))
    {
        return Err(SynOptionsError::Unreadable);
    }
    Ok(encoded)
}

pub const SYN_OPTIONS_ROOM: usize = TCP_OPTIONS_MAX_LEN - 20;

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum State {
    Closed,
    Listen,
    SynSent,
    SynReceived,
    Established,
    FinWait1,
    FinWait2,
    CloseWait,
    Closing,
    LastAck,
    TimeWait,
}

const RTTE_INITIAL_RTO: u32 = 1000;

const RTTE_MIN_MARGIN: u32 = 5;

const RTTE_K: u32 = 4;

const RTTE_MIN_RTO: u32 = 1000;

const RTTE_MAX_RTO: u32 = 60_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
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
    fn retransmission_timeout(&self) -> Duration {
        Duration::from_micros(u64::from(self.rto) * 1000)
    }

    fn sample(&mut self, new_rtt: u32) {
        if self.have_measurement {
            let diff = self.srtt.abs_diff(new_rtt) as u64;
            self.rttvar = (self.rttvar as u64 * 3 + diff).div_ceil(4) as u32;
            self.srtt = (self.srtt as u64 * 7 + new_rtt as u64).div_ceil(8) as u32;
        } else {
            self.have_measurement = true;
            self.srtt = new_rtt;
            self.rttvar = new_rtt / 2;
        }

        let margin = (RTTE_MIN_MARGIN as u64).max(self.rttvar as u64 * RTTE_K as u64);
        self.rto =
            (self.srtt as u64 + margin).clamp(RTTE_MIN_RTO as u64, RTTE_MAX_RTO as u64) as u32;

        self.rto_count = 0;
    }

    fn on_send(&mut self, timestamp: Instant, seq: TcpSeqNumber) {
        if self
            .max_seq_sent
            .map(|max_seq_sent| seq > max_seq_sent)
            .unwrap_or(true)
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

    fn on_retransmit(&mut self) {
        self.timestamp = None;
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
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
    fn new() -> Timer {
        Timer::Idle {
            keep_alive_at: None,
        }
    }

    fn should_keep_alive(&self, timestamp: Instant) -> bool {
        match *self {
            Timer::Idle {
                keep_alive_at: Some(keep_alive_at),
            } if timestamp >= keep_alive_at => true,
            _ => false,
        }
    }

    fn should_retransmit(&self, timestamp: Instant) -> bool {
        match *self {
            Timer::Retransmit {
                expires_at: Some(expires_at),
            } if timestamp >= expires_at => true,
            Timer::FastRetransmit => true,
            _ => false,
        }
    }

    fn should_close(&self, timestamp: Instant) -> bool {
        match *self {
            Timer::Close {
                expires_at: Some(expires_at),
            } if timestamp >= expires_at => true,
            _ => false,
        }
    }

    fn should_zero_window_probe(&self, timestamp: Instant) -> bool {
        match *self {
            Timer::ZeroWindowProbe {
                expires_at: Some(expires_at),
                ..
            } if timestamp >= expires_at => true,
            _ => false,
        }
    }

    fn poll_at(&self) -> PollAt {
        match *self {
            Timer::Idle {
                keep_alive_at: Some(keep_alive_at),
            } => PollAt::Time(keep_alive_at),
            Timer::Idle {
                keep_alive_at: None,
            } => PollAt::Ingress,
            Timer::ZeroWindowProbe { expires_at, .. } => {
                expires_at.map_or(PollAt::Ingress, PollAt::Time)
            }
            Timer::Retransmit { expires_at, .. } => {
                expires_at.map_or(PollAt::Ingress, PollAt::Time)
            }
            Timer::FastRetransmit => PollAt::Now,
            Timer::Close { expires_at } => expires_at.map_or(PollAt::Ingress, PollAt::Time),
        }
    }

    fn set_for_idle(&mut self, timestamp: Instant, interval: Option<Duration>) {
        *self = Timer::Idle {
            keep_alive_at: interval.and_then(|interval| timestamp.checked_add(interval)),
        }
    }

    fn set_keep_alive(&mut self) {
        if let Timer::Idle { keep_alive_at } = self
            && keep_alive_at.is_none()
        {
            *keep_alive_at = Some(Instant::ZERO)
        }
    }

    fn rewind_keep_alive(&mut self, timestamp: Instant, interval: Option<Duration>) {
        if let Timer::Idle { keep_alive_at } = self {
            *keep_alive_at = interval.and_then(|interval| timestamp.checked_add(interval))
        }
    }

    fn set_for_retransmit(&mut self, timestamp: Instant, delay: Duration) {
        match *self {
            Timer::Idle { .. }
            | Timer::FastRetransmit
            | Timer::Retransmit { .. }
            | Timer::ZeroWindowProbe { .. } => {
                *self = Timer::Retransmit {
                    expires_at: timestamp.checked_add(delay),
                }
            }
            Timer::Close { .. } => (),
        }
    }

    fn set_for_fast_retransmit(&mut self) {
        *self = Timer::FastRetransmit
    }

    fn set_for_close(&mut self, timestamp: Instant, delay: Duration) {
        *self = Timer::Close {
            expires_at: timestamp.checked_add(delay),
        }
    }

    fn set_for_zero_window_probe(&mut self, timestamp: Instant, delay: Duration) {
        *self = Timer::ZeroWindowProbe {
            expires_at: timestamp.checked_add(delay),
            delay,
        }
    }

    fn rewind_zero_window_probe(&mut self, timestamp: Instant) {
        if let Timer::ZeroWindowProbe { mut delay, .. } = *self {
            let limit = Duration::from_micros(u64::from(RTTE_MAX_RTO) * 1000);
            delay = delay.checked_mul(2).unwrap_or(limit).min(limit);
            *self = Timer::ZeroWindowProbe {
                expires_at: timestamp.checked_add(delay),
                delay,
            }
        }
    }

    fn is_idle(&self) -> bool {
        matches!(self, Timer::Idle { .. })
    }

    fn is_zero_window_probe(&self) -> bool {
        matches!(self, Timer::ZeroWindowProbe { .. })
    }

    fn is_retransmit(&self) -> bool {
        matches!(self, Timer::Retransmit { .. } | Timer::FastRetransmit)
    }
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
enum AckDelayTimer {
    Idle,
    Waiting(Option<Instant>),
    Immediate,
}

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
struct Tuple {
    local: IpEndpoint,
    remote: IpEndpoint,
}

#[derive(Debug, Fork)]
pub struct Socket<O = NoSegments> {
    account: AccountId,
    state: State,
    timer: Timer,
    rtte: RttEstimator,
    assembler: Assembler,
    #[fork]
    rx: RxStore,
    rx_fin_received: bool,
    #[fork]
    tx: TxStore,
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

    challenge_ack_timer: Option<Instant>,

    nagle: bool,

    congestion_controller: reno::Reno,

    tsval_generator: Option<TcpTimestampGenerator>,
    timestamps_enabled: bool,
    timestamp_offset: u32,
    ipv4_identification: Option<u16>,
    settings: Settings,

    last_remote_tsval: u32,

    syn_options: [u8; TCP_OPTIONS_MAX_LEN],
    syn_options_len: usize,
    syn_ipv4_options: crate::wire::Ipv4OptionBytes,
    syn_ipv4_destination: Option<core::net::Ipv4Addr>,

    #[fork]
    segment_options: Option<O>,

    ack_asked: bool,
    rst_options: Option<([u8; TCP_OPTIONS_MAX_LEN], usize)>,
}

const DEFAULT_MSS: usize = 536;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum KeepAlivePayload {
    Empty,
    OneByte,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum SynMss {
    #[default]
    Interface,
    Fixed(u16),
    Peer {
        max: u16,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Settings {
    pub layout: crate::wire::OptionLayout,
    pub syn_window: Option<u16>,
    pub syn_window_with_timestamps: Option<u16>,
    pub window_scale: Option<u8>,
    pub time_wait: Duration,
    pub repeat_syn_ack: bool,
    pub minimum_mss: u16,
    pub ack_segments: u8,
    pub ack_inclusive: bool,
    pub window_update_ratio: u16,
    pub challenge_ack_interval: Duration,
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
            minimum_mss: MIN_REMOTE_MSS as u16,
            ack_segments: 2,
            ack_inclusive: true,
            window_update_ratio: 2,
            challenge_ack_interval: Duration::from_micros(1_000_000),
            keep_alive_payload: KeepAlivePayload::OneByte,
        }
    }
}

const MIN_REMOTE_MSS: usize = TCP_OPTIONS_MAX_LEN + 1;

pub const SEGMENT_OPTIONS_ROOM: usize = TCP_OPTIONS_MAX_LEN - 12;

#[derive(Debug, Clone, Copy)]
pub struct Outgoing<'a> {
    pub seq: u32,
    pub payload: &'a [u8],
    pub fin: bool,
    pub ack: Option<u32>,
}

#[derive(Debug, Clone, Copy)]
pub struct Incoming<'a> {
    pub seq: u32,
    pub payload: &'a [u8],
    pub fin: bool,
    pub options: &'a [u8],
}

pub trait SegmentOptions: Send + fmt::Debug {
    fn room(&self) -> usize;

    fn sent(&mut self, segment: &Outgoing<'_>, out: &mut Vec<u8>);

    fn received(&mut self, segment: &Incoming<'_>) -> Verdict;

    fn arrived<B: Backing>(
        &mut self,
        seq: u32,
        data: &mut Option<Buffer>,
        room: usize,
        account: AccountId,
        mem: &mut Mem<B>,
    ) -> Verdict {
        let _ = (seq, data, room, account, mem);
        Verdict::Take
    }

    fn drain<B: Backing>(
        &mut self,
        data: &mut Option<Buffer>,
        room: usize,
        account: AccountId,
        mem: &mut Mem<B>,
    ) -> Verdict {
        let _ = (data, room, account, mem);
        Verdict::Take
    }

    fn reset(&mut self, out: &mut Vec<u8>) {
        let _ = out;
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    Take,
    Acknowledge,
    Reset(Vec<u8>),
}

impl Verdict {
    fn and(self, then: Verdict) -> Verdict {
        match (self, then) {
            (reset @ Verdict::Reset(_), _) | (_, reset @ Verdict::Reset(_)) => reset,
            (Verdict::Acknowledge, _) | (_, Verdict::Acknowledge) => Verdict::Acknowledge,
            (Verdict::Take, Verdict::Take) => Verdict::Take,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Fork)]
pub enum NoSegments {}

impl SegmentOptions for NoSegments {
    fn room(&self) -> usize {
        match *self {}
    }

    fn sent(&mut self, _: &Outgoing<'_>, _: &mut Vec<u8>) {
        match *self {}
    }

    fn received(&mut self, _: &Incoming<'_>) -> Verdict {
        match *self {}
    }
}

fn check_received<B: Backing, O: SegmentOptions>(
    options: &mut O,
    data: &mut Option<Buffer>,
    room: usize,
    account: AccountId,
    mem: &mut Mem<B>,
    mut verdict: Verdict,
) -> Verdict {
    if data
        .as_ref()
        .is_some_and(|buffer| buffer.len() > room || !mem.adopt(buffer, account))
        && !matches!(verdict, Verdict::Reset(_))
    {
        let mut reset = Vec::new();
        options.reset(&mut reset);
        verdict = Verdict::Reset(reset);
    }
    if matches!(verdict, Verdict::Reset(_))
        && let Some(buffer) = data.take()
    {
        mem.free(buffer);
    }
    verdict
}

impl Socket {
    fn reply(ip_repr: &IpRepr, repr: &TcpRepr) -> (IpRepr, TcpRepr<'static>) {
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

    pub fn rst_reply(ip_repr: &IpRepr, repr: &TcpRepr) -> (IpRepr, TcpRepr<'static>) {
        let (ip_reply_repr, mut reply_repr) = Self::reply(ip_repr, repr);

        reply_repr.control = TcpControl::Rst;
        reply_repr.seq_number = repr.ack_number.unwrap_or_default();
        if repr.ack_number.is_none() {
            reply_repr.ack_number = Some(repr.seq_number + repr.segment_len());
        }

        (ip_reply_repr, reply_repr)
    }

    pub fn rst_reply_with<'a>(
        ip_repr: &IpRepr,
        repr: &TcpRepr,
        options: &'a [u8],
    ) -> (IpRepr, TcpRepr<'a>) {
        let (mut ip_reply_repr, mut reply_repr) = Self::rst_reply(ip_repr, repr);
        reply_repr.extra = options;
        ip_reply_repr.set_payload_len(reply_repr.buffer_len());
        (ip_reply_repr, reply_repr)
    }
}

impl<O: SegmentOptions> Socket<O> {
    pub fn stored(&self) -> impl Iterator<Item = &Buffer> {
        self.rx.chunks().chain(self.tx.chunks())
    }

    pub fn new<B: Backing>(
        rx_capacity: usize,
        tx_capacity: usize,
        account: AccountId,
        mem: &mut Mem<B>,
    ) -> Option<Socket<O>> {
        if rx_capacity > (1 << 30)
            || tx_capacity > (1 << 30)
            || !mem.charge(account, mem::size_of::<Self>())
        {
            return None;
        }
        let rx = RxStore::new(rx_capacity, account);
        let tx = TxStore::new(tx_capacity, account);
        let rx_cap_log2 = usize::BITS as usize - rx_capacity.leading_zeros() as usize;
        Some(Socket {
            account,
            state: State::Closed,
            timer: Timer::new(),
            rtte: RttEstimator::default(),
            assembler: Assembler::new(),
            tx,
            rx,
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
            remote_win_shift: rx_cap_log2.saturating_sub(16).min(14) as u8,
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
            challenge_ack_timer: Some(Instant::ZERO),
            nagle: true,
            tsval_generator: None,
            timestamps_enabled: true,
            timestamp_offset: 0,
            ipv4_identification: None,
            settings: Settings::default(),
            last_remote_tsval: 0,
            congestion_controller: reno::Reno::new(),
            syn_options: [0; TCP_OPTIONS_MAX_LEN],
            syn_options_len: 0,
            syn_ipv4_options: crate::wire::Ipv4OptionBytes::EMPTY,
            syn_ipv4_destination: None,
            segment_options: None,
            ack_asked: false,
            rst_options: None,
        })
    }
    pub fn dispose<B: Backing>(mut self, mem: &mut Mem<B>) {
        self.rx.clear(mem);
        self.tx.clear(mem);
        mem.release(self.account, mem::size_of::<Self>());
    }

    pub fn set_tsval_generator(&mut self, generator: Option<TcpTimestampGenerator>) {
        self.tsval_generator = generator;
        self.timestamps_enabled = true;
    }

    pub fn set_syn_mss(&mut self, mss: SynMss) {
        self.syn_mss = mss;
    }

    pub fn set_settings(&mut self, settings: Settings) {
        self.settings = settings;
        if let Some(scale) = settings.window_scale {
            self.remote_win_shift = scale.min(14);
        }
    }

    pub fn set_timestamp_offset(&mut self, offset: u32) {
        self.timestamp_offset = offset;
    }

    pub fn set_ipv4_identification(&mut self, initial: u16) {
        self.ipv4_identification = Some(initial);
    }

    fn identify_ipv4(&self, ip: &mut IpRepr) {
        if !matches!(
            self.state,
            State::Listen | State::SynReceived | State::TimeWait
        ) && let (Some(id), IpRepr::Ipv4(ip)) = (self.ipv4_identification, ip)
        {
            ip.identification = id;
        }
    }

    fn advance_ipv4_identification(&mut self, ip: &IpRepr) {
        if !matches!(
            self.state,
            State::Listen | State::SynReceived | State::TimeWait
        ) && matches!(ip, IpRepr::Ipv4(_))
            && let Some(id) = &mut self.ipv4_identification
        {
            *id = id.wrapping_add(1);
        }
    }

    pub fn restore_cookie_options(
        &mut self,
        scale: Option<u8>,
        sack: bool,
        timestamp: Option<(TcpTimestampGenerator, u32, u32)>,
    ) {
        self.remote_win_scale = scale.map(|s| s.min(14));
        self.remote_win_shift = if scale.is_some() {
            self.settings.window_scale.unwrap_or_else(|| {
                (usize::BITS - self.rx.capacity().leading_zeros())
                    .saturating_sub(16)
                    .min(14) as u8
            })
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
        let window = window.unwrap_or_else(|| u16::try_from(self.rx.window()).unwrap_or(u16::MAX));
        self.remote_win_end = Some(self.remote_seq_no + usize::from(window));
        self.remote_last_win = window >> self.remote_win_shift;

        if let Some((generator, offset, remote)) = timestamp {
            self.tsval_generator = Some(generator);
            self.timestamps_enabled = true;
            self.timestamp_offset = offset;
            self.last_remote_tsval = remote;
        }
    }

    pub fn timestamp_enabled(&self) -> bool {
        self.timestamp_generator().is_some()
    }

    fn timestamp_generator(&self) -> Option<TcpTimestampGenerator> {
        self.tsval_generator.filter(|_| self.timestamps_enabled)
    }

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

    pub fn set_syn_options(&mut self, options: &[TcpOption]) -> Result<(), SynOptionsError> {
        let encoded = encode_options(options)?;
        let Some(place) = self.syn_options.get_mut(..encoded.len()) else {
            return Err(SynOptionsError::TooLong);
        };
        place.copy_from_slice(&encoded);
        self.syn_options_len = encoded.len();
        Ok(())
    }

    pub fn set_segment_options(&mut self, options: O) {
        self.segment_options = Some(options);
    }

    pub fn process_handshake_data<B: Backing>(
        &mut self,
        seq: u32,
        options: &[u8],
        mem: &mut Mem<B>,
    ) {
        let Some(hook) = self.segment_options.as_mut() else {
            return;
        };
        let mut at = seq;
        let mut verdict = Verdict::Take;
        let mut shown = false;
        for buffer in self.rx.unread() {
            verdict = verdict.and(hook.received(&Incoming {
                seq: at,
                payload: mem.bytes(buffer),
                fin: false,
                options,
            }));
            shown = true;
            at = at.wrapping_add(buffer.len() as u32);
            if matches!(verdict, Verdict::Reset(_)) {
                break;
            }
        }
        if !shown {
            verdict = hook.received(&Incoming {
                seq,
                payload: &[],
                fin: false,
                options,
            });
        }
        if self.heed(verdict, mem) {
            return;
        }
        let Some(hook) = self.segment_options.as_mut() else {
            return;
        };
        let read = self.rx.len();
        let mut at = seq;
        let mut verdict = Verdict::Take;
        let account = self.account;
        self.rx.rewrite(mem, |buffer, room, mem| {
            let start = at;
            at = at.wrapping_add(buffer.len() as u32);
            let mut data = Some(buffer);
            if !matches!(verdict, Verdict::Reset(_)) {
                let arrived = hook.arrived(start, &mut data, room, account, mem);
                verdict = mem::replace(&mut verdict, Verdict::Take)
                    .and(check_received(hook, &mut data, room, account, mem, arrived));
            } else if let Some(buffer) = data.take() {
                mem.free(buffer);
            }
            data
        });
        self.remote_seq_no += read;
        self.remote_seq_no = self.remote_seq_no - self.rx.len();
        self.heed(verdict, mem);
    }

    pub fn abort_with(&mut self, options: Vec<u8>) -> Result<(), SynOptionsError> {
        let mut bytes = [0; TCP_OPTIONS_MAX_LEN];
        let Some(place) = bytes.get_mut(..options.len()) else {
            return Err(SynOptionsError::TooLong);
        };
        place.copy_from_slice(&options);
        self.rst_options = Some((bytes, options.len()));
        self.abort();
        Ok(())
    }

    pub fn forget<B: Backing>(&mut self, mem: &mut Mem<B>) {
        self.reset(mem);
    }

    fn arrived<B: Backing>(
        &mut self,
        seq: TcpSeqNumber,
        contiguous: usize,
        mem: &mut Mem<B>,
    ) -> Verdict {
        let mut taken = 0usize;
        let mut kept = 0usize;
        let mut verdict = Verdict::Take;
        while taken < contiguous {
            let Some(buffer) = self.rx.take_contiguous() else {
                self.abort();
                break;
            };
            let at = seq + taken;
            taken = taken.saturating_add(buffer.len());
            let mut data = Some(buffer);
            if matches!(verdict, Verdict::Reset(_)) {
                if let Some(buffer) = data.take() {
                    mem.free(buffer);
                }
                continue;
            }
            if let Some(options) = self.segment_options.as_mut() {
                let arrived =
                    options.arrived(at.to_bits(), &mut data, self.rx.window(), self.account, mem);
                verdict = verdict.and(check_received(
                    options,
                    &mut data,
                    self.rx.window(),
                    self.account,
                    mem,
                    arrived,
                ));
            }
            if let Some(buffer) = data {
                let len = buffer.len();
                match self.rx.commit(buffer, mem) {
                    Ok(()) => kept = kept.saturating_add(len),
                    Err(buffer) => {
                        mem.free(buffer);
                        self.abort();
                    }
                }
            }
        }
        self.remote_seq_no += taken.saturating_sub(kept);
        verdict
    }

    fn heed<B: Backing>(&mut self, verdict: Verdict, mem: &mut Mem<B>) -> bool {
        match verdict {
            Verdict::Take => false,
            Verdict::Acknowledge => {
                self.ack_asked = true;
                false
            }
            Verdict::Reset(options) => {
                self.drop_received(mem);
                if self.abort_with(options).is_err() {
                    self.abort();
                }
                true
            }
        }
    }

    fn drop_received<B: Backing>(&mut self, mem: &mut Mem<B>) {
        self.remote_seq_no += self.rx.len();
        self.rx.clear(mem);
        self.assembler = Assembler::new();
        self.rx_fin_received = false;
    }

    pub fn accept_syn_cookie(
        &mut self,
        local: IpEndpoint,
        remote: IpEndpoint,
        irs: u32,
        iss: u32,
        remote_mss: u16,
        now: Instant,
    ) {
        let (irs, iss) = (TcpSeqNumber(irs as i32), TcpSeqNumber(iss as i32));
        self.remote_mss =
            (remote_mss as usize).max(usize::from(self.settings.minimum_mss).max(MIN_REMOTE_MSS));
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

    pub fn timeout(&self) -> Option<Duration> {
        self.timeout
    }

    #[inline]
    fn scaled_window(&self) -> u16 {
        u16::try_from(self.rx.window() >> self.remote_win_shift).unwrap_or(u16::MAX)
    }

    #[inline]
    fn last_scaled_window(&self) -> Option<u16> {
        let window_end = self.remote_win_end?;
        let next_ack = self.remote_seq_no + self.rx.len();
        let last_win_adjusted = window_end.max(next_ack) - next_ack;

        Some(u16::try_from(last_win_adjusted >> self.remote_win_shift).unwrap_or(u16::MAX))
    }

    fn receive_window_end(&self) -> TcpSeqNumber {
        let start = self.remote_seq_no + self.rx.len();
        self.remote_win_end
            .unwrap_or(start)
            .min(self.remote_seq_no + self.rx.capacity())
            .max(start)
    }

    fn remember_window(&mut self, ack: Option<TcpSeqNumber>, window: u16) {
        self.remote_last_ack = ack;
        self.remote_last_win = window;
        if let Some(ack) = ack {
            let end = (ack + ((window as usize) << self.remote_win_shift))
                .min(self.remote_seq_no + self.rx.capacity());
            self.remote_win_end = Some(self.remote_win_end.map_or(end, |old| old.max(end)));
        }
    }

    pub fn set_timeout(&mut self, duration: Option<Duration>) {
        self.timeout = duration
    }

    pub fn set_ack_delay(&mut self, duration: Option<Duration>) {
        self.ack_delay = duration
    }

    pub fn set_nagle_enabled(&mut self, enabled: bool) {
        self.nagle = enabled
    }

    pub fn set_keep_alive(&mut self, interval: Option<Duration>) {
        self.keep_alive = interval;
        if self.keep_alive.is_some() {
            self.timer.set_keep_alive();
        }
    }

    pub fn restart_keep_alive(&mut self, timestamp: Instant) {
        self.timer.rewind_keep_alive(timestamp, self.keep_alive);
    }

    pub fn hop_limit(&self) -> Option<u8> {
        self.hop_limit
    }

    pub fn set_hop_limit(&mut self, hop_limit: Option<u8>) -> Result<(), ConnectError> {
        if hop_limit == Some(0) {
            return Err(ConnectError::Unaddressable);
        }
        self.hop_limit = hop_limit;
        Ok(())
    }

    #[inline]
    pub fn local_endpoint(&self) -> Option<IpEndpoint> {
        Some(self.tuple?.local)
    }

    #[inline]
    pub fn remote_endpoint(&self) -> Option<IpEndpoint> {
        Some(self.tuple?.remote)
    }

    #[inline]
    pub fn state(&self) -> State {
        self.state
    }

    fn reset<B: Backing>(&mut self, mem: &mut Mem<B>) {
        self.rx.clear(mem);
        self.rx_fin_received = false;
        self.forget_connection(mem);
    }

    fn forget_connection<B: Backing>(&mut self, mem: &mut Mem<B>) {
        let rx_cap_log2 = mem::size_of::<usize>() * 8 - self.rx.capacity().leading_zeros() as usize;

        self.state = State::Closed;
        self.timer = Timer::new();
        self.rtte = RttEstimator::default();
        self.assembler = Assembler::new();
        self.tx.clear(mem);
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
            .unwrap_or(rx_cap_log2.saturating_sub(16).min(14) as u8)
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
        self.challenge_ack_timer = Some(Instant::ZERO);
        self.closed_before_syn_ack = false;
        self.last_remote_tsval = 0;
        self.congestion_controller = reno::Reno::new();
        self.syn_options_len = 0;
        self.syn_ipv4_options = crate::wire::Ipv4OptionBytes::EMPTY;
        self.syn_ipv4_destination = None;
        self.segment_options = None;
        self.ack_asked = false;
        self.rst_options = None;
    }

    pub fn listen<T, B: Backing>(
        &mut self,
        local_endpoint: T,
        mem: &mut Mem<B>,
    ) -> Result<(), ListenError>
    where
        T: Into<IpListenEndpoint>,
    {
        let local_endpoint = local_endpoint.into();
        if self.is_open() {
            if matches!(self.state, State::Listen) && self.listen_endpoint == Some(local_endpoint) {
                return Ok(());
            } else {
                return Err(ListenError::InvalidState);
            }
        }

        self.reset(mem);
        self.listen_endpoint = Some(local_endpoint);
        self.tuple = None;
        self.set_state(State::Listen);
        Ok(())
    }

    pub fn connect<
        T,
        U,
        B: Backing,
        I: FnMut(IpEndpoint, IpEndpoint, Instant, &mut Stream) -> u32,
    >(
        &mut self,
        cx: &mut Context<I>,
        remote_endpoint: T,
        local_endpoint: U,
        mem: &mut Mem<B>,
        stream: &mut Stream,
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

        self.reset(mem);
        self.tuple = Some(Tuple {
            local: local_endpoint,
            remote: remote_endpoint,
        });
        self.set_state(State::SynSent);

        let seq = cx.initial_seq(local_endpoint, remote_endpoint, stream);
        self.local_seq_no = seq;
        self.remote_last_seq = seq;
        self.local_seq_max = seq;
        Ok(())
    }

    pub fn close(&mut self) {
        match self.state {
            State::Listen => self.set_state(State::Closed),
            State::SynSent => {
                self.tuple = None;
                self.set_state(State::Closed);
            }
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
            State::FinWait1
            | State::FinWait2
            | State::Closing
            | State::TimeWait
            | State::LastAck
            | State::Closed => (),
        }
    }

    fn start_talking(&mut self) {
        if self.tx.is_empty() {
            self.remote_last_ts = None;
        }
    }

    pub fn abort(&mut self) {
        self.set_state(State::Closed);
    }

    fn syn_unacked(&self) -> bool {
        match self.state {
            State::SynSent | State::SynReceived => true,
            State::FinWait1 | State::Closing => self.closed_before_syn_ack,
            _ => false,
        }
    }

    fn is_open(&self) -> bool {
        !matches!(self.state, State::Closed | State::TimeWait)
    }

    fn may_send(&self) -> bool {
        matches!(self.state, State::Established | State::CloseWait)
    }

    fn may_recv(&self) -> bool {
        matches!(
            self.state,
            State::Established | State::FinWait1 | State::FinWait2
        ) || self.can_recv()
    }

    #[inline]
    pub fn recv_capacity(&self) -> usize {
        self.rx.capacity()
    }

    #[inline]
    pub fn send_capacity(&self) -> usize {
        self.tx.capacity()
    }

    #[inline]
    pub fn can_recv(&self) -> bool {
        !self.rx.is_empty()
    }

    pub fn push<B: Backing>(
        &mut self,
        chunk: Buffer,
        mem: &mut Mem<B>,
    ) -> Result<(), (SendError, Buffer)> {
        if !self.may_send() {
            return Err((SendError::InvalidState, chunk));
        }

        let old_length = self.tx.len();
        let size = chunk.len();
        self.tx
            .push(chunk, mem)
            .map_err(|chunk| (SendError::Full, chunk))?;
        if size > 0 {
            if old_length == 0 {
                self.remote_last_ts = None
            }

            if self.remote_win_len == 0 && self.timer.is_idle() {
                let delay = self.rtte.retransmission_timeout();

                self.timer.set_for_zero_window_probe(Instant::ZERO, delay);
            }
        }
        Ok(())
    }

    fn recv_error_check(&mut self) -> Result<(), RecvError> {
        if !self.may_recv() {
            if self.rx_fin_received {
                return Err(RecvError::Finished);
            }
            return Err(RecvError::InvalidState);
        }

        Ok(())
    }

    pub fn pop<B: Backing>(
        &mut self,
        most: usize,
        mem: &mut Mem<B>,
    ) -> Result<Option<Buffer>, RecvError> {
        self.recv_error_check()?;
        let buffer = self.rx.pop(most, mem);
        if let Some(buffer) = &buffer {
            self.remote_seq_no += buffer.len();
            if let Some(options) = self.segment_options.as_mut() {
                let mut ready = None;
                let verdict = options.drain(&mut ready, self.rx.window(), self.account, mem);
                let verdict = check_received(
                    options,
                    &mut ready,
                    self.rx.window(),
                    self.account,
                    mem,
                    verdict,
                );
                if let Some(ready) = ready {
                    self.remote_seq_no = self.remote_seq_no - ready.len();
                    if let Err(buffer) = self.rx.commit(ready, mem) {
                        mem.free(buffer);
                        self.abort();
                    }
                }
                self.heed(verdict, mem);
            }
        }
        Ok(buffer)
    }

    pub fn send_queue(&self) -> usize {
        self.tx.len()
    }

    fn flight_size(&self) -> usize {
        self.remote_last_seq - self.local_seq_no
    }

    fn cwnd_remaining(&self) -> usize {
        self.congestion_controller
            .window()
            .saturating_sub(self.flight_size())
    }

    pub fn recv_queue(&self) -> usize {
        self.rx.len()
    }

    pub fn held<B: Backing>(&self, mem: &Mem<B>) -> usize {
        self.rx.held(mem).saturating_add(self.tx.held(mem))
    }

    pub fn has_pending_recv(&self) -> bool {
        !self.assembler.is_empty()
    }

    fn set_state(&mut self, state: State) {
        self.state = state;
    }

    fn ack_reply<I>(
        &mut self,
        cx: &mut Context<I>,
        ip_repr: &IpRepr,
        repr: &TcpRepr,
    ) -> (IpRepr, TcpRepr<'static>) {
        let (mut ip_reply_repr, mut reply_repr) = Socket::reply(ip_repr, repr);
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

        reply_repr.seq_number = self.send_next();
        reply_repr.ack_number = Some(self.remote_seq_no + self.rx.len());

        reply_repr.window_len = self.scaled_window();
        self.remember_window(reply_repr.ack_number, reply_repr.window_len);

        if self.remote_has_sack {
            reply_repr.sack_ranges[0] = None;

            let ack = reply_repr.ack_number.unwrap_or(TcpSeqNumber(0));

            if let Some(last_seg_seq) = self.local_rx_last_seq {
                reply_repr.sack_ranges[0] = self
                    .assembler
                    .iter_data()
                    .map(|(left, right)| (ack + left, ack + right))
                    .find(|&(left, right)| left <= last_seg_seq && right >= last_seg_seq)
                    .map(|(left, right)| (left.0 as u32, right.0 as u32));
            }

            if reply_repr.sack_ranges[0].is_none() {
                reply_repr.sack_ranges[0] = self
                    .assembler
                    .iter_data()
                    .map(|(left, right)| (ack + left, ack + right))
                    .next()
                    .map(|(left, right)| (left.0 as u32, right.0 as u32));
            }
        }

        ip_reply_repr.set_payload_len(reply_repr.buffer_len());
        self.identify_ipv4(&mut ip_reply_repr);
        self.advance_ipv4_identification(&ip_reply_repr);
        (ip_reply_repr, reply_repr)
    }

    fn send_next(&self) -> TcpSeqNumber {
        self.local_seq_max
    }

    fn challenge_ack_reply<I>(
        &mut self,
        cx: &mut Context<I>,
        ip_repr: &IpRepr,
        repr: &TcpRepr,
    ) -> Option<(IpRepr, TcpRepr<'static>)> {
        if self
            .challenge_ack_timer
            .is_none_or(|deadline| cx.now() < deadline)
        {
            return None;
        }

        self.challenge_ack_timer = cx.now().checked_add(self.settings.challenge_ack_interval);

        Some(self.ack_reply(cx, ip_repr, repr))
    }

    pub fn accepts<I>(&self, _cx: &mut Context<I>, ip_repr: &IpRepr, repr: &TcpRepr) -> bool {
        if self.state == State::Closed {
            return false;
        }

        if self.state == State::Listen
            && (repr.ack_number.is_some() || repr.control == TcpControl::Rst)
        {
            return false;
        }

        if let Some(tuple) = &self.tuple {
            ip_repr.dst_addr() == tuple.local.addr
                && repr.dst_port == tuple.local.port
                && ip_repr.src_addr() == tuple.remote.addr
                && repr.src_port == tuple.remote.port
        } else if let Some(endpoint) = self.listen_endpoint {
            let addr_ok = match endpoint.addr {
                Some(addr) => ip_repr.dst_addr() == addr,
                None => true,
            };
            addr_ok && repr.dst_port == endpoint.port
        } else {
            false
        }
    }

    fn segment_in_window(
        repr: &TcpRepr,
        payload_len: usize,
        window_start: TcpSeqNumber,
        window_end: TcpSeqNumber,
    ) -> bool {
        let segment_start = repr.seq_number;
        let segment_end =
            segment_start + payload_len + usize::from(repr.control == TcpControl::Fin);
        match (segment_start == segment_end, window_start == window_end) {
            (true, _) if segment_end == window_start - 1 => false,
            (true, true) => window_start == segment_start,
            (true, false) => {
                window_start <= segment_start
                    && (segment_start < window_end
                        || (segment_start == window_end
                            && repr.control.quash_psh() == TcpControl::None))
            }
            (false, true) => segment_start == window_start,
            (false, false) => {
                (window_start <= segment_start && segment_start < window_end)
                    || (window_start < segment_end && segment_end <= window_end)
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "Packet parts, allocator and random stream are explicit step inputs"
    )]
    pub fn process<B: Backing, I: FnMut(IpEndpoint, IpEndpoint, Instant, &mut Stream) -> u32>(
        &mut self,
        cx: &mut Context<I>,
        ip_repr: &IpRepr,
        repr: &TcpRepr,
        options: &[u8],
        payload: &Buffer,
        mem: &mut Mem<B>,
        stream: &mut Stream,
    ) -> Option<(IpRepr, TcpRepr<'static>)> {
        if !self.accepts(cx, ip_repr, repr) || mem.bytes(payload).len() != payload.len() {
            return None;
        }
        let arrived_in = payload;
        let wire_payload_len = payload.len();

        if self.settings.repeat_syn_ack
            && self.state == State::SynReceived
            && repr.control == TcpControl::Syn
            && repr.ack_number.is_none()
            && repr.seq_number + 1 == self.remote_seq_no
        {
            self.remote_last_seq = self.local_seq_no;
            self.timer.set_for_idle(cx.now(), self.keep_alive);
            return None;
        }
        if repr.control == TcpControl::Syn && !matches!(self.state, State::Listen | State::SynSent)
        {
            return self.challenge_ack_reply(cx, ip_repr, repr);
        }

        let sent_syn = self.syn_unacked();
        let sent_fin = matches!(
            self.state,
            State::FinWait1 | State::LastAck | State::Closing
        );

        match (self.state, repr.control, repr.ack_number) {
            (State::SynSent, TcpControl::Rst, None) => {
                return None;
            }
            (State::SynSent, TcpControl::Rst, Some(ack_number)) => {
                if !self.acknowledges_syn(ack_number) {
                    return None;
                }
            }
            (_, TcpControl::Rst, _) => (),
            (State::Listen, _, None) => (),
            (State::Listen, _, Some(_)) => return None,
            (State::SynSent, TcpControl::Syn, Some(ack_number)) => {
                if !self.acknowledges_syn(ack_number) {
                    return Some(Socket::rst_reply(ip_repr, repr));
                }
            }
            (State::SynSent, TcpControl::Syn, None) => (),
            (
                State::SynSent,
                TcpControl::None | TcpControl::Psh | TcpControl::Fin,
                Some(ack_number),
            ) => {
                if self.acknowledges_syn(ack_number) {
                    return None;
                }

                return Some(Socket::rst_reply(ip_repr, repr));
            }
            (State::SynSent, _, _) => {
                return None;
            }
            (_, _, None) => {
                return None;
            }
            (State::SynReceived, _, Some(ack_number)) => {
                if !self.acknowledges_syn(ack_number) {
                    return Some(Socket::rst_reply(ip_repr, repr));
                }
            }
            (_, _, Some(ack_number)) => {
                if !matches!(
                    ack_number.partial_cmp(&self.local_seq_max),
                    Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal)
                ) {
                    return self.challenge_ack_reply(cx, ip_repr, repr);
                }
            }
        }

        let window_start = self.remote_seq_no + self.rx.len();
        let window_end = self.receive_window_end();
        let segment_start = repr.seq_number;
        let segment_end = repr.seq_number + wire_payload_len;

        if repr.control == TcpControl::Rst
            && self.state != State::SynSent
            && segment_start != window_start
        {
            return if window_start <= segment_start && segment_start < window_end {
                self.challenge_ack_reply(cx, ip_repr, repr)
            } else {
                None
            };
        }

        let mut dropped_probe = false;
        let (payload_range, payload_offset) = match self.state {
            _ if repr.control == TcpControl::Rst => (0..0, 0),
            State::Listen | State::SynSent => (0..0, 0),
            _ => {
                if Self::segment_in_window(repr, wire_payload_len, window_start, window_end) {
                    let overlap_start = window_start.max(segment_start);
                    let overlap_end = window_end.min(segment_end);

                    self.local_rx_last_seq = Some(repr.seq_number);
                    dropped_probe = window_start == window_end && wire_payload_len != 0;

                    if self.rx_fin_received {
                        (0..0, 0)
                    } else {
                        (
                            overlap_start - segment_start..overlap_end - segment_start,
                            overlap_start - window_start,
                        )
                    }
                } else {
                    if self.state == State::TimeWait {
                        self.timer.set_for_close(cx.now(), self.settings.time_wait);
                    }

                    if wire_payload_len.saturating_add(usize::from(matches!(
                        repr.control,
                        TcpControl::Syn | TcpControl::Fin
                    ))) > 0
                        && matches!(
                            repr.control,
                            TcpControl::None | TcpControl::Psh | TcpControl::Fin
                        )
                    {
                        return Some(self.ack_reply(cx, ip_repr, repr));
                    }

                    return self.challenge_ack_reply(cx, ip_repr, repr);
                }
            }
        };
        let payload_len = payload_range.len();

        let mut ack_len = 0;
        let mut ack_of_fin = false;
        let mut ack_all = false;
        if repr.control != TcpControl::Rst
            && let Some(ack_number) = repr.ack_number
        {
            let tx_start_seq = self.local_seq_no + (sent_syn as usize);

            if ack_number >= tx_start_seq {
                ack_len = ack_number - tx_start_seq;

                if sent_fin && self.tx.len() + 1 == ack_len {
                    ack_len -= 1;

                    ack_of_fin = true;
                }

                ack_all = self.remote_last_seq <= ack_number;
            }
        }

        let mut control = repr.control;
        control = control.quash_psh();

        if control == TcpControl::Fin
            && (window_start < segment_start || segment_end > window_end || self.rx_fin_received)
        {
            control = TcpControl::None;
        }
        let fin_taken = control == TcpControl::Fin;

        let state_control = if control == TcpControl::Fin {
            TcpControl::None
        } else {
            control
        };
        let restore_listener = self.listen_endpoint.is_some();
        match (self.state, state_control) {
            (State::Listen, TcpControl::Rst) => return None,

            (State::SynReceived, TcpControl::Rst) if restore_listener => {
                let listen_endpoint = self.listen_endpoint;
                self.reset(mem);
                self.listen_endpoint = listen_endpoint;
                self.set_state(State::Listen);
                return None;
            }

            (_, TcpControl::Rst) => {
                self.set_state(State::Closed);
                self.tuple = None;
                return None;
            }

            (State::Listen, TcpControl::Syn) => {
                self.negotiate_options(repr);

                let local = IpEndpoint::new(ip_repr.dst_addr(), repr.dst_port);
                let remote = IpEndpoint::new(ip_repr.src_addr(), repr.src_port);
                self.tuple = Some(Tuple { local, remote });
                self.local_seq_no = cx.initial_seq(local, remote, stream);
                self.remote_seq_no = repr.seq_number + 1;
                self.remote_last_seq = self.local_seq_no;
                self.local_seq_max = self.local_seq_no;
                self.set_state(State::SynReceived);
                self.timer.set_for_idle(cx.now(), self.keep_alive);
            }

            (State::SynReceived, TcpControl::None) => {
                self.set_state(State::Established);
            }

            (State::SynSent, TcpControl::Syn) => {
                self.negotiate_options(repr);

                self.remote_seq_no = repr.seq_number + 1;
                self.remote_last_ack = Some(repr.seq_number);
                self.remote_win_end = Some(
                    self.remote_seq_no
                        + ((self.remote_last_win as usize) << self.remote_win_shift)
                            .min(self.rx.capacity()),
                );

                if repr.ack_number.is_some() {
                    self.set_state(State::Established);
                } else {
                    self.set_state(State::SynReceived);
                }
            }

            (State::Established, TcpControl::None) => {}

            (State::FinWait1, TcpControl::None) => {
                if ack_of_fin {
                    self.set_state(State::FinWait2);
                }
            }

            (State::FinWait2, TcpControl::None) => {}

            (State::Closing, TcpControl::None) => {
                if ack_of_fin {
                    self.set_state(State::TimeWait);
                    self.timer.set_for_close(cx.now(), self.settings.time_wait);
                }
            }

            (State::CloseWait, TcpControl::None) => {}

            (State::TimeWait, TcpControl::None) => {}

            (State::LastAck, TcpControl::None) => {
                if ack_of_fin {
                    self.set_state(State::Closed);
                    self.tuple = None;
                }
            }

            _ => {
                return None;
            }
        }

        self.remote_last_ts = Some(cx.now());

        if let Some(segment_options) = self.segment_options.as_mut() {
            let verdict = segment_options.received(&Incoming {
                seq: repr.seq_number.0 as u32,
                payload: mem.bytes(arrived_in),
                fin: control == TcpControl::Fin,
                options,
            });
            if self.heed(verdict, mem) {
                return None;
            }
        }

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
        let is_duplicate_ack =
            self.is_duplicate_ack(repr, wire_payload_len == 0, new_remote_win_len);
        let window_reopened = self.remote_win_len == 0 && new_remote_win_len != 0;
        self.remote_win_len = new_remote_win_len;

        self.congestion_controller
            .set_remote_window(new_remote_win_len);

        if ack_len > 0 {
            self.tx.ack(ack_len, mem);
        }

        if let Some(ack_number) = repr.ack_number.filter(|_| !old_ack) {
            if is_duplicate_ack {
                self.local_rx_dup_acks = self.local_rx_dup_acks.saturating_add(1);
                if self.local_rx_dup_acks == 3 {
                    self.timer.set_for_fast_retransmit();
                }
                self.congestion_controller.on_dup_ack(self.remote_mss);
            } else {
                self.local_rx_dup_acks = 0;
                self.local_rx_last_ack = Some(ack_number);
                self.rtte.on_ack(cx.now(), ack_number);
                self.congestion_controller.on_ack(ack_len);
            }

            if sent_syn && ack_number > self.local_seq_no {
                self.closed_before_syn_ack = false;
            }
            self.local_seq_no = ack_number;

            if self.remote_last_seq < self.local_seq_no {
                self.remote_last_seq = self.local_seq_no
            }

            if window_reopened && !self.tx.is_empty() && self.local_seq_no < self.remote_last_seq {
                self.pending_fast_retransmit = true;
            }
        }

        if let Some(timestamp) = repr.timestamp {
            self.last_remote_tsval = timestamp.tsval;
        }

        self.update_ack_timer(cx.now(), ack_len, ack_all);

        if payload_len == 0 {
            if fin_taken {
                self.end_rx_at(mem, payload_offset);
                self.receive_fin(cx.now());
            }
            return dropped_probe.then(|| self.ack_reply(cx, ip_repr, repr));
        }

        let assembler_was_empty = self.assembler.is_empty();

        let assembled = self.assembler.clone();
        let Ok(contig_len) = self
            .assembler
            .add_then_remove_front(payload_offset, payload_len)
        else {
            return Some(self.ack_reply(cx, ip_repr, repr));
        };
        if self
            .rx
            .insert(
                payload_offset,
                arrived_in,
                payload_range.start,
                payload_range.len(),
                mem,
            )
            .is_err()
        {
            self.assembler = assembled;
            return Some(self.ack_reply(cx, ip_repr, repr));
        }
        let contig_len = if fin_taken {
            let end = payload_offset + payload_len;
            self.end_rx_at(mem, end);
            contig_len.min(end)
        } else {
            contig_len
        };

        if control == TcpControl::Fin {
            self.receive_fin(cx.now());
        }
        if contig_len != 0 {
            let verdict = self.arrived(window_start, contig_len, mem);

            if self.heed(verdict, mem) {
                return None;
            }
        }

        if let Some(ack_delay) = self.ack_delay
            && self.ack_to_transmit()
        {
            self.ack_delay_timer = match self.ack_delay_timer {
                AckDelayTimer::Idle => AckDelayTimer::Waiting(cx.now().checked_add(ack_delay)),
                AckDelayTimer::Waiting(_)
                    if self.immediate_ack_to_transmit(
                        ip_repr
                            .payload_len()
                            .saturating_sub(TCP_HEADER_LEN)
                            .saturating_sub(wire_payload_len),
                    ) =>
                {
                    AckDelayTimer::Immediate
                }
                timer @ AckDelayTimer::Waiting(_) => timer,
                AckDelayTimer::Immediate => AckDelayTimer::Immediate,
            };
        }

        if !self.assembler.is_empty() || !assembler_was_empty {
            Some(self.ack_reply(cx, ip_repr, repr))
        } else {
            None
        }
    }

    fn end_rx_at<B: Backing>(&mut self, mem: &mut Mem<B>, end: usize) {
        self.assembler = Assembler::new();
        self.rx.end_at(end, mem);
    }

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

    fn negotiate_options(&mut self, repr: &TcpRepr) {
        if let Some(mss) = repr.max_seg_size.filter(|&mss| mss != 0) {
            self.remote_syn_mss = Some(mss);
            self.remote_mss =
                (mss as usize).max(usize::from(self.settings.minimum_mss).max(MIN_REMOTE_MSS));
            self.congestion_controller.set_mss(self.remote_mss);
        }
        self.remote_has_sack = repr.sack_permitted;
        self.remote_win_scale = repr.window_scale.map(|scale| scale.min(14));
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
                    self.timer.set_for_idle(timestamp, self.keep_alive);
                } else if ack_len > 0 {
                    let rto = self.rtte.retransmission_timeout();
                    self.timer.set_for_retransmit(timestamp, rto);
                }
            }
            Timer::Idle { .. } => {
                self.timer.set_for_idle(timestamp, self.keep_alive);
            }
            _ => {}
        }

        if self.remote_win_len == 0
            && !self.tx.is_empty()
            && (self.timer.is_idle() || self.timer.is_zero_window_probe() && ack_len > 0)
        {
            let delay = self.rtte.retransmission_timeout();

            self.timer.set_for_zero_window_probe(timestamp, delay);
        }
        if self.remote_win_len != 0 && self.timer.is_zero_window_probe() {
            self.timer.set_for_idle(timestamp, self.keep_alive);
        }
    }

    fn is_duplicate_ack(&self, repr: &TcpRepr, empty: bool, window: usize) -> bool {
        let Some(ack) = repr.ack_number else {
            return false;
        };
        let sack = self.remote_has_sack && repr.sack_ranges.iter().any(Option::is_some);
        repr.control.quash_psh() == TcpControl::None
            && empty
            && !self.tx.is_empty()
            && ack == self.local_seq_no
            && ack < self.remote_last_seq
            && (sack || self.local_rx_last_ack == Some(ack))
            && (window == self.remote_win_len || sack && window != 0 && self.remote_win_len != 0)
    }

    fn waits_for_answer(&self) -> bool {
        match self.state {
            State::SynSent
            | State::SynReceived
            | State::FinWait1
            | State::Closing
            | State::LastAck => true,
            State::Established | State::CloseWait => {
                !self.tx.is_empty() || self.keep_alive.is_some()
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
                        .is_some_and(|deadline| timestamp >= deadline)
            }
            (_, _) => false,
        }
    }

    fn seq_to_transmit<I>(&self, cx: &mut Context<I>, mode: DispatchMode) -> bool {
        if mode == DispatchMode::All && self.pending_fast_retransmit && !self.tx.is_empty() {
            return true;
        }

        let ip_header_len = match self
            .tuple
            .map(|tuple| tuple.local.addr)
            .unwrap_or(cx.ip_addr)
        {
            IpAddress::Ipv4(_) => crate::wire::IPV4_HEADER_LEN,

            IpAddress::Ipv6(_) => crate::wire::IPV6_HEADER_LEN,
        };

        let options_len = if self.timestamp_enabled() { 12 } else { 0 };

        let local_mss = cx
            .ip_mtu()
            .saturating_sub(ip_header_len)
            .saturating_sub(TCP_HEADER_LEN);
        let effective_mss = local_mss.min(self.remote_mss).saturating_sub(options_len);

        let data_in_flight = self.remote_last_seq != self.local_seq_no;

        if self.syn_unacked() && !data_in_flight {
            return true;
        }

        let max_send_seq = self.local_seq_no + core::cmp::min(self.remote_win_len, self.tx.len());

        let capped_send_seq = if max_send_seq >= self.remote_last_seq {
            max_send_seq - self.remote_last_seq
        } else {
            0
        };

        let max_send = capped_send_seq.min(self.cwnd_remaining());

        let mut can_send = mode == DispatchMode::All && max_send != 0;
        let can_send_full = max_send >= effective_mss;

        let want_fin = match self.state {
            State::FinWait1 => true,
            State::Closing => true,
            State::LastAck => true,
            _ => false,
        };

        if self.nagle && data_in_flight && !can_send_full && !want_fin {
            can_send = false;
        }

        let can_fin = want_fin && self.remote_last_seq == self.local_seq_no + self.tx.len();

        can_send || can_fin
    }

    fn delayed_ack_expired(&self, timestamp: Instant) -> bool {
        match self.ack_delay_timer {
            AckDelayTimer::Idle => true,
            AckDelayTimer::Waiting(t) => t.is_some_and(|deadline| deadline <= timestamp),
            AckDelayTimer::Immediate => true,
        }
    }

    fn ack_to_transmit(&self) -> bool {
        if let Some(remote_last_ack) = self.remote_last_ack {
            remote_last_ack < self.remote_seq_no + self.rx.len()
        } else {
            false
        }
    }

    fn immediate_ack_to_transmit(&self, options_len: usize) -> bool {
        if let Some(remote_last_ack) = self.remote_last_ack {
            let threshold = self
                .remote_mss
                .saturating_sub(options_len)
                .max(1)
                .saturating_mul(usize::from(self.settings.ack_segments.max(1)));
            let threshold = threshold.saturating_sub(usize::from(self.settings.ack_inclusive));
            remote_last_ack + threshold < self.remote_seq_no + self.rx.len()
        } else {
            false
        }
    }

    fn window_to_update(&self) -> bool {
        match self.state {
            State::Established | State::FinWait1 | State::FinWait2 => {
                let new_win = self.scaled_window();
                if let Some(last_win) = self.last_scaled_window() {
                    new_win > 0 && new_win / self.settings.window_update_ratio.max(1) >= last_win
                } else {
                    false
                }
            }
            _ => false,
        }
    }

    fn start_retransmit(&mut self, timestamp: Instant) {
        let probe_delay = self.rtte.retransmission_timeout();
        let in_flight = self.flight_size();
        if let Timer::Retransmit { .. } = self.timer {
            self.congestion_controller.on_rto(in_flight);
            self.remote_last_seq = self.local_seq_no;
            self.rtte.on_rto();
        } else {
            self.congestion_controller.on_loss(in_flight);
            self.pending_fast_retransmit = true;
        }

        self.timer.set_for_idle(timestamp, self.keep_alive);
        if self.remote_win_len == 0 && !self.tx.is_empty() {
            self.remote_last_seq = self.local_seq_no;
            self.pending_fast_retransmit = false;
            self.timer = Timer::ZeroWindowProbe {
                expires_at: Some(timestamp),
                delay: probe_delay,
            };
        }
        self.rtte.on_retransmit();
    }

    fn fill_syn(&self, repr: &mut TcpRepr) {
        repr.control = TcpControl::Syn;
        repr.seq_number = self.local_seq_no;
        repr.window_len = if repr.timestamp.is_some() {
            self.settings
                .syn_window_with_timestamps
                .or(self.settings.syn_window)
        } else {
            self.settings.syn_window
        }
        .unwrap_or_else(|| u16::try_from(self.rx.window()).unwrap_or(u16::MAX));
        if self.state == State::SynSent {
            repr.ack_number = None;
            repr.window_scale = Some(self.remote_win_shift);
            repr.sack_permitted = true;
        } else {
            repr.sack_permitted = self.remote_has_sack;
            repr.window_scale = self.remote_win_scale.map(|_| self.remote_win_shift);
        }
    }

    pub fn dispatch<F, E, B: Backing, I>(
        &mut self,
        cx: &mut Context<I>,
        mode: DispatchMode,
        mem: &mut Mem<B>,
        emit: F,
    ) -> Result<(), E>
    where
        F: FnOnce(
            &mut Context<I>,
            &mut Mem<B>,
            (IpRepr, TcpRepr, Option<Piece<'_>>),
        ) -> Result<(), E>,
    {
        let Some(tuple) = self.tuple else {
            return Ok(());
        };

        if self.remote_last_ts.is_none() {
            self.remote_last_ts = Some(cx.now());
        }

        if self.timed_out(cx.now()) {
            self.abort();
        } else if self.timer.should_retransmit(cx.now()) {
            self.start_retransmit(cx.now());
        }

        let should_send = self.seq_to_transmit(cx, mode)
            || self.ack_to_transmit() && self.delayed_ack_expired(cx.now())
            || self.window_to_update()
            || self.ack_asked
            || self.state == State::Closed
            || self.timer.should_keep_alive(cx.now())
            || self.timer.should_zero_window_probe(cx.now());
        if !should_send {
            if self.timer.should_close(cx.now()) {
                self.forget_connection(mem);
            }
            return Ok(());
        }

        let mut segment_extra = Vec::new();
        let mut ip_repr = IpRepr::new(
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
            ack_number: Some(self.remote_seq_no + self.rx.len()),
            window_len: self.scaled_window(),
            window_scale: None,
            max_seg_size: None,
            sack_permitted: false,
            sack_ranges: [None, None, None],
            extra: &[],
            layout: crate::wire::OptionLayout {
                order: crate::wire::OptionOrder::WindowBeforeSack,
                align: false,
            },
            timestamp: TcpTimestampRepr::generate_reply_with_tsval(
                self.timestamp_generator(),
                self.last_remote_tsval,
                cx.now(),
            ),
            payload: &[],
        };

        repr.layout = self.settings.layout;
        if let Some(ts) = &mut repr.timestamp {
            ts.tsval = ts.tsval.wrapping_add(self.timestamp_offset);
        }
        let mut is_zero_window_probe = false;
        let mut payload_at = None;

        match self.state {
            State::Closed => {
                repr.control = TcpControl::Rst;
            }

            State::Listen => return Ok(()),

            State::SynSent | State::SynReceived => self.fill_syn(&mut repr),
            State::FinWait1 | State::Closing if self.closed_before_syn_ack => {
                self.fill_syn(&mut repr)
            }

            State::Established
            | State::FinWait1
            | State::Closing
            | State::CloseWait
            | State::LastAck => {
                let room = self
                    .segment_options
                    .as_ref()
                    .map_or(0, |o| o.room().min(SEGMENT_OPTIONS_ROOM));
                let options_len = repr.header_len() - TCP_HEADER_LEN + room;
                let local_mss = cx
                    .ip_mtu()
                    .saturating_sub(ip_repr.header_len())
                    .saturating_sub(TCP_HEADER_LEN);
                let effective_mss = local_mss.min(self.remote_mss).saturating_sub(options_len);

                let probe_due =
                    self.remote_win_len == 0 && self.timer.should_zero_window_probe(cx.now());
                let offset = if mode == DispatchMode::Control && !probe_due {
                    self.flight_size()
                } else if self.pending_fast_retransmit && mode == DispatchMode::All {
                    let size = effective_mss.min(self.tx.len());
                    repr.seq_number = self.local_seq_no;
                    repr.payload = self.tx.bytes(0, size, mem);
                    payload_at = Some(0);

                    0
                } else {
                    let win_right_edge = self.local_seq_no + self.remote_win_len;

                    let mut win_limit = if win_right_edge >= self.remote_last_seq {
                        win_right_edge - self.remote_last_seq
                    } else {
                        0
                    };

                    if win_limit == 0 && self.timer.should_zero_window_probe(cx.now()) {
                        win_limit = 1;
                        is_zero_window_probe = true;
                    }

                    let size = if is_zero_window_probe {
                        win_limit.min(effective_mss)
                    } else {
                        win_limit.min(effective_mss).min(self.cwnd_remaining())
                    };

                    let offset = self.flight_size();
                    repr.payload = self.tx.bytes(offset, size, mem);
                    payload_at = Some(offset);

                    offset
                };

                if offset + repr.payload.len() == self.tx.len() {
                    match self.state {
                        State::FinWait1 | State::LastAck | State::Closing
                            if !is_zero_window_probe =>
                        {
                            repr.control = TcpControl::Fin
                        }
                        State::Established | State::CloseWait if !repr.payload.is_empty() => {
                            repr.control = TcpControl::Psh
                        }
                        _ => (),
                    }
                }
            }

            State::FinWait2 | State::TimeWait => {}
        }

        if repr.segment_len() == 0 {
            repr.seq_number = self.send_next();
        }

        let is_keep_alive = if self.timer.should_keep_alive(cx.now()) && repr.is_empty() {
            repr.seq_number = repr.seq_number - 1;
            payload_at = None;
            repr.payload = match self.settings.keep_alive_payload {
                KeepAlivePayload::Empty => &[],
                KeepAlivePayload::OneByte => b"\x00",
            };
            true
        } else {
            false
        };

        if repr.control == TcpControl::Syn {
            if let IpRepr::Ipv4(ip) = &mut ip_repr {
                ip.options = self.syn_ipv4_options;
                ip.wire_dst = self.syn_ipv4_destination;
            }
            let interface = cx
                .ip_mtu()
                .saturating_sub(if matches!(ip_repr, IpRepr::Ipv4(_)) {
                    20
                } else {
                    40
                })
                .saturating_sub(TCP_HEADER_LEN);
            repr.max_seg_size = Some(match self.syn_mss {
                SynMss::Interface => interface as u16,
                SynMss::Fixed(mss) => mss,
                SynMss::Peer { max } => self.remote_syn_mss.map_or(max, |mss| mss.min(max)),
            });
            repr.extra = self.syn_options.get(..self.syn_options_len).unwrap_or(&[]);
        } else if repr.control == TcpControl::Rst {
            if let Some((options, len)) = &self.rst_options {
                repr.extra = options.get(..*len).unwrap_or(&[]);
            } else if let Some(options) = self.segment_options.as_mut() {
                segment_extra.clear();
                options.reset(&mut segment_extra);
                if segment_extra.len() > TCP_OPTIONS_MAX_LEN {
                    segment_extra.clear();
                }
                repr.extra = &segment_extra;
            }
        } else if let Some(options) = self.segment_options.as_mut() {
            let segment = Outgoing {
                seq: repr.seq_number.0 as u32,
                payload: if is_keep_alive { &[] } else { repr.payload },
                fin: repr.control == TcpControl::Fin,
                ack: repr.ack_number.map(|a| a.0 as u32),
            };
            segment_extra.clear();
            options.sent(&segment, &mut segment_extra);
            let room = options.room().min(SEGMENT_OPTIONS_ROOM);
            if segment_extra.len() > room {
                segment_extra.clear();
            }
            repr.extra = &segment_extra;
        }

        ip_repr.set_payload_len(repr.buffer_len());
        self.identify_ipv4(&mut ip_repr);
        let increment_id = !matches!(
            self.state,
            State::Listen | State::SynReceived | State::TimeWait
        ) && matches!(ip_repr, IpRepr::Ipv4(_));
        let (seq_number, segment_len) = (repr.seq_number, repr.segment_len());
        let (ack_number, window_len) = (repr.ack_number, repr.window_len);
        let mut extra = [0; TCP_OPTIONS_MAX_LEN];
        if let Some(place) = extra.get_mut(..repr.extra.len()) {
            place.copy_from_slice(repr.extra);
        }
        let extra = extra.get(..repr.extra.len()).unwrap_or(&[]);
        let (repr, mut piece) = match payload_at {
            Some(offset) => {
                let len = repr.payload.len();
                (repr.with_parts(extra, &[]), self.tx.piece(offset, len))
            }
            None => {
                let probe: &'static [u8] = match self.settings.keep_alive_payload {
                    KeepAlivePayload::OneByte if is_keep_alive => b"\x00",
                    _ => &[],
                };
                (repr.with_parts(extra, probe), None)
            }
        };
        if let Some(piece) = &mut piece {
            piece.probe = is_zero_window_probe;
        }
        let retransmitted_data =
            piece.is_some() && !is_zero_window_probe && seq_number < self.local_seq_max;
        if let Err(error) = emit(cx, mem, (ip_repr, repr, piece)) {
            if retransmitted_data && !self.timer.is_retransmit() {
                self.timer
                    .set_for_retransmit(cx.now(), self.rtte.retransmission_timeout());
            }
            return Err(error);
        }
        if increment_id && let Some(id) = &mut self.ipv4_identification {
            *id = id.wrapping_add(1);
        }

        if mode == DispatchMode::All {
            self.pending_fast_retransmit = false;
        }
        self.local_seq_max = self.local_seq_max.max(seq_number + segment_len);

        self.timer.rewind_keep_alive(cx.now(), self.keep_alive);

        self.ack_delay_timer = AckDelayTimer::Idle;
        self.ack_asked = false;

        if is_zero_window_probe {
            self.timer.rewind_zero_window_probe(cx.now());
            return Ok(());
        }

        if is_keep_alive {
            return Ok(());
        }

        let segment_end = seq_number + segment_len;
        self.remember_window(ack_number, window_len);

        if segment_len > 0 {
            self.remote_last_seq = self.remote_last_seq.max(segment_end);
            self.rtte.on_send(cx.now(), segment_end);
        }

        if segment_len > 0 && !self.timer.is_retransmit() {
            let rto = self.rtte.retransmission_timeout();
            self.timer.set_for_retransmit(cx.now(), rto);
        }

        if self.state == State::Closed {
            self.tuple = None;
        }

        Ok(())
    }

    pub fn poll_at<I>(&self, cx: &mut Context<I>, mode: DispatchMode) -> PollAt {
        if self.tuple.is_none() {
            PollAt::Ingress
        } else if self.remote_last_ts.is_none()
            || self.state == State::Closed
            || self.seq_to_transmit(cx, mode)
            || self.window_to_update()
            || self.ack_asked
        {
            PollAt::Now
        } else {
            let want_ack = self.ack_to_transmit();

            let delayed_ack_poll_at = match (want_ack, self.ack_delay_timer) {
                (false, _) => PollAt::Ingress,
                (true, AckDelayTimer::Idle) => PollAt::Now,
                (true, AckDelayTimer::Waiting(t)) => t.map_or(PollAt::Ingress, PollAt::Time),
                (true, AckDelayTimer::Immediate) => PollAt::Now,
            };

            let timeout_poll_at = match (self.remote_last_ts, self.timeout) {
                (Some(remote_last_ts), Some(timeout)) if self.waits_for_answer() => remote_last_ts
                    .checked_add(timeout)
                    .map_or(PollAt::Ingress, PollAt::Time),
                (_, _) => PollAt::Ingress,
            };

            *[self.timer.poll_at(), timeout_poll_at, delayed_ack_poll_at]
                .iter()
                .min()
                .unwrap_or(&PollAt::Ingress)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn deadlines_beyond_the_clock_range_never_expire_early() {
        let now = Instant::from_micros(i64::MAX);
        let delay = Duration::from_micros(1);
        let mut timer = Timer::new();
        timer.set_for_retransmit(now, delay);
        assert!(!timer.should_retransmit(now));
        assert_eq!(timer.poll_at(), PollAt::Ingress);
        timer.set_for_close(now, delay);
        assert!(!timer.should_close(now));
        timer.set_for_zero_window_probe(now, delay);
        assert!(!timer.should_zero_window_probe(now));
        timer.set_for_idle(now, Some(delay));
        assert!(!timer.should_keep_alive(now));
    }

    #[test]
    fn deadlines_fire_at_their_checked_time() -> Result<(), &'static str> {
        for micros in [i64::MIN, 0, i64::MAX - 1] {
            let now = Instant::from_micros(micros);
            let delay = Duration::from_micros(1);
            let later = now.checked_add(delay).ok_or("deadline")?;
            let mut timer = Timer::new();
            timer.set_for_retransmit(now, delay);
            assert!(!timer.should_retransmit(now));
            assert!(timer.should_retransmit(later));
            timer.set_for_zero_window_probe(now, delay);
            assert!(!timer.should_zero_window_probe(now));
            assert!(timer.should_zero_window_probe(later));
            timer.set_for_close(now, delay);
            assert!(!timer.should_close(now));
            assert!(timer.should_close(later));
        }
        Ok(())
    }

    #[test]
    fn a_shared_retransmission_keeps_a_future_retry_without_a_memory_wake()
    -> Result<(), &'static str> {
        use crate::iface::{Config, InitialSeq};
        use crate::wire::{IpAddress, Ipv4Address};
        use fictionet_core::Size;

        for fast in [false, true] {
            let mut mem = Mem::heap(16384);
            let account = mem
                .open(mem.root(), mem::size_of::<Socket>() + Size::Medium.bytes())
                .ok_or("socket account")?;
            let output = mem.open(mem.root(), 4096).ok_or("output account")?;
            let local = IpEndpoint {
                addr: IpAddress::Ipv4(Ipv4Address::new(192, 168, 1, 1)),
                port: 80,
            };
            let remote = IpEndpoint {
                addr: IpAddress::Ipv4(Ipv4Address::new(192, 168, 1, 2)),
                port: 49500,
            };
            let mut cx = Context::new(
                Config {
                    ip_addr: local.addr,
                    initial_seq: (|_, _, _, stream: &mut Stream| stream.random_u64() as u32)
                        as InitialSeq,
                },
                1500,
                Instant::ZERO,
            )
            .ok_or("context")?;
            let mut s =
                Socket::<NoSegments>::new(64, 2 * rx::SMALL, account, &mut mem).ok_or("socket")?;
            s.set_ack_delay(None);
            s.state = State::Established;
            s.tuple = Some(Tuple { local, remote });
            s.local_seq_no = TcpSeqNumber(-34801501);
            s.remote_seq_no = TcpSeqNumber(-10000);
            s.remote_last_seq = s.local_seq_no;
            s.local_seq_max = s.local_seq_no;
            s.remote_last_ack = Some(s.remote_seq_no);
            s.remote_win_len = 256;
            s.remote_last_win = s.scaled_window();
            s.remote_win_end = Some(s.remote_seq_no + usize::from(s.remote_last_win));

            let bytes: Vec<_> = (0..rx::SMALL).map(|i| i as u8).collect();
            let mut buffer = mem.grant(account, Size::Medium).ok_or("payload")?;
            assert!(mem.leave_front(&mut buffer, HEADROOM));
            assert_eq!(mem.append(&mut buffer, &bytes), bytes.len());
            s.push(buffer, &mut mem).map_err(|_| "send")?;
            let mut original = None;
            s.dispatch(
                &mut cx,
                DispatchMode::All,
                &mut mem,
                |_, mem, (_, _, piece)| {
                    original = piece
                        .ok_or("original piece")?
                        .in_place(mem, output, 40, |packet| {
                            if let Some(header) = packet.get_mut(..40) {
                                header.fill(0);
                            }
                        });
                    assert!(original.is_some());
                    Ok(())
                },
            )?;
            if fast {
                s.timer.set_for_fast_retransmit();
            } else {
                let PollAt::Time(deadline) = s.timer.poll_at() else {
                    return Err("the original transmission did not arm a timer");
                };
                cx.set_now(deadline);
            }
            let refused = s.dispatch(
                &mut cx,
                DispatchMode::All,
                &mut mem,
                |_, mem, (_, _, piece)| {
                    let mut piece = piece.ok_or(())?;
                    assert!(piece.in_place(mem, output, 40, |_| ()).is_none());
                    assert!(mem.grant(account, Size::Small).is_none());
                    Err(())
                },
            );
            assert_eq!(refused, Err(()));
            s.dispatch(&mut cx, DispatchMode::Control, &mut mem, |_, _, _| {
                Err("no control traffic is due")
            })?;
            let PollAt::Time(retry) = s.poll_at(&mut cx, DispatchMode::Control) else {
                return Err("a refused retransmission did not retain a future retry");
            };
            assert!(retry > cx.now());
            let used = mem.used(account);
            mem.free(original.ok_or("original packet")?);
            assert_eq!(mem.used(account), used);
            cx.set_now(retry);
            let mut resent = None;
            s.dispatch(
                &mut cx,
                DispatchMode::All,
                &mut mem,
                |_, mem, (_, _, piece)| {
                    resent = piece
                        .ok_or("retry piece")?
                        .in_place(mem, output, 40, |packet| {
                            if let Some(header) = packet.get_mut(..40) {
                                header.fill(0);
                            }
                        });
                    Ok(())
                },
            )?;
            let resent = resent.ok_or("released sharing still prevents retransmission")?;
            assert!(mem.bytes(&resent).ends_with(&bytes));
            assert_eq!(mem.used(account), used);
            mem.free(resent);
            s.dispose(&mut mem);
            assert!(mem.audit().is_ok());
        }
        Ok(())
    }
}
