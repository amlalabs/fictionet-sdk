#![no_std]
#![forbid(unsafe_code)]
// Aeneas leaves Option::map_or and Option::map_or_else opaque.
#![allow(clippy::option_if_let_else)]
// Aeneas leaves Option's Try and residual conversions opaque.
#![allow(clippy::question_mark)]
//! Translation and storage experiment for a TCP connection and a table of
//! machines. This is not a TCP engine. Protocol decisions stay in `TcpEngineSpec`;
//! these operations exercise its prospective storage and the shared traits.

use fictionet_core::byte_stream::{Buffers, octets::Octets};
use fictionet_core::byte_stream::{Choice, ReceiveBuffer, Refusal};
use fictionet_core::rtt::{Tcp, TcpConfig};
use fictionet_core::{
    Holds, Queue, Room, SM, Source, Table, Time, TimerArmError, TimerTable, Wake,
};

const RECEIVE_WINDOW: u32 = 65_536;

/// Inline receive window size in bytes.
pub const RECEIVE_BYTES: usize = RECEIVE_WINDOW as usize;
/// Number of occupancy bitmap words for the receive window.
pub const RECEIVE_WORDS: usize = 1024;
/// Maximum number of retained send descriptors.
pub const SEND_SLOTS: usize = 64;
/// Number of TCP timer kinds that can be scheduled.
pub const TIMER_KINDS: usize = 12;

/// Addresses include the full IPv6 form; v4 uses the low four octets.
pub struct FourTuple {
    /// Local IP address.
    pub local: [u8; 16],
    /// Remote IP address.
    pub remote: [u8; 16],
    /// Local TCP port.
    pub local_port: u16,
    /// Remote TCP port.
    pub remote_port: u16,
}

/// Phase of the TCP connection lifecycle.
pub enum Phase {
    /// No live connection.
    Closed,
    /// Waiting for an incoming connection.
    Listen,
    /// Sent a SYN and waiting for its acknowledgment.
    SynSent,
    /// Received a SYN and waiting for acknowledgment of the reply.
    SynReceived,
    /// The handshake is complete and data can flow.
    Established,
    /// Sent a FIN and waiting for its acknowledgment or the peer's FIN.
    FinWait1,
    /// Local FIN was acknowledged and the peer's FIN is pending.
    FinWait2,
    /// The peer closed its send direction while the local direction remains open.
    CloseWait,
    /// Both sides sent FINs and the local FIN is still unacknowledged.
    Closing,
    /// Waiting for acknowledgment of the local FIN after the peer closed.
    LastAck,
    /// Retaining the connection tuple after the closing exchange.
    TimeWait,
}

/// Congestion window and recovery accounting.
pub struct Congestion {
    /// Congestion window in bytes.
    pub window: u32,
    /// Slow-start threshold in bytes.
    pub threshold: u32,
    /// Current count of duplicate acknowledgments.
    pub duplicate_acks: u32,
    /// Sequence marker for the recovery boundary.
    pub recovered: u32,
    /// Whether congestion recovery is active.
    pub in_recovery: bool,
    /// Bytes acknowledged for congestion accounting.
    pub acknowledged: usize,
}

/// One retained TCP timestamp sample.
pub struct Timestamp {
    /// Value carried in the TCP timestamp option.
    pub value: u32,
    /// Local time of the timestamp sample.
    pub at: Time,
    /// Sequence number at the end of the sampled range.
    pub end: u32,
}

/// One selective acknowledgment block.
pub struct Sack {
    /// First sequence number of the block.
    pub left: u32,
    /// Sequence number just after the block.
    pub right: u32,
}

/// One retained transmission awaiting acknowledgment.
pub struct Sent<B> {
    /// Initial sequence number of the transmission.
    pub start: u32,
    /// Owned range of transmitted payload.
    pub bytes: Octets<B>,
    /// Local time of the initial transmission.
    pub first_sent: Time,
    /// Whether the range has been retransmitted.
    pub retransmitted: bool,
    /// Whether the transmission includes a SYN.
    pub syn: bool,
    /// Whether the transmission includes a FIN.
    pub fin: bool,
}

/// State retained during connection establishment.
pub struct Handshake {
    /// Whether the connection was opened by the peer.
    pub passive: bool,
    /// Initial send sequence number.
    pub iss: u32,
    /// Whether the initial SYN has been retransmitted.
    pub syn_retransmitted: bool,
    /// Timeout for establishing the connection.
    pub r2_syn: u64,
    /// Maximum segment size advertised by the peer.
    pub peer_mss: Option<u16>,
}

impl Handshake {
    const INITIAL: Self = Self {
        passive: false,
        iss: 0,
        syn_retransmitted: false,
        r2_syn: 300_000,
        peer_mss: None,
    };
}

/// Window scaling negotiation and shifts.
pub struct WindowScale {
    /// Whether window scaling was negotiated.
    pub scaling: bool,
    /// Whether to offer window scaling.
    pub scale_enabled: bool,
    /// Scale applied to the peer's window.
    pub send_scale: u8,
    /// Scale used for advertised local windows.
    pub receive_scale: u8,
    /// Local shift proposed during negotiation.
    pub offered_scale: u8,
}

impl WindowScale {
    const INITIAL: Self = Self {
        scaling: false,
        scale_enabled: true,
        send_scale: 0,
        receive_scale: 0,
        offered_scale: 7,
    };
}

/// FIN tracking and notifications for the closing directions.
pub struct CloseState {
    /// Sequence number of a FIN waiting for preceding data.
    pub held_fin: Option<u32>,
    /// Sequence number of the local FIN.
    pub fin_seq: Option<u32>,
    /// Whether the peer's FIN has been processed.
    pub peer_fin: bool,
    /// Whether the receive end notification was delivered.
    pub end_sent: bool,
    /// Whether the connection close notification is queued.
    pub close_queued: bool,
}

impl CloseState {
    const INITIAL: Self = Self {
        held_fin: None,
        fin_seq: None,
        peer_fin: false,
        end_sent: false,
        close_queued: false,
    };
}

/// Application delivery and send coalescing settings.
pub struct SendPolicy {
    /// Whether to use Nagle's algorithm.
    pub nagle: bool,
    /// Time after which a coalesced send may proceed.
    pub override_timeout: u64,
    /// Whether to report acknowledged application bytes.
    pub report_delivery: bool,
    /// Whether congestion accounting counts acknowledged bytes.
    pub byte_counting: bool,
    /// Numerator of the send window fraction.
    pub send_fraction_numerator: u32,
    /// Denominator of the send window fraction.
    pub send_fraction_denominator: u32,
}

impl SendPolicy {
    const INITIAL: Self = Self {
        nagle: true,
        override_timeout: 200,
        report_delivery: true,
        byte_counting: false,
        send_fraction_numerator: 1,
        send_fraction_denominator: 2,
    };
}

/// IP path settings for outgoing segments.
pub struct IpControl {
    /// Whether the connection uses IPv6.
    pub ipv6: bool,
    /// Current path MTU in bytes.
    pub path_mtu: u32,
    /// Differentiated services value for outgoing packets.
    pub diffserv: u8,
    /// IP time to live or hop limit.
    pub ttl: u8,
    /// Whether the application supplied the route.
    pub route_from_user: bool,
    /// Whether IP errors are reported to the application.
    pub report_errors: bool,
}

impl IpControl {
    const INITIAL: Self = Self {
        ipv6: false,
        path_mtu: 1500,
        diffserv: 0,
        ttl: 64,
        route_from_user: false,
        report_errors: true,
    };
}

/// Negotiation and accounting for the TCP timestamp option.
pub struct TimestampState {
    /// Whether timestamp options can be offered.
    pub timestamps_enabled: bool,
    /// Whether timestamp options were negotiated.
    pub timestamps_active: bool,
    /// Most recent timestamp eligible for PAWS checks.
    pub ts_recent: Option<Timestamp>,
    /// Last timestamp observed from the peer.
    pub last_peer_timestamp: Option<u32>,
    /// Last acknowledgment number used for timestamp selection.
    pub last_ack_sent: u32,
    /// Offset added to local timestamp clock readings.
    pub ts_offset: u32,
    /// Most recent local timestamp sent.
    pub ts_last_sent: u32,
    /// Time origin of the local timestamp clock.
    pub ts_clock_start: Time,
}

impl TimestampState {
    const INITIAL: Self = Self {
        timestamps_enabled: true,
        timestamps_active: false,
        ts_recent: None,
        last_peer_timestamp: None,
        last_ack_sent: 0,
        ts_offset: 0,
        ts_last_sent: 0,
        ts_clock_start: Time(0),
    };
}

/// Explicit congestion notification configuration.
pub struct EcnSettings {
    /// Whether to negotiate explicit congestion notification.
    pub ecn_enabled: bool,
    /// Whether acknowledgment mitigation is enabled.
    pub ack_mitigation: bool,
}

impl EcnSettings {
    const INITIAL: Self = Self {
        ecn_enabled: true,
        ack_mitigation: false,
    };
}

/// Explicit congestion notification state on an established connection.
pub struct EcnState {
    /// Whether explicit congestion notification was negotiated.
    pub ecn_active: bool,
    /// Whether acknowledgments should echo congestion experienced.
    pub echo_ce: bool,
    /// Whether the next segment must report congestion window reduction.
    pub cwr_pending: bool,
    /// Sequence boundary for the current congestion response.
    pub congestion_end: u32,
}

impl EcnState {
    const INITIAL: Self = Self {
        ecn_active: false,
        echo_ce: false,
        cwr_pending: false,
        congestion_end: 0,
    };
}

/// Selective acknowledgment settings and receive state.
pub struct SackState {
    /// Whether to offer selective acknowledgments.
    pub sack_enabled: bool,
    /// Whether the peer permits selective acknowledgments.
    pub sack_peer: bool,
    /// Sequence number that triggered the selective acknowledgment.
    pub sack_trigger: Option<u32>,
}

impl SackState {
    const INITIAL: Self = Self {
        sack_enabled: true,
        sack_peer: false,
        sack_trigger: None,
    };
}

/// Keepalive scheduling and probe accounting.
pub struct KeepAlive {
    /// Whether keepalive probes are enabled.
    pub keep_alive: bool,
    /// Idle time before the first keepalive probe.
    pub keep_idle: u64,
    /// Time between keepalive probes.
    pub keep_interval: u64,
    /// Maximum unanswered probes.
    pub keep_limit: u32,
    /// Number of unanswered probes already sent.
    pub keep_probes: u32,
    /// Time the last peer segment was received.
    pub last_received: Time,
}

impl KeepAlive {
    const INITIAL: Self = Self {
        keep_alive: false,
        keep_idle: 7_200_000,
        keep_interval: 75_000,
        keep_limit: 9,
        keep_probes: 0,
        last_received: Time(0),
    };
}

/// Scalar state, with bounded descriptors in place of unbounded histories.
/// Trusted route lookup remains a caller parameter, not a retained closure.
pub struct Tcb {
    /// Current connection phase.
    pub phase: Phase,
    /// State retained during connection establishment.
    pub handshake: Handshake,
    /// Window scaling negotiation and shifts.
    pub window_scale: WindowScale,
    /// FIN tracking and notifications for the closing directions.
    pub closure: CloseState,
    /// Application delivery and send coalescing settings.
    pub send_policy: SendPolicy,
    /// IP path settings for outgoing segments.
    pub ip: IpControl,
    /// Negotiation and accounting for the TCP timestamp option.
    pub timestamps: TimestampState,
    /// Explicit congestion notification configuration.
    pub ecn_settings: EcnSettings,
    /// Explicit congestion notification state on an established connection.
    pub ecn: EcnState,
    /// Selective acknowledgment settings and receive state.
    pub sack: SackState,
    /// Keepalive scheduling and probe accounting.
    pub keepalive: KeepAlive,
    /// Earliest unacknowledged send sequence number.
    pub snd_una: u32,
    /// Next sequence number to send.
    pub snd_next: u32,
    /// Current send window in bytes.
    pub snd_window: u32,
    /// Sequence number used for the latest send window update.
    pub snd_wl1: u32,
    /// Acknowledgment number used for the latest send window update.
    pub snd_wl2: u32,
    /// Highest send window advertised so far.
    pub max_window: u32,
    /// Furthest receive window edge advertised so far.
    pub max_rcv_right: u32,
    /// Current send urgent pointer, if present.
    pub snd_up: Option<u32>,
    /// Next receive sequence number expected.
    pub rcv_next: u32,
    /// Current receive window in bytes.
    pub rcv_window: u32,
    /// Current receive urgent pointer, if present.
    pub rcv_up: Option<u32>,
    /// Number of bytes already delivered to the application.
    pub delivered: u64,
    /// Most recent local processing time.
    pub now: Time,
    /// Time of the last transmitted segment.
    pub last_sent_at: Time,
    /// Current interval between send-window probes.
    pub probe_interval: u64,
    /// Payload bytes awaiting acknowledgment.
    pub unacked_bytes: usize,
    /// Number of retained segments awaiting acknowledgment.
    pub unacked_segments: usize,
    /// Current round-trip timing sample, if any.
    pub timing: Option<Timestamp>,
    /// Start time of the current challenge acknowledgment interval.
    pub challenge_start: Time,
    /// Challenge acknowledgments sent in the current interval.
    pub challenge_count: u32,
    /// Round-trip time estimator and retransmission timeout state.
    pub rtt: Tcp,
    /// Congestion window and recovery state.
    pub congestion: Congestion,
    /// Retransmission threshold for notifying IP.
    pub r1: u32,
    /// Retransmission timeout after which the connection may close.
    pub r2: Option<u64>,
    /// Maximum challenge acknowledgments per interval.
    pub challenge_limit: u32,
    /// Duration of the challenge acknowledgment interval.
    pub challenge_interval: u64,
    /// Maximum segment size offered by this endpoint.
    pub local_mss: u16,
    /// Maximum receive message size reported by IP.
    pub mms_r: u32,
    /// Numerator of the receive window fraction.
    pub receive_fraction_numerator: u32,
    /// Denominator of the receive window fraction.
    pub receive_fraction_denominator: u32,
    /// Permitted timer scheduling slack.
    pub timer_slack: u64,
    /// Whether to hold the receive window update.
    pub hold_window: bool,
    /// Whether the current receive batch still needs processing.
    pub batch_pending: bool,
}

impl Tcb {
    /// Initializes a closed control block with the storage experiment's defaults.
    #[must_use]
    pub const fn new(cfg: &TcpConfig) -> Self {
        Self {
            phase: Phase::Closed,
            keepalive: KeepAlive::INITIAL,
            sack: SackState::INITIAL,
            ecn: EcnState::INITIAL,
            ecn_settings: EcnSettings::INITIAL,
            timestamps: TimestampState::INITIAL,
            ip: IpControl::INITIAL,
            send_policy: SendPolicy::INITIAL,
            closure: CloseState::INITIAL,
            window_scale: WindowScale::INITIAL,
            handshake: Handshake::INITIAL,
            snd_una: 0,
            snd_next: 0,
            snd_window: 0,
            snd_wl1: 0,
            snd_wl2: 0,
            max_window: 0,
            max_rcv_right: 0,
            snd_up: None,
            rcv_next: 0,
            rcv_window: RECEIVE_WINDOW,
            rcv_up: None,
            delivered: 0,
            now: Time(0),
            last_sent_at: Time(0),
            probe_interval: 1000,
            unacked_bytes: 0,
            unacked_segments: 0,
            timing: None,
            challenge_start: Time(0),
            challenge_count: 0,
            rtt: Tcp::new(cfg),
            congestion: Congestion {
                window: 14_600,
                threshold: u32::MAX,
                duplicate_acks: 0,
                recovered: 0,
                in_recovery: false,
                acknowledged: 0,
            },
            r1: 3,
            r2: Some(300_000),
            challenge_limit: 10,
            challenge_interval: 5000,
            local_mss: 1460,
            mms_r: 1480,
            receive_fraction_numerator: 1,
            receive_fraction_denominator: 2,
            timer_slack: 100,
            hold_window: false,
            batch_pending: false,
        }
    }
}

/// Fixed storage for one TCP connection and its machine.
///
/// Receive bytes and their occupancy bitmap are inline. Payload owners,
/// retransmission records and timers have fixed slot counts.
/// The timestamp, SACK and route capacities are storage choices for this
/// experiment; their eventual protocol admission proofs are not supplied here.
pub struct Connection<M, B> {
    /// Machine stepped for this connection.
    pub machine: M,
    /// Scalar TCP control block.
    pub tcb: Tcb,
    /// Receive window and byte occupancy.
    pub receive: ReceiveBuffer<RECEIVE_BYTES, RECEIVE_WORDS>,
    /// Queue of owned application payload ranges.
    pub send: Buffers<B, SEND_SLOTS>,
    /// Retained transmissions awaiting acknowledgment.
    pub outstanding: Queue<Sent<B>, SEND_SLOTS>,
    /// Retained round-trip timestamp samples.
    pub timestamps: Queue<Timestamp, SEND_SLOTS>,
    /// Selective acknowledgment blocks formed locally.
    pub sacks: Queue<Sack, 4>,
    /// Selective acknowledgment blocks received from the peer.
    pub peer_sacks: Queue<Sack, 4>,
    /// IPv4 source-route entries, when supplied.
    pub source_route: Queue<u32, 9>,
    /// Scheduled timers for this connection.
    pub timers: TimerTable<TIMER_KINDS>,
    /// Owned wire range for retransmitting the SYN.
    pub retained_syn: Option<Octets<B>>,
    /// Owned ranges deferred until the machine can process them.
    pub deferred: Queue<Octets<B>, 2>,
}

impl<M, B: AsRef<[u8]>> Connection<M, B> {
    /// Creates a connection with empty buffers and timers.
    ///
    /// # Panics
    ///
    /// Panics if the shared buffer constructor rejects the fixed send layout.
    pub fn new(machine: M, cfg: &TcpConfig) -> Self {
        let Some(send) = Buffers::new(65_536, 1460, 65_536) else {
            panic!("fixed send layout");
        };
        Self {
            machine,
            tcb: Tcb::new(cfg),
            receive: ReceiveBuffer::new(0),
            send,
            outstanding: Queue::new(),
            timestamps: Queue::new(),
            sacks: Queue::new(),
            peer_sacks: Queue::new(),
            source_route: Queue::new(),
            timers: TimerTable::new(),
            retained_syn: None,
            deferred: Queue::new(),
        }
    }

    /// Inserts received data at a byte offset using the specified receive policy.
    ///
    /// # Errors
    ///
    /// Returns the receive buffer's refusal when the range cannot be retained.
    pub fn receive_bytes(
        &mut self,
        choice: Choice,
        offset: u64,
        bytes: &[u8],
    ) -> Result<(), Refusal> {
        self.receive.insert(choice, offset, bytes)
    }

    /// Queues one owned application range for sending.
    ///
    /// # Errors
    ///
    /// Returns the owned range if it exceeds the limits or fits no free slot.
    pub fn write(&mut self, bytes: Octets<B>) -> Result<(), Octets<B>> {
        self.send.push(bytes)
    }

    /// Removes the oldest range queued for sending.
    pub fn take_write(&mut self) -> Option<Octets<B>> {
        self.send.pop()
    }

    /// Schedules a timer of the given kind for a local time.
    ///
    /// # Errors
    ///
    /// Returns a timer error if the kind or deadline cannot be scheduled.
    pub const fn arm(&mut self, kind: usize, at: Time) -> Result<(), TimerArmError> {
        self.timers.arm(kind, at)
    }
}

/// The host's table contains machines by value. Forwarding a step borrows
/// one row and completes that borrow before another table operation.
pub struct Connections<M, B, const N: usize> {
    /// Connection slots keyed by their network four-tuple.
    pub rows: Table<FourTuple, Connection<M, B>, N>,
}

impl<M, B, const N: usize> Connections<M, B, N> {
    /// Creates an empty connection table.
    #[must_use]
    pub fn new() -> Self {
        Self { rows: Table::new() }
    }

    /// Inserts the candidate when the table has room and returns its row index.
    ///
    /// The caller keeps ownership of the candidate when the table is full.
    pub fn insert(
        &mut self,
        candidate: &mut Option<(FourTuple, Connection<M, B>)>,
    ) -> Option<usize> {
        let Some((key, connection)) = candidate.take() else {
            return None;
        };
        match self.rows.insert(key, connection) {
            Ok(index) => Some(index),
            Err(refused) => {
                *candidate = Some(refused);
                None
            }
        }
    }

    /// Removes a live row and returns its key and owned connection.
    pub const fn remove(&mut self, row: usize) -> Option<(FourTuple, Connection<M, B>)> {
        self.rows.remove(row)
    }

    /// Steps a live connection in place with the given input source.
    pub fn step_row<I, S: Source<I>>(
        &mut self,
        row: usize,
        now: Time,
        input: &mut S,
    ) -> Option<Time>
    where
        M: SM<I>,
    {
        match self.rows.get_mut(row) {
            Some(connection) => connection.machine.step(now, input),
            None => None,
        }
    }

    /// Whether the selected machine can accept an input.
    pub fn room<I>(&self, row: usize) -> bool
    where
        M: Room<I>,
    {
        match self.rows.get(row) {
            Some(connection) => connection.machine.room(),
            None => false,
        }
    }

    /// Whether the selected machine holds an output.
    pub fn holds<O>(&self, row: usize) -> bool
    where
        M: Holds<O>,
    {
        match self.rows.get(row) {
            Some(connection) => connection.machine.holds(),
            None => false,
        }
    }

    /// Takes one output from the selected machine.
    pub fn take<O>(&mut self, row: usize) -> Option<O>
    where
        M: Source<O>,
    {
        match self.rows.get_mut(row) {
            Some(connection) => connection.machine.next(),
            None => None,
        }
    }

    /// Returns the selected machine's next wake time.
    pub fn wake(&self, row: usize) -> Option<Time>
    where
        M: Wake,
    {
        match self.rows.get(row) {
            Some(connection) => connection.machine.wake(),
            None => None,
        }
    }
}

impl<M, B, const N: usize> Default for Connections<M, B, N> {
    fn default() -> Self {
        Self::new()
    }
}
