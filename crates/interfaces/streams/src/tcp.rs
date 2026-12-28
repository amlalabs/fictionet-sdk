//! TCP host boundary types shared between `crates/layers/tcp` and the framework
//! (`crates/layers/*/verification/rfc-form`).
//!
//! Pure data definitions with no protocol rules: local connection names,
//! RFC 9293 section 3.10 call errors, asynchronous upward reports, RFC 9293
//! section 3.3.2 connection states, passive listener address bindings,
//! per-connection settings, and the unified host call/answer boundary
//! (`TcpHostCall` / `TcpHostAnswer`).

use fictionet_core::Address;

/// A local connection name (RFC 9293 section 3.9.1.1): the table slot and
/// monotonic OPEN generation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TcpName {
    /// The row's index in the connection table.
    pub row: usize,
    /// The row's OPEN generation when the connection was named.
    pub generation: u64,
}

/// Why a TCP host call was refused and not serviced (RFC 9293 section 3.10).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TcpError {
    /// "error: connection does not exist" (sections 3.10.2 to 3.10.6).
    ConnectionDoesNotExist,
    /// "error: connection closing" (sections 3.10.2, 3.10.3, 3.10.4).
    ConnectionClosing,
    /// "error: connection already exists" (section 3.10.1).
    ConnectionAlreadyExists,
    /// "error: remote socket unspecified" (sections 3.10.1, 3.10.2).
    RemoteSocketUnspecified,
    /// Active OPEN to an invalid remote IP address (section 3.9.1.1, MUST-46).
    InvalidRemote,
    /// "error: insufficient resources" (sections 3.10.1, 3.10.2, 3.10.3).
    InsufficientResources,
    /// A RECEIVE on a connection the peer reset, once every octet received
    /// in order was read (section 3.10.7.4).
    ConnectionReset,
    /// The same, where a reset or a hard ICMP error ended the connection
    /// before its handshake finished (section 3.10.7.4).
    ConnectionRefused,
    /// The same, where a timeout ended the connection: the user timeout
    /// (section 3.10.8), R2 (section 3.8.3) or unanswered keep-alives
    /// (section 3.8.4).
    ConnectionTimedOut,
    /// A local port already in use. The TCP layer never answers it: several
    /// passive OPENs may listen on one local port (RFC 793 section 2.7).
    PortInUse,
    /// "error: connection illegal for this process" when an active OPEN uses local port zero (section 3.10.1).
    ConnectionIllegal,
}

/// What TCP tells the application asynchronously (RFC 9293 sections 3.6,
/// 3.8.3, 3.8.5, 3.9.1.8, 3.10.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TcpReport {
    /// Normal close (FIN handshake or TIME-WAIT completion; MUST-12).
    ClosedNormally,
    /// Aborted (peer RST or R2 timeout; MUST-12).
    Aborted,
    /// "connection refused": a peer RST in SYN-RECEIVED reached from
    /// SYN-SENT (RFC 9293 §3.10.7.4).
    Refused,
    /// Aborted due to user timeout (RFC 9293 §3.10.8, §3.9.1.1).
    UserTimeout,
    /// "error: closing" for queued SENDs on CLOSE in SYN-SENT (§3.10.4).
    Closing,
    /// Soft ICMP error arrived (MUST-47).
    Icmp {
        /// `ICMPv6` when true, IPv4 ICMP when false.
        ipv6: bool,
        /// ICMP Type.
        kind: u8,
        /// ICMP Code.
        code: u8,
    },
    /// Excessive retransmissions reached R1 (MUST-20, MUST-47).
    ExcessiveRetransmission,
    /// Urgent pointer arrived or advanced (MUST-32, MUST-33).
    Urgent {
        /// Octets of urgent data remaining to be read.
        remaining: u64,
    },
    /// A reset returned a passively opened connection to LISTEN (RFC 9293
    /// §3.10.7.4) after SEND had queued octets for it (§3.10.2): they went
    /// with that connection, unsent. The listener stays open.
    Abandoned {
        /// Octets dropped so since the last such report.
        octets: u64,
    },
}

/// An asynchronous report tagged with the connection's local name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TcpRowReport {
    /// The connection's local name.
    pub name: TcpName,
    /// The asynchronous report.
    pub report: TcpReport,
}

/// The non-CLOSED connection states of RFC 9293 section 3.3.2, answered by
/// STATUS (section 3.10.6; CLOSED answers `TcpError::ConnectionDoesNotExist`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TcpState {
    /// Waiting for a connection request.
    Listen,
    /// Active connection request sent.
    SynSent,
    /// Connection request received and answered.
    SynReceived,
    /// Open connection.
    Established,
    /// Closed locally; FIN not yet acknowledged.
    FinWait1,
    /// Closed locally; FIN acknowledged.
    FinWait2,
    /// Closed by the peer.
    CloseWait,
    /// Closed by both ends at once.
    Closing,
    /// Closed by the peer, then locally.
    LastAck,
    /// Waiting out old segments (2 MSL).
    TimeWait,
}

/// The local address a passive OPEN listens on (RFC 9293 section 3.9.1.1,
/// MUST-43).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TcpBound {
    /// Every local address.
    Any,
    /// This IPv4 address alone.
    V4(u32),
    /// This IPv6 address alone.
    V6(u128),
}

/// Per-connection IP TTL / Hop Limit setting (RFC 9293 section 3.9.2, MUST-49).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TcpHopLimit {
    /// Use the IP layer's default hop limit.
    Default,
    /// Use this explicit hop limit (zero is ignored per RFC 1122 section 3.2.1.7).
    Set(u8),
}

/// A per-connection setting applied through [`TcpHostCall::Set`] or
/// [`crate::Calls::set`].
///
/// Covers RFC 9293 MUST-17, MUST-20, MUST-21, MUST-24, MUST-27, MUST-48,
/// MUST-49, SHLD-20, RFC 7323, RFC 3168, RFC 5961, and RFC 9438.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TcpSetting {
    /// Enable or disable Nagle's algorithm (MUST-17).
    Nagle(bool),
    /// Set the data retransmission threshold R2 in milliseconds (`u64::MAX` for infinity; MUST-21).
    R2Ms(u64),
    /// Set the R1 retransmission threshold in milliseconds (MUST-20).
    R1Ms(u64),
    /// Set the user timeout in milliseconds (`u64::MAX` for none; section 3.9.1.1).
    UserTimeoutMs(u64),
    /// Set the keep-alive interval in milliseconds (`u64::MAX` for off; MUST-24, MUST-27).
    KeepAliveMs(u64),
    /// Set the time between unanswered keep-alives in milliseconds (Linux
    /// `tcp_keepalive_intvl`, default 75 s).
    KeepAliveIntvlMs(u64),
    /// Set how many unanswered keep-alives delete the connection when no
    /// user timeout is set (Linux `tcp_keepalive_probes`, default 9).
    KeepAliveProbes(u8),
    /// Set the orphan FIN-WAIT-2 timeout in milliseconds. The setting is capped
    /// at 120 seconds. Values below the retransmission floor use that floor.
    FinTimeoutMs(u64),
    /// Enable or disable asynchronous `ERROR_REPORT` upcalls (SHLD-20).
    Reports(bool),
    /// Set the per-connection Diffserv / TOS octet (MUST-48).
    Tos(u8),
    /// Set the per-connection IP TTL / Hop Limit (MUST-49).
    HopLimit(TcpHopLimit),
    /// Enable or disable offering RFC 7323 Timestamps in the handshake.
    Timestamps(bool),
    /// Enable or disable RFC 3168 ECN negotiation.
    Ecn(bool),
    /// Set the delayed-ACK interval in milliseconds (clamped to at most 200 ms).
    AckDelayMs(u64),
    /// Select RFC 9438 CUBIC (`true`) or RFC 5681 Reno (`false`).
    Cubic(bool),
    /// Set the RFC 5961 section 7 per-second challenge-ACK rate limit.
    ChallengeAckLimit(u32),
    /// Set the RFC 5961 section 7 challenge-ACK rate-limit window interval in milliseconds.
    ChallengeAckIntervalMs(u64),
}

/// A call of the application on a TCP host (RFC 9293 sections 3.9.1.1 to
/// 3.9.1.6 and per-connection settings).
///
/// SEND and RECEIVE are made in place: the caller writes the octets it
/// sends into the send room and reads the octets it receives where they
/// lie, and the call says how many.
#[derive(Clone, Copy, Debug)]
pub enum TcpHostCall {
    /// Active OPEN on slot `row` (RFC 9293 section 3.10.1).
    OpenActive {
        /// Connection table row index.
        row: usize,
        /// Local IP address.
        local_address: Address,
        /// Local port.
        local_port: u16,
        /// Remote IP address.
        remote_address: Address,
        /// Remote port.
        remote_port: u16,
    },
    /// Passive OPEN on slot `row` (RFC 9293 section 3.10.1).
    OpenPassive {
        /// Connection table row index.
        row: usize,
        /// Local port.
        local_port: u16,
        /// Local address binding.
        bound: TcpBound,
    },
    /// SEND on `name` (RFC 9293 section 3.10.2) of the first `count`
    /// octets of the send room, which the caller wrote there in place
    /// (the host's `send_room`).
    SendWritten {
        /// Local connection name.
        name: TcpName,
        /// The octets the caller wrote at the start of the send room.
        count: usize,
        /// URGENT flag (RFC 9293 section 3.8.5).
        urgent: bool,
    },
    /// RECEIVE on `name` (RFC 9293 section 3.10.3): the caller read the
    /// first `count` ready octets where they lie (the host's `readable`).
    ReceiveRead {
        /// Local connection name.
        name: TcpName,
        /// The ready octets the caller read.
        count: usize,
    },
    /// CLOSE on `name` (RFC 9293 section 3.10.4).
    Close {
        /// Local connection name.
        name: TcpName,
    },
    /// Releases `name` and closes its send side. The name is invalidated
    /// immediately, and the transport finishes the close.
    Release {
        /// Local connection name.
        name: TcpName,
    },
    /// ABORT on `name` (RFC 9293 section 3.10.5).
    Abort {
        /// Local connection name.
        name: TcpName,
    },
    /// STATUS on `name` (RFC 9293 section 3.10.6).
    Status {
        /// Local connection name.
        name: TcpName,
    },
    /// Apply a per-connection setting on `name`.
    Set {
        /// Local connection name.
        name: TcpName,
        /// Setting to apply.
        setting: TcpSetting,
    },
}

/// STATUS of a live connection (RFC 9293 section 3.10.6): its state, the
/// octets on each side, and its two sockets ("local socket, remote
/// socket").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TcpStatus {
    /// The connection state.
    pub state: TcpState,
    /// Octets ready to read ("number of octets awaiting acceptance").
    pub ready: usize,
    /// Octets in the send buffer, sent and not acknowledged or not yet
    /// sent ("send buffer").
    pub queued: usize,
    /// Free room in the send buffer: the most a SEND takes now.
    pub room: usize,
    /// This end's CLOSE was given: no SEND follows.
    pub closed_here: bool,
    /// The peer's FIN came: no octet follows the ready ones.
    pub closed_there: bool,
    /// The local address.
    pub local_address: Address,
    /// The local port.
    pub local_port: u16,
    /// The remote address.
    pub remote_address: Address,
    /// The remote port.
    pub remote_port: u16,
}

/// What a TCP host answers a [`TcpHostCall`] with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TcpHostAnswer {
    /// OPEN succeeded and returned the local connection name.
    Named(TcpName),
    /// SEND, CLOSE, ABORT, or SET was taken.
    Taken,
    /// RECEIVE took this many of the ready octets: as many as the caller
    /// read, or all of them when it read more than there were.
    Received(usize),
    /// STATUS of a live connection.
    Status(TcpStatus),
    /// Call was refused and not serviced (RFC 9293 section 3.10).
    Refused(TcpError),
}
