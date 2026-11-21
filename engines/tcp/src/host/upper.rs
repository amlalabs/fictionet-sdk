//! What crosses `Tcp`'s upper side: the many-streams interface
//! (`fictionet_interface_streams`, Lean `ByteStream.Many`) with TCP's own
//! facts, and the calls of IP's that stay a separate input.
//!
//! Down, a many-streams command: OPEN, active (`Open`) or passive
//! (`Listen`), with OPEN's parameters ([`Endpoint`]); a call on a slot,
//! RFC 9293 3.9.1's SEND (with [`SendParams`]), RECEIVE, CLOSE and ABORT;
//! and STATUS. Up, a many-streams event: the slot an OPEN made (`Named`,
//! the pool's handle) or its buffers back (`Refused`), `Opened` with the
//! socket pair, what a slot tells ([`Fact`], rfc/tcp's `CallError`,
//! octets ready to read), room to write, STATUS's answer ([`Status`]), and
//! `Closed` with the slot's buffers.
//!
//! The settings RFC 9293 lets the application choose for one connection
//! are parameters of OPEN and SEND, as 3.9.1 puts them ([`Changes`]).
//!
//! Clones of types with an `Option` field are written as copies: a derived
//! clone would call `Option`'s, which Aeneas leaves as an axiom.

use fictionet_core::endpoints::Advice;
use fictionet_core::net::Address;
use fictionet_interface_streams as streams;

use super::rows::{Listening, Socket, SocketPair};
use crate::{CallError, Dscp, Mptcp, Report, State, Threshold};

/// RFC 9293 section 3.8.4: keep-alives on or off for one connection
/// (MUST-24) and the idle time before the first probe (MUST-27), in
/// milliseconds.
#[derive(Debug)]
pub struct KeepAlive {
    /// Whether probes are sent.
    pub on: bool,
    /// The idle time before the first probe, in milliseconds.
    pub idle_ms: u64,
}

impl Clone for KeepAlive {
    fn clone(&self) -> Self {
        *self
    }
}

impl Copy for KeepAlive {}

/// The settings RFC 9293 lets the application choose for one connection,
/// each `None` when the call leaves it as it is. They come with OPEN and,
/// for those the RFC lets the application change later, with SEND:
///
/// - `timeout`: OPEN's and SEND's "[, timeout]" (section 3.9.1.1: "The
///   timeout, if present, permits the caller to set up a timeout for all
///   data submitted to TCP"; section 3.9.1.2: "If a timeout is specified,
///   the current user timeout for this connection is changed to the new
///   one"), in milliseconds.
/// - `diffserv`: OPEN's "[, Diffserv field]" (section 3.9.1.1, MUST-48);
///   section 3.9.1.9: "the application SHOULD be able to change the
///   Differentiated Services field during the connection lifetime
///   (SHLD-21)". RFC 9293 names that change as a call of its own; it comes
///   with SEND here, since the many-streams interface has no such call.
/// - `nagle`: section 3.7.4: "there MUST be a way for an application to
///   disable the Nagle algorithm on an individual connection (MUST-17)".
/// - `r2`: section 3.8.3 (d): "An application MUST (MUST-21) be able to set
///   the value for R2 for a particular connection"; `Some(None)` is R2
///   "infinity", the example the RFC gives.
/// - `keep_alive`: section 3.8.4: "the application MUST be able to turn
///   them on or off for each TCP connection (MUST-24)", and the interval
///   "MUST be configurable (MUST-27)".
/// - `reports`: section 3.9.1.8: "an application program that does not want
///   to receive such ERROR_REPORT calls SHOULD be able to effectively
///   disable these calls (SHLD-20)".
///
/// Section 3.9.1 names no call for the last four, and section 3.9.1
/// allows "combinations or subsets of the basic functions in single
/// calls": they come with OPEN and SEND.
#[derive(Debug)]
pub struct Changes {
    /// The user timeout, in milliseconds.
    pub timeout_ms: Option<u64>,
    /// The Differentiated Services codepoint.
    pub diffserv: Option<Dscp>,
    /// Whether the Nagle algorithm runs.
    pub nagle: Option<bool>,
    /// R2 for data segments; `Some(None)` is infinity.
    pub r2: Option<Option<Threshold>>,
    /// Keep-alives.
    pub keep_alive: Option<KeepAlive>,
    /// Whether asynchronous reports (ERROR_REPORT) are given.
    pub reports: Option<bool>,
}

impl Clone for Changes {
    fn clone(&self) -> Self {
        *self
    }
}

impl Copy for Changes {}

impl Changes {
    /// Nothing changed.
    #[must_use]
    pub const fn kept() -> Self {
        Self {
            timeout_ms: None,
            diffserv: None,
            nagle: None,
            r2: None,
            keep_alive: None,
            reports: None,
        }
    }
}

/// OPEN's parameters besides the sockets (RFC 9293 section 3.9.1.1:
/// "OPEN (local port, remote socket, active/passive [, timeout] [,
/// Diffserv field] [, security/compartment] [, local IP address] [,
/// options])"): the settings it chooses for the connection, and two that
/// only an OPEN sets.
///
/// No security/compartment is carried: `rfc/tcp`'s calls have none.
#[derive(Debug)]
pub struct OpenOptions {
    /// The timeout, the Diffserv field and the other settings.
    pub changes: Changes,
    /// Section 3.8.3: R2 for the SYN, "set large enough to provide
    /// retransmission of the segment for at least 3 minutes (MUST-23)";
    /// `Some(None)` is infinity.
    pub r2_syn: Option<Option<Threshold>>,
    /// Section 3.9.2: "The TTL value used to send TCP segments MUST be
    /// configurable (MUST-49)".
    pub ttl: Option<u8>,
    /// "[, options]": MPTCP options (RFC 8684 section 3) for the SYN, and
    /// every SYN sent again, until the handshake is over.
    pub mptcp: Mptcp,
}

impl Clone for OpenOptions {
    fn clone(&self) -> Self {
        *self
    }
}

impl Copy for OpenOptions {}

impl OpenOptions {
    /// The connection's settings as the host's settings make them.
    #[must_use]
    pub const fn kept() -> Self {
        Self {
            changes: Changes::kept(),
            r2_syn: None,
            ttl: None,
            mptcp: Mptcp::empty(),
        }
    }
}

/// What an OPEN names (RFC 9293 section 3.9.1.1): the local socket, the
/// remote socket, and OPEN's other parameters.
///
/// An active OPEN (`streams::Command::Open`) needs the remote socket; port
/// 0 asks for an ephemeral port (RFC 6056 section 3.3.3), and no local
/// address asks IP for one (MUST-44). A passive OPEN
/// (`streams::Command::Listen`) needs a port; "A passive OPEN may have
/// either a fully specified remote socket to wait for a particular
/// connection or an unspecified remote socket to wait for any call", and
/// may leave the local address open (MUST-43).
#[derive(Debug)]
pub struct Endpoint {
    /// "local IP address", or `None`.
    pub address: Option<Address>,
    /// "local port".
    pub port: u16,
    /// "remote socket", or `None`.
    pub remote: Option<Socket>,
    /// The other parameters.
    pub options: OpenOptions,
}

impl Clone for Endpoint {
    fn clone(&self) -> Self {
        *self
    }
}

impl Copy for Endpoint {}

/// RFC 9293 section 3.10.1: whether an OPEN names the remote socket.
impl streams::Endpoint for Endpoint {
    fn remote_specified(&self) -> bool {
        self.remote.is_some()
    }
}

impl Endpoint {
    /// What a passive OPEN on this endpoint listens on.
    #[must_use]
    pub const fn listening(&self) -> Listening {
        Listening {
            address: self.address,
            port: self.port,
            remote: self.remote,
        }
    }
}

/// SEND's parameters besides the octets (RFC 9293 section 3.9.1.2: "SEND
/// (local connection name, buffer address, byte count, URGENT flag [,
/// PUSH flag] [, timeout])"), with the settings SEND may change
/// ([`Changes`]; its timeout is SEND's).
#[derive(Debug)]
pub struct SendParams {
    /// "URGENT flag".
    pub urgent: bool,
    /// "PUSH flag".
    pub push: bool,
    /// The timeout and the settings it changes.
    pub changes: Changes,
    /// MPTCP options (RFC 8684 section 3) for the segments that carry the
    /// SEND's first octet, sent and sent again, until it is acknowledged;
    /// with no octets, for the next segment the connection sends. A SEND
    /// with options waits while the last ones given are still carried.
    pub mptcp: Mptcp,
}

impl Clone for SendParams {
    fn clone(&self) -> Self {
        *self
    }
}

impl Copy for SendParams {}

impl SendParams {
    /// SEND with these flags, changing nothing else.
    #[must_use]
    pub const fn flags(urgent: bool, push: bool) -> Self {
        Self {
            urgent,
            push,
            changes: Changes::kept(),
            mptcp: Mptcp::empty(),
        }
    }
}

/// What a slot tells besides octets ready, room and refused calls: one of
/// `rfc/tcp`'s reports (RFC 9293 sections 3.6, 3.8.3, 3.8.5, 3.9.1.8 and
/// 3.10.7.4), or the MPTCP options a segment carried.
#[derive(Clone, Copy, Debug)]
pub enum Fact {
    /// A report.
    Report(Report),
    /// The MPTCP options of a segment the connection took (RFC 8684
    /// section 3), told before what the segment's octets make ready.
    Mptcp(Mptcp),
}

/// RFC 9293 section 3.9.1.5: STATUS's answer, from the connection's state
/// and windows: of "local socket, remote socket, local connection name,
/// receive window, send window, connection state, number of buffers
/// awaiting acknowledgment, number of buffers pending receipt, urgent
/// state, Diffserv field value, security/compartment, and transmission
/// timeout", the ones the TCB holds. The local connection name is the slot
/// the event names; the sockets are the ones OPEN named and `Opened` told
/// (`Tcp::pair`); no security/compartment is kept. "Depending on the state
/// of the connection, or on the implementation itself, some of this
/// information may not be available or meaningful."
#[derive(Debug)]
pub struct Status {
    /// "connection state".
    pub state: State,
    /// "receive window": RCV.WND.
    pub receive_window: u64,
    /// "send window": SND.WND.
    pub send_window: u64,
    /// "number of buffers awaiting acknowledgment": octets SEND gave that
    /// are not yet acknowledged.
    pub unacknowledged: u64,
    /// "number of buffers pending receipt": octets received and ready to
    /// read.
    pub ready: u64,
    /// "urgent state": the urgent octets still to be read (section 3.8.5,
    /// MUST-33).
    pub urgent: u64,
    /// "Diffserv field value": the DSCP.
    pub diffserv: u8,
    /// "transmission timeout": when the user timeout ends the connection,
    /// in milliseconds of the connection's clock, or `None`.
    pub timeout_at: Option<u64>,
}

impl Clone for Status {
    fn clone(&self) -> Self {
        *self
    }
}

impl Copy for Status {}

/// A command from above, the many-streams interface's, slots named by the
/// pool's handle `H`.
pub type Command<H, B, F> = streams::Command<H, Endpoint, F, B, SendParams>;

/// A call on one slot.
pub type StreamCall<B> = streams::Call<B, SendParams>;

/// An event for above, the many-streams interface's.
pub type Event<H, F> = streams::Event<H, SocketPair, F, Status, Fact, CallError>;

/// What a slot tells.
pub type Notice = streams::Notice<Fact, CallError>;

/// IP's calls that pass through TCP (RFC 1122 section 3.4), and recovery:
/// a separate input from the many-streams commands.
pub enum Query {
    /// `GET_SRCADDR(remote, TOS)`.
    SourceAddress {
        /// Remote destination for the selection.
        remote: Address,
        /// Requested type of service.
        tos: u8,
    },
    /// `GET_MAXSIZES(local, remote, TOS)`.
    MaxSizes {
        /// Local address of the path.
        local_address: Address,
        /// Remote address of the path.
        remote: Address,
        /// Requested type of service.
        tos: u8,
    },
    /// `ADVISE_DELIVPROB`: pass a delivery problem indication to IP.
    Advise(Advice),
    /// RFC 9293 section 3.4.3: the host lost its memory of sequence
    /// numbers (`TcpSpec.HostStep.recover`): every record and waiting IP
    /// request goes, and the host keeps quiet for one MSL.
    Recover,
}

/// The answer to a query.
#[derive(Debug)]
pub enum Answer {
    /// Result of a source address request.
    Source {
        /// Requested remote destination.
        remote: Address,
        /// Requested type of service.
        tos: u8,
        /// Selected local address, if IP found one.
        result: Option<Address>,
    },
    /// The path's sizes in TCP segment octets (`MMS_R`, `MMS_S`).
    MaxSizes {
        /// Local address of the path.
        local_address: Address,
        /// Remote address of the path.
        remote: Address,
        /// Requested type of service.
        tos: u8,
        /// `MMS_R`.
        receive: usize,
        /// `MMS_S`.
        send: usize,
    },
    /// The delivery problem indication queued for IP.
    Advised(Advice),
}

/// Whether a connection in `state` has finished its handshake: one of the
/// synchronized states of RFC 9293 section 3.5.2, "ESTABLISHED, FIN-WAIT-1,
/// FIN-WAIT-2, CLOSE-WAIT, CLOSING, LAST-ACK, TIME-WAIT".
#[must_use]
pub const fn opened(state: State) -> bool {
    match state {
        State::Established
        | State::FinWaitOne
        | State::FinWaitTwo
        | State::CloseWait
        | State::Closing
        | State::LastAck
        | State::TimeWait => true,
        State::Closed | State::Listen | State::SynSent | State::SynReceived => false,
    }
}
