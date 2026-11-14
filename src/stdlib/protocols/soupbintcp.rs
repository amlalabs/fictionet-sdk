//! SoupBinTCP 3.0: packets, a framer, and caller-driven client and server
//! sessions, with no I/O and no clocks.
//!
//! SoupBinTCP is Nasdaq's point-to-point session protocol over TCP. A
//! server streams sequenced messages (ITCH, OUCH and similar feeds) to one
//! client and a client sends unsequenced messages back. After a broken
//! connection the client logs in again with its session and next sequence
//! number, and the server carries on from there. This module follows the
//! [SoupBinTCP 3.00 specification](https://www.nasdaqtrader.com/content/technicalsupport/specifications/dataproducts/soupbintcp.pdf).
//! Section numbers below are that document's.
//!
//! Every packet is a two-byte big-endian length, one type byte and a payload
//! (1.1). The length counts the type byte and the payload. [`Packet`] is one
//! whole packet, length prefix included, read and written through
//! [`Wire`]. [`codec::Frames<Packet>`](fictionet::stdlib::codec::Frames) reads packets from a byte stream for a
//! [`Stream`](fictionet::stdlib::codec::Stream). A packet that frames but
//! does not parse is an item (`Err`), so a session can close the
//! connection as it chooses. A length prefix over the configured limit
//! ends the stream with [`FrameError::TooLong`]. Writers, sessions and
//! refused packet items use [`Error`].
//!
//! [`Client`] and [`Server`] are the session rules: login (1.2, 2.2.1,
//! 2.3.1), heartbeats once a side has sent nothing for one second and an
//! idle timeout of 15 seconds without input (1.3), implied sequence numbers
//! of sequenced data (2.2.3), logout (2.3.4) and end of session (1.4,
//! 2.2.5). Time is milliseconds from a monotonic clock the caller reads.
//! Each operation returns the [`Action`]s to perform, in order: packets to
//! write, then events.
//!
//! ```
//! use fictionet::stdlib::protocols::session::Action;
//! use fictionet::stdlib::codec::Frames;
//! use fictionet::stdlib::codec::{Stream, Wire};
//! use fictionet::stdlib::codec::field::Alpha;
//! use fictionet::stdlib::protocols::soupbintcp::{Client, Event, Login, Packet, Server, Timers};
//!
//! let login = Login {
//!     username: Alpha::right_padded("ALICE")?,
//!     password: Alpha::right_padded("SECRET")?,
//!     session: Alpha::blank(),
//!     sequence: 1,
//! };
//! let mut client = Client::new(login, Timers::default(), 0)?;
//! let mut server = Server::new(Timers::default(), 0)?;
//!
//! // The client's login request crosses the wire as bytes.
//! let mut wire = Vec::new();
//! for action in client.start(0)? {
//!     if let Action::Send(packet) = action {
//!         packet.write(&mut wire)?;
//!     }
//! }
//! let mut frames = Stream::new(Frames::<Packet>::default());
//! assert_eq!(frames.push(&wire), wire.len());
//! let frame = frames.next().unwrap().unwrap();
//! let actions = server.receive_frame(&frame, 10)?;
//! assert!(matches!(&actions[..], [Action::Event(Event::LoginRequested(_))]));
//!
//! // World code checks the credentials and picks the session.
//! let session = Alpha::left_padded("20261006")?;
//! for action in server.accept(session, 1, 10)? {
//!     if let Action::Send(packet) = action {
//!         client.receive(&packet, 20)?;
//!     }
//! }
//! let data = server.send(b"hello", 30)?;
//! let events = client.receive(&data, 40)?;
//! assert_eq!(events, [Action::Event(Event::Sequenced { sequence: 1 })]);
//! assert_eq!(client.next_sequence(), 2);
//!
//! // A second of silence: the server owes a heartbeat.
//! assert_eq!(server.tick(1030)?, [Action::Send(Packet::ServerHeartbeat)]);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

use fictionet::stdlib::codec::Wire;
use fictionet::stdlib::codec::field::Alpha;
use fictionet::stdlib::protocols::session::{self, Action};

/// Bytes in the length prefix.
pub const LENGTH_PREFIX: usize = 2;
/// The most payload bytes one packet can carry: the length field counts
/// the type byte, and holds at most 65535.
pub const MAX_PAYLOAD: usize = u16::MAX as usize - 1;
/// The largest packet, length prefix included.
pub const MAX_PACKET: usize = LENGTH_PREFIX + 1 + MAX_PAYLOAD;
/// Bytes in a session field (2.2.1, 2.3.1).
pub const SESSION_LENGTH: usize = 10;
/// Bytes in the login username field (2.3.1).
pub const USERNAME_LENGTH: usize = 6;
/// Bytes in the login password field (2.3.1).
pub const PASSWORD_LENGTH: usize = 10;
/// ASCII digits in a sequence number field (2.2.1, 2.3.1).
pub const SEQUENCE_LENGTH: usize = 20;
/// Silence on the sending side after which a heartbeat is due (1.3).
pub const HEARTBEAT_INTERVAL_MS: u64 = 1000;
/// Silence on the receiving side after which the link is down (1.3).
pub const IDLE_TIMEOUT_MS: u64 = 15_000;
/// Time allowed between connecting and completing login (2.3.1).
pub const LOGIN_TIMEOUT_MS: u64 = 30_000;
/// The longest timer a session accepts: one day.
pub const MAX_TIMER_MS: u64 = 86_400_000;

/// Why bytes, a value or a session operation were refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The length prefix disagrees with the bytes, or with the fixed size
    /// of the packet's type.
    Length,
    /// A payload is longer than [`MAX_PAYLOAD`].
    TooLong,
    /// An unknown packet type byte.
    Type(u8),
    /// An alphanumeric field has a byte outside printable ASCII.
    Field,
    /// A numeric field is not digits padded with spaces, or does not fit
    /// in 64 bits.
    Number,
    /// An unknown login reject code (2.2.2).
    Reason(u8),
    /// The session's state does not allow this operation.
    State,
    /// A time earlier than one already passed in.
    Time,
    /// A sequence number would pass `u64::MAX`.
    Sequence,
    /// A timer is zero or longer than [`MAX_TIMER_MS`].
    Config,
}
fictionet::error_display!(Error, f, {
    Error::Length => f.write_str("SoupBinTCP packet length is wrong"),
    Error::TooLong => f.write_str("SoupBinTCP payload is too long"),
    Error::Type(t) => write!(f, "unknown SoupBinTCP packet type {t:#04x}"),
    Error::Field => f.write_str("SoupBinTCP alphanumeric field is invalid"),
    Error::Number => f.write_str("SoupBinTCP numeric field is invalid"),
    Error::Reason(r) => write!(f, "unknown SoupBinTCP reject code {r:#04x}"),
    Error::State => f.write_str("SoupBinTCP session state does not allow this"),
    Error::Time => f.write_str("time went backwards"),
    Error::Sequence => f.write_str("SoupBinTCP sequence number is exhausted"),
    Error::Config => f.write_str("SoupBinTCP timer is out of range"),
});

/// A fault that ends a SoupBinTCP packet stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrameError {
    /// The length prefix describes a payload over the configured limit.
    TooLong,
}
fictionet::error_display!(FrameError, f, {
    FrameError::TooLong => f.write_str("SoupBinTCP payload is too long"),
});

/// Reads an alphanumeric field of exactly `N` bytes. Alphanumeric fields
/// are printable ASCII: a byte outside 0x20..=0x7e refuses the packet.
fn read_alpha<const N: usize>(b: &[u8]) -> Result<Alpha<N>, Error> {
    let bytes = b.try_into().map_err(|_| Error::Length)?;
    Alpha::new(bytes).map_err(|_| Error::Field)
}

/// Why a server refused a login (2.2.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RejectReason {
    /// "A": the username and password do not match.
    NotAuthorized,
    /// "S": the requested session is invalid or not available.
    SessionNotAvailable,
}
impl RejectReason {
    /// The code byte on the wire.
    pub fn code(self) -> u8 {
        match self {
            RejectReason::NotAuthorized => b'A',
            RejectReason::SessionNotAvailable => b'S',
        }
    }
    /// The reason a code byte names.
    pub fn from_code(code: u8) -> Result<Self, Error> {
        match code {
            b'A' => Ok(RejectReason::NotAuthorized),
            b'S' => Ok(RejectReason::SessionNotAvailable),
            other => Err(Error::Reason(other)),
        }
    }
}

/// The fields of a Login Request Packet (2.3.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Login {
    /// Username, padded on the right with spaces. Case-insensitive, so
    /// it compares with [`Alpha::matches`].
    pub username: Alpha<USERNAME_LENGTH>,
    /// Password, padded on the right with spaces. Case-insensitive, so
    /// it compares with [`Alpha::matches`].
    pub password: Alpha<PASSWORD_LENGTH>,
    /// The session to log into, padded on the left with spaces, or blank
    /// for the active session. Case-sensitive, so it compares with
    /// [`Alpha::same_text`].
    pub session: Alpha<SESSION_LENGTH>,
    /// The next sequence number the client wants, or 0 for the most
    /// recently generated message.
    pub sequence: u64,
}

/// One SoupBinTCP packet. Numeric fields read leniently (left or right
/// padding, leading zeros, all blank as 0) and are written as the
/// specification shows them: digits padded on the left with spaces.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Packet {
    /// "+": human-readable text either side may send; ignored (2.1).
    Debug(Vec<u8>),
    /// "A": the server accepted a login (2.2.1).
    LoginAccepted {
        /// The session now logged into.
        session: Alpha<SESSION_LENGTH>,
        /// The sequence number of the next sequenced message to be sent.
        sequence: u64,
    },
    /// "J": the server refused a login and will close (2.2.2).
    LoginRejected(RejectReason),
    /// "S": one higher-level message with an implied sequence number (2.2.3).
    SequencedData(Vec<u8>),
    /// "H": the server has sent nothing for a second (2.2.4).
    ServerHeartbeat,
    /// "Z": the session has ended; no more messages will follow (2.2.5).
    EndOfSession,
    /// "L": the client's first packet on a connection (2.3.1).
    LoginRequest(Login),
    /// "U": one client message, not sequenced or recovered (2.3.2).
    UnsequencedData(Vec<u8>),
    /// "R": the client has sent nothing for a second (2.3.3).
    ClientHeartbeat,
    /// "O": the client asks the server to close (2.3.4).
    LogoutRequest,
}
impl Packet {
    /// The packet type byte.
    pub fn kind(&self) -> u8 {
        match self {
            Packet::Debug(_) => b'+',
            Packet::LoginAccepted { .. } => b'A',
            Packet::LoginRejected(_) => b'J',
            Packet::SequencedData(_) => b'S',
            Packet::ServerHeartbeat => b'H',
            Packet::EndOfSession => b'Z',
            Packet::LoginRequest(_) => b'L',
            Packet::UnsequencedData(_) => b'U',
            Packet::ClientHeartbeat => b'R',
            Packet::LogoutRequest => b'O',
        }
    }
    /// Payload bytes after the type byte.
    pub fn payload_len(&self) -> usize {
        match self {
            Packet::Debug(b) | Packet::SequencedData(b) | Packet::UnsequencedData(b) => b.len(),
            Packet::LoginAccepted { .. } => SESSION_LENGTH + SEQUENCE_LENGTH,
            Packet::LoginRejected(_) => 1,
            Packet::LoginRequest(_) => {
                USERNAME_LENGTH + PASSWORD_LENGTH + SESSION_LENGTH + SEQUENCE_LENGTH
            }
            Packet::ServerHeartbeat
            | Packet::EndOfSession
            | Packet::ClientHeartbeat
            | Packet::LogoutRequest => 0,
        }
    }
    /// Reads one type byte and payload, without the length prefix.
    pub fn parse_body(body: &[u8]) -> Result<Self, Error> {
        let (&kind, p) = body.split_first().ok_or(Error::Length)?;
        let fixed = |n: usize| {
            if p.len() == n {
                Ok(())
            } else {
                Err(Error::Length)
            }
        };
        Ok(match kind {
            b'+' => Packet::Debug(p.to_vec()),
            b'S' => Packet::SequencedData(p.to_vec()),
            b'U' => Packet::UnsequencedData(p.to_vec()),
            b'A' => {
                fixed(SESSION_LENGTH + SEQUENCE_LENGTH)?;
                let (session, sequence) = p.split_at(SESSION_LENGTH);
                Packet::LoginAccepted {
                    session: read_alpha(session)?,
                    sequence: read_number(sequence)?,
                }
            }
            b'J' => {
                fixed(1)?;
                Packet::LoginRejected(RejectReason::from_code(p.first().copied().unwrap_or(0))?)
            }
            b'L' => {
                fixed(USERNAME_LENGTH + PASSWORD_LENGTH + SESSION_LENGTH + SEQUENCE_LENGTH)?;
                let (username, rest) = p.split_at(USERNAME_LENGTH);
                let (password, rest) = rest.split_at(PASSWORD_LENGTH);
                let (session, sequence) = rest.split_at(SESSION_LENGTH);
                Packet::LoginRequest(Login {
                    username: read_alpha(username)?,
                    password: read_alpha(password)?,
                    session: read_alpha(session)?,
                    sequence: read_number(sequence)?,
                })
            }
            b'H' | b'Z' | b'R' | b'O' => {
                fixed(0)?;
                match kind {
                    b'H' => Packet::ServerHeartbeat,
                    b'Z' => Packet::EndOfSession,
                    b'R' => Packet::ClientHeartbeat,
                    _ => Packet::LogoutRequest,
                }
            }
            other => return Err(Error::Type(other)),
        })
    }
}

/// Reads a numeric ASCII field: optional spaces, digits, optional spaces.
/// An all-blank field reads as 0.
fn read_number(b: &[u8]) -> Result<u64, Error> {
    let text = std::str::from_utf8(b).map_err(|_| Error::Number)?;
    let digits = text.trim_matches(' ').as_bytes();
    if digits.is_empty() {
        return Ok(0);
    }
    fictionet::stdlib::codec::ascii::decimal(digits, digits.len(), u64::MAX).ok_or(Error::Number)
}
fn write_number(n: u64, out: &mut Vec<u8>) {
    // u64::MAX has 20 digits, so this always fills the field exactly.
    out.extend_from_slice(format!("{n:>SEQUENCE_LENGTH$}").as_bytes());
}

impl Wire for Packet {
    type ParseError = Error;
    type WriteError = Error;
    /// Reads one whole packet, length prefix included.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        let (prefix, body) = b.split_at_checked(LENGTH_PREFIX).ok_or(Error::Length)?;
        let length = u16::from_be_bytes([prefix[0], prefix[1]]);
        if usize::from(length) != body.len() {
            return Err(Error::Length);
        }
        Packet::parse_body(body)
    }
    /// Writes one whole packet. Refuses a payload over [`MAX_PAYLOAD`].
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let payload = self.payload_len();
        if payload > MAX_PAYLOAD {
            return Err(Error::TooLong);
        }
        let length = u16::try_from(payload + 1).map_err(|_| Error::TooLong)?;
        out.reserve(LENGTH_PREFIX + 1 + payload);
        out.extend_from_slice(&length.to_be_bytes());
        out.push(self.kind());
        match self {
            Packet::Debug(b) | Packet::SequencedData(b) | Packet::UnsequencedData(b) => {
                out.extend_from_slice(b)
            }
            Packet::LoginAccepted { session, sequence } => {
                out.extend_from_slice(session.as_bytes());
                write_number(*sequence, out);
            }
            Packet::LoginRejected(reason) => out.push(reason.code()),
            Packet::LoginRequest(login) => {
                out.extend_from_slice(login.username.as_bytes());
                out.extend_from_slice(login.password.as_bytes());
                out.extend_from_slice(login.session.as_bytes());
                write_number(login.sequence, out);
            }
            Packet::ServerHeartbeat
            | Packet::EndOfSession
            | Packet::ClientHeartbeat
            | Packet::LogoutRequest => {}
        }
        Ok(())
    }
}

fictionet::prefixed! {
    /// Reads packets from a byte stream without holding input.
    ///
    /// Each item is one length-prefixed packet, parsed: `Err` for a packet
    /// that frames but does not parse (an unknown type, a wrong fixed length,
    /// a bad field), so the session can decide what to do. A length prefix
    /// over the limit ends the stream with [`FrameError::TooLong`], read from the
    /// prefix alone. A zero length prefix is an item, `Err(Error::Length)`.
    ///
    /// ```
    /// use fictionet::stdlib::codec::Frames;
    /// use fictionet::stdlib::codec::{finish, pump, Stream};
    /// use fictionet::stdlib::protocols::soupbintcp::Packet;
    ///
    /// let mut stream = Stream::new(Frames::<Packet>::default());
    /// let mut packets = Vec::new();
    /// // A server heartbeat, then sequenced data "hi", split across reads.
    /// pump(&mut stream, &[0, 1, b'H', 0, 3], |p| packets.push(p))?;
    /// pump(&mut stream, &[b'S', b'h', b'i'], |p| packets.push(p))?;
    /// finish(&mut stream, |p| packets.push(p))?;
    /// assert_eq!(packets, [Ok(Packet::ServerHeartbeat), Ok(Packet::SequencedData(b"hi".to_vec()))]);
    /// # Ok::<(), fictionet::stdlib::codec::Fail<fictionet::stdlib::protocols::soupbintcp::FrameError>>(())
    /// ```
    Packet => (Result<Packet, Error>, FrameError, usize);
    name = "SoupBinTCP";
    default { MAX_PAYLOAD }
    normalize(limit) { limit.min(MAX_PAYLOAD) }
    capacity(limit) { let limit = *limit;
        LENGTH_PREFIX + 1 + limit }

    #[inline]
    fn parse_prefix(
        input: &[u8],
        limit: &Self::Limit,
    ) -> Result<Option<(Self::Item, usize)>, Self::Error> {
        let limit = *limit;
        let Some((prefix, rest)) = input.split_at_checked(LENGTH_PREFIX) else {
            return Ok(None);
        };
        let length = usize::from(u16::from_be_bytes([prefix[0], prefix[1]]));
        if length > limit + 1 {
            return Err(FrameError::TooLong);
        }
        let Some(body) = rest.get(..length) else {
            return Ok(None);
        };
        Ok(Some((Packet::parse_body(body), LENGTH_PREFIX + length)))
    }
}

/// The timers a session runs on. [`Timers::default`] is the
/// specification's: heartbeats after one second, an idle timeout of 15
/// seconds (1.3), and 30 seconds to log in (2.3.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Timers {
    /// Sending silence after which a heartbeat goes out.
    pub heartbeat_ms: u64,
    /// Receiving silence, once logged in, after which the session closes.
    pub idle_timeout_ms: u64,
    /// Time from creation or [`Client::start`] to a completed login.
    pub login_timeout_ms: u64,
}
impl Default for Timers {
    fn default() -> Self {
        Self {
            heartbeat_ms: HEARTBEAT_INTERVAL_MS,
            idle_timeout_ms: IDLE_TIMEOUT_MS,
            login_timeout_ms: LOGIN_TIMEOUT_MS,
        }
    }
}
impl Timers {
    fn validate(&self) -> Result<(), Error> {
        let ok = |ms: u64| (1..=MAX_TIMER_MS).contains(&ms);
        if ok(self.heartbeat_ms) && ok(self.idle_timeout_ms) && ok(self.login_timeout_ms) {
            Ok(())
        } else {
            Err(Error::Config)
        }
    }
}

/// Why a session ended. The caller closes the connection after writing
/// any packets that came before this event.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CloseReason {
    /// The client sent a Logout Request (2.3.4).
    Logout,
    /// The server sent End of Session (2.2.5).
    EndOfSession,
    /// The server refused the login (2.2.2).
    Rejected,
    /// Login did not complete within [`Timers::login_timeout_ms`].
    LoginTimeout,
    /// Nothing arrived within [`Timers::idle_timeout_ms`] (1.3).
    IdleTimeout,
    /// The peer sent a packet that does not parse, or one its role or the
    /// session's state does not allow.
    Protocol,
}

/// What a session reports to its caller.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Event {
    /// Client: the server accepted the login.
    LoggedIn {
        /// The session logged into. Persist it to log in again.
        session: Alpha<SESSION_LENGTH>,
        /// The sequence number of the next sequenced message.
        sequence: u64,
    },
    /// Client: the server refused the login. `Disconnected` follows.
    Rejected(RejectReason),
    /// Client: the packet passed in is sequenced message `sequence`.
    Sequenced {
        /// The message's implied sequence number.
        sequence: u64,
    },
    /// Server: a client asks to log in. Answer with [`Server::accept`] or
    /// [`Server::reject`].
    LoginRequested(Login),
    /// Server: the packet passed in carries a client message.
    Unsequenced,
    /// The session is over; close the connection.
    Disconnected(CloseReason),
}

/// The common part of a session: state, the time of the last packet each
/// way, and the monotonic time guard.
#[derive(Clone, Copy, Debug)]
struct Clock {
    timers: Timers,
    time: session::Clock,
}
impl Clock {
    fn new(timers: Timers, now: u64) -> Result<Self, Error> {
        timers.validate()?;
        Ok(Self {
            timers,
            time: session::Clock::new(now),
        })
    }
    fn advance(&mut self, now: u64) -> Result<(), Error> {
        self.time.advance(now).map_err(|error| match error {
            session::Error::Time => Error::Time,
        })
    }
    fn heartbeat_due(&self) -> bool {
        self.time.sent_elapsed_ms() >= self.timers.heartbeat_ms
    }
    fn idle(&self) -> bool {
        self.time.received_elapsed_ms() >= self.timers.idle_timeout_ms
    }
    fn login_expired(&self) -> bool {
        self.time.elapsed_ms() >= self.timers.login_timeout_ms
    }
}

// Both roles keep the same frame, debug and timer transitions.
macro_rules! session_receive_frame {
    ($phase:ident) => {
        /// Handles a decoded frame. A parse error closes the session as a protocol error.
        pub fn receive_frame(
            &mut self,
            frame: &Result<Packet, Error>,
            now_ms: u64,
        ) -> Result<Vec<Action<Packet, Event>>, Error> {
            match frame {
                Ok(packet) => self.receive(packet, now_ms),
                Err(_) => {
                    let mut s = *self;
                    s.clock.advance(now_ms)?;
                    if s.phase == $phase::Closed {
                        return Err(Error::State);
                    }
                    let actions = s.close(CloseReason::Protocol);
                    *self = s;
                    Ok(actions)
                }
            }
        }
    };
}
macro_rules! session_debug {
    ($phase:ident) => {
        /// A Debug packet in any state but closed. Refuses payloads over `MAX_PAYLOAD`.
        pub fn debug(&mut self, text: &[u8], now_ms: u64) -> Result<Packet, Error> {
            if text.len() > MAX_PAYLOAD {
                return Err(Error::TooLong);
            }
            if self.phase == $phase::Closed {
                return Err(Error::State);
            }
            self.clock.advance(now_ms)?;
            self.clock.time.mark_sent();
            Ok(Packet::Debug(text.to_vec()))
        }
    };
}
macro_rules! session_tick {
    ($phase:ident, $login:pat, $heartbeat:expr) => {
        /// Runs login, idle and heartbeat timers. Closed sessions return no actions.
        pub fn tick(&mut self, now_ms: u64) -> Result<Vec<Action<Packet, Event>>, Error> {
            self.clock.advance(now_ms)?;
            Ok(match self.phase {
                $login if self.clock.login_expired() => self.close(CloseReason::LoginTimeout),
                $phase::LoggedIn if self.clock.idle() => self.close(CloseReason::IdleTimeout),
                $phase::LoggedIn if self.clock.heartbeat_due() => {
                    self.clock.time.mark_sent();
                    vec![Action::Send($heartbeat)]
                }
                _ => Vec::new(),
            })
        }
    };
}

/// Where a [`Client`] is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClientPhase {
    /// Created; [`Client::start`] sends the login request.
    Connected,
    /// Login request sent; waiting for the answer.
    LoginSent,
    /// Logged in; sequenced data flows.
    LoggedIn,
    /// The session is over; close the connection.
    Closed,
}

/// The client side of one SoupBinTCP connection, without I/O.
///
/// Pass every packet read from the connection to [`receive`](Self::receive)
/// (or each [`codec::Frames<Packet>`](fictionet::stdlib::codec::Frames) item to [`receive_frame`](Self::receive_frame)),
/// call [`tick`](Self::tick) at least every few hundred milliseconds, and
/// write every [`Action::Send`] packet in order. Packets returned directly
/// ([`send`](Self::send), [`debug`](Self::debug)) must be written too:
/// the heartbeat timer counts them as sent. An `Err` leaves the session
/// unchanged.
///
/// After a broken connection, persist [`session`](Self::session) and
/// [`next_sequence`](Self::next_sequence) and log in again with a new
/// client (1.2).
#[derive(Clone, Copy, Debug)]
pub struct Client {
    login: Login,
    phase: ClientPhase,
    clock: Clock,
    session: Alpha<SESSION_LENGTH>,
    next: u64,
}
impl Client {
    /// A client that will log in with `login`. The login timer starts at
    /// [`start`](Self::start).
    pub fn new(login: Login, timers: Timers, now_ms: u64) -> Result<Self, Error> {
        Ok(Self {
            login,
            phase: ClientPhase::Connected,
            clock: Clock::new(timers, now_ms)?,
            session: login.session,
            next: login.sequence,
        })
    }
    /// Where the session is.
    pub fn phase(&self) -> ClientPhase {
        self.phase
    }
    /// The session requested, then the one the server accepted.
    pub fn session(&self) -> Alpha<SESSION_LENGTH> {
        self.session
    }
    /// The sequence number of the next sequenced message expected.
    pub fn next_sequence(&self) -> u64 {
        self.next
    }
    /// Sends the login request (2.3.1).
    pub fn start(&mut self, now_ms: u64) -> Result<Vec<Action<Packet, Event>>, Error> {
        let mut s = *self;
        s.clock.advance(now_ms)?;
        if s.phase != ClientPhase::Connected {
            return Err(Error::State);
        }
        s.phase = ClientPhase::LoginSent;
        s.clock.time.mark_start();
        s.clock.time.mark_sent();
        *self = s;
        Ok(vec![Action::Send(Packet::LoginRequest(self.login))])
    }
    /// Handles one packet from the server. A packet a server may not send,
    /// or one out of turn, closes the session with
    /// [`CloseReason::Protocol`]. Refuses a closed session.
    pub fn receive(
        &mut self,
        packet: &Packet,
        now_ms: u64,
    ) -> Result<Vec<Action<Packet, Event>>, Error> {
        let mut s = *self;
        s.clock.advance(now_ms)?;
        let actions = s.receive_inner(packet)?;
        *self = s;
        Ok(actions)
    }
    session_receive_frame!(ClientPhase);
    fn receive_inner(&mut self, packet: &Packet) -> Result<Vec<Action<Packet, Event>>, Error> {
        if self.phase == ClientPhase::Closed {
            return Err(Error::State);
        }
        self.clock.time.mark_received();
        match (self.phase, packet) {
            (_, Packet::Debug(_)) => Ok(Vec::new()),
            (ClientPhase::LoginSent, Packet::LoginAccepted { session, sequence }) => {
                // Sequence numbers start at 1 in every session (1.2).
                if *sequence == 0
                    || (!self.login.session.is_blank() && !self.login.session.same_text(session))
                {
                    return Ok(self.close(CloseReason::Protocol));
                }
                self.phase = ClientPhase::LoggedIn;
                self.session = *session;
                self.next = *sequence;
                // Heartbeats are owed from login on (1.3).
                self.clock.time.mark_sent();
                Ok(vec![Action::Event(Event::LoggedIn {
                    session: *session,
                    sequence: *sequence,
                })])
            }
            (ClientPhase::LoginSent, Packet::LoginRejected(reason)) => {
                let mut actions = vec![Action::Event(Event::Rejected(*reason))];
                actions.extend(self.close(CloseReason::Rejected));
                Ok(actions)
            }
            (ClientPhase::LoggedIn, Packet::SequencedData(_)) => {
                let sequence = self.next;
                self.next = sequence.checked_add(1).ok_or(Error::Sequence)?;
                Ok(vec![Action::Event(Event::Sequenced { sequence })])
            }
            (ClientPhase::LoggedIn, Packet::ServerHeartbeat) => Ok(Vec::new()),
            (ClientPhase::LoggedIn, Packet::EndOfSession) => {
                Ok(self.close(CloseReason::EndOfSession))
            }
            _ => Ok(self.close(CloseReason::Protocol)),
        }
    }
    /// An Unsequenced Data packet carrying `message` (2.3.2). Only once
    /// logged in. Refuses a message over [`MAX_PAYLOAD`].
    pub fn send(&mut self, message: &[u8], now_ms: u64) -> Result<Packet, Error> {
        self.outbound(now_ms, message, |m| Packet::UnsequencedData(m.to_vec()))
    }
    session_debug!(ClientPhase);
    fn outbound(
        &mut self,
        now_ms: u64,
        message: &[u8],
        make: impl FnOnce(&[u8]) -> Packet,
    ) -> Result<Packet, Error> {
        if message.len() > MAX_PAYLOAD {
            return Err(Error::TooLong);
        }
        if self.phase != ClientPhase::LoggedIn {
            return Err(Error::State);
        }
        self.clock.advance(now_ms)?;
        self.clock.time.mark_sent();
        Ok(make(message))
    }
    /// Sends a Logout Request and closes (2.3.4). Only once logged in.
    pub fn logout(&mut self, now_ms: u64) -> Result<Vec<Action<Packet, Event>>, Error> {
        if self.phase != ClientPhase::LoggedIn {
            return Err(Error::State);
        }
        self.clock.advance(now_ms)?;
        self.clock.time.mark_sent();
        let mut actions = vec![Action::Send(Packet::LogoutRequest)];
        actions.extend(self.close(CloseReason::Logout));
        Ok(actions)
    }
    session_tick!(ClientPhase, ClientPhase::LoginSent, Packet::ClientHeartbeat);
    fn close(&mut self, reason: CloseReason) -> Vec<Action<Packet, Event>> {
        self.phase = ClientPhase::Closed;
        vec![Action::Event(Event::Disconnected(reason))]
    }
}

/// Where a [`Server`] is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ServerPhase {
    /// Waiting for the client's login request.
    AwaitingLogin,
    /// A login request arrived; the caller must accept or reject it.
    LoginPending,
    /// Logged in; sequenced data flows.
    LoggedIn,
    /// The session is over; close the connection.
    Closed,
}

/// The server side of one SoupBinTCP connection, without I/O.
///
/// The caller owns the message store. On [`Event::LoginRequested`] it
/// checks the credentials, picks the session and the first sequence
/// number to send, and calls [`accept`](Self::accept). It then sends
/// every stored message from that number on with [`send`](Self::send),
/// which numbers them. Driving rules are those of [`Client`].
#[derive(Clone, Copy, Debug)]
pub struct Server {
    phase: ServerPhase,
    clock: Clock,
    session: Alpha<SESSION_LENGTH>,
    next: u64,
}
impl Server {
    /// A server for a connection accepted at `now_ms`. The login timer
    /// starts now.
    pub fn new(timers: Timers, now_ms: u64) -> Result<Self, Error> {
        Ok(Self {
            phase: ServerPhase::AwaitingLogin,
            clock: Clock::new(timers, now_ms)?,
            session: Alpha::blank(),
            next: 0,
        })
    }
    /// Where the session is.
    pub fn phase(&self) -> ServerPhase {
        self.phase
    }
    /// The accepted session; blank before login.
    pub fn session(&self) -> Alpha<SESSION_LENGTH> {
        self.session
    }
    /// The sequence number the next [`send`](Self::send) carries; 0 before
    /// login.
    pub fn next_sequence(&self) -> u64 {
        self.next
    }
    /// Handles one packet from the client. A packet a client may not send,
    /// or one out of turn, closes the session with
    /// [`CloseReason::Protocol`]. Refuses a closed session.
    pub fn receive(
        &mut self,
        packet: &Packet,
        now_ms: u64,
    ) -> Result<Vec<Action<Packet, Event>>, Error> {
        let mut s = *self;
        s.clock.advance(now_ms)?;
        if s.phase == ServerPhase::Closed {
            return Err(Error::State);
        }
        s.clock.time.mark_received();
        let actions = match (s.phase, packet) {
            (_, Packet::Debug(_)) => Vec::new(),
            (ServerPhase::AwaitingLogin, Packet::LoginRequest(login)) => {
                s.phase = ServerPhase::LoginPending;
                vec![Action::Event(Event::LoginRequested(*login))]
            }
            (ServerPhase::LoggedIn, Packet::UnsequencedData(_)) => {
                vec![Action::Event(Event::Unsequenced)]
            }
            (ServerPhase::LoggedIn, Packet::ClientHeartbeat) => Vec::new(),
            (ServerPhase::LoggedIn, Packet::LogoutRequest) => s.close(CloseReason::Logout),
            _ => s.close(CloseReason::Protocol),
        };
        *self = s;
        Ok(actions)
    }
    session_receive_frame!(ServerPhase);
    /// Accepts the pending login into `session`, with `sequence` the
    /// number of the next sequenced message to be sent (2.2.1). Sequence
    /// numbers start at 1 in each session (1.2); `sequence` must be at
    /// least 1.
    pub fn accept(
        &mut self,
        session: Alpha<SESSION_LENGTH>,
        sequence: u64,
        now_ms: u64,
    ) -> Result<Vec<Action<Packet, Event>>, Error> {
        if self.phase != ServerPhase::LoginPending {
            return Err(Error::State);
        }
        if sequence == 0 {
            return Err(Error::Sequence);
        }
        self.clock.advance(now_ms)?;
        self.phase = ServerPhase::LoggedIn;
        self.session = session;
        self.next = sequence;
        self.clock.time.mark_sent();
        // The idle timer starts at login: clients heartbeat once logged in.
        self.clock.time.mark_received();
        Ok(vec![Action::Send(Packet::LoginAccepted {
            session,
            sequence,
        })])
    }
    /// Refuses the pending login and closes (2.2.2).
    pub fn reject(
        &mut self,
        reason: RejectReason,
        now_ms: u64,
    ) -> Result<Vec<Action<Packet, Event>>, Error> {
        if self.phase != ServerPhase::LoginPending {
            return Err(Error::State);
        }
        self.clock.advance(now_ms)?;
        self.clock.time.mark_sent();
        let mut actions = vec![Action::Send(Packet::LoginRejected(reason))];
        actions.extend(self.close(CloseReason::Rejected));
        Ok(actions)
    }
    /// A Sequenced Data packet carrying message
    /// [`next_sequence`](Self::next_sequence) (2.2.3). Only once logged in.
    /// Refuses a message over [`MAX_PAYLOAD`].
    pub fn send(&mut self, message: &[u8], now_ms: u64) -> Result<Packet, Error> {
        if message.len() > MAX_PAYLOAD {
            return Err(Error::TooLong);
        }
        if self.phase != ServerPhase::LoggedIn {
            return Err(Error::State);
        }
        let next = self.next.checked_add(1).ok_or(Error::Sequence)?;
        self.clock.advance(now_ms)?;
        self.next = next;
        self.clock.time.mark_sent();
        Ok(Packet::SequencedData(message.to_vec()))
    }
    session_debug!(ServerPhase);
    /// Sends End of Session and closes (2.2.5). Only once logged in.
    pub fn end_session(&mut self, now_ms: u64) -> Result<Vec<Action<Packet, Event>>, Error> {
        if self.phase != ServerPhase::LoggedIn {
            return Err(Error::State);
        }
        self.clock.advance(now_ms)?;
        self.clock.time.mark_sent();
        let mut actions = vec![Action::Send(Packet::EndOfSession)];
        actions.extend(self.close(CloseReason::EndOfSession));
        Ok(actions)
    }
    session_tick!(
        ServerPhase,
        ServerPhase::AwaitingLogin | ServerPhase::LoginPending,
        Packet::ServerHeartbeat
    );
    fn close(&mut self, reason: CloseReason) -> Vec<Action<Packet, Event>> {
        self.phase = ServerPhase::Closed;
        vec![Action::Event(Event::Disconnected(reason))]
    }
}

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::{Alpha, Event, Login, Packet};

    use fictionet::stdlib::codec::Wire;
    use fictionet::stdlib::protocols::session::Action;
    use fictionet::stdlib::test_support::assert_write;

    /// Returns the session login fixture.
    pub fn login() -> Login {
        Login {
            username: Alpha::right_padded("ALICE").unwrap(),
            password: Alpha::right_padded("SECRET").unwrap(),
            session: Alpha::blank(),
            sequence: 1,
        }
    }

    /// Checks action counts and outgoing packet writers.
    pub fn check_actions(actions: &[Action<Packet, Event>]) {
        assert!(actions.len() <= 2);
        for action in actions {
            if let Action::Send(packet) = action {
                let _ = assert_write(packet);
                assert!(packet.to_bytes().is_ok());
            }
        }
    }
}

