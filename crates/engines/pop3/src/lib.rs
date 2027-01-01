#![no_std]
#![forbid(unsafe_code)]
//! POP3 on a byte stream. Time is in microseconds. Drain the output ports,
//! then step again when wake is zero. A server holds a locked maildrop
//! snapshot of identifiers and sizes. It asks for message bytes on demand.
//! Release the lock on closure. Only an Update event permits deletion.

extern crate alloc;

mod client;
mod server;
mod stream;
use alloc::{string::String, vec::Vec};
use fictionet_core::Time;
pub use fictionet_interface_byte_stream::{Command as Write, Event as Read};
pub use fictionet_proto_pop3 as proto;
pub use fictionet_proto_sasl as sasl;
use proto::{Block, Command as Request, Status};

/// Endpoint role.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    /// Await a greeting.
    Client,
    /// Send a greeting.
    Server,
}

/// Phase of a POP3 connection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    /// Await a greeting.
    Greeting,
    /// Authentication and maildrop lock acquisition.
    Authorization,
    /// Wait for a TLS result. No stream input accepted.
    Tls,
    /// Read or mark messages.
    Transaction,
    /// Commit deletions and release the lock.
    Update,
    /// Terminal state.
    Closed,
}

/// Maildrop row. Its position plus one is its message number.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    /// Persistent printable identifier.
    pub uid: String,
    /// Message octets with CRLF, before dot stuffing.
    pub octets: u64,
}

/// Connection policy and resource bounds.
#[derive(Clone, Copy, Debug)]
pub struct Config {
    /// Wire bounds.
    pub limits: proto::Limits,
    /// Per-exchange SASL bounds.
    pub sasl: sasl::Limits,
    /// Maximum segment in either direction, 64 KiB.
    pub segment: usize,
    /// Maximum snapshot size, 100,000 entries.
    pub messages: usize,
    /// Connection already uses verified TLS.
    pub secure: bool,
    /// Offer STLS. Default true.
    pub stls: bool,
    /// Permit authentication on a plain connection. Default false.
    pub allow_cleartext: bool,
    /// Inactivity interval in microseconds. Default ten minutes.
    pub timeout: Option<u64>,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            limits: proto::Limits::default(),
            sasl: sasl::Limits::default(),
            segment: 65536,
            messages: 100_000,
            secure: false,
            stls: true,
            allow_cleartext: false,
            timeout: Some(600_000_000),
        }
    }
}

/// Input from the program.
#[derive(Clone)]
pub enum Command {
    /// Client request.
    Send(Request),
    /// Client response to a SASL challenge. None cancels.
    Respond(Option<Vec<u8>>),
    /// SCRAM lookup succeeded. Supply a verifier and fresh nonce suffix.
    Verifier(sasl::Verifier, String),
    /// Successful authentication and acquisition of an exclusive lock.
    Open(Vec<Entry>),
    /// Server supplies a complete message, including for TOP.
    Message(Vec<u8>),
    /// Report a failed account, lookup or message request.
    Reject,
    /// Report the result of committing the deletion set.
    Updated(bool),
    /// Result of switching the stream to verified TLS.
    Tls(bool),
    /// Stop without initiating an update.
    Close,
}

// A refused command may contain credentials or a private message.
impl core::fmt::Debug for Command {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Send(..) => "Send",
            Self::Respond(..) => "Respond",
            Self::Verifier(..) => "Verifier",
            Self::Open(..) => "Open",
            Self::Message(..) => "Message",
            Self::Reject => "Reject",
            Self::Updated(..) => "Updated",
            Self::Tls(..) => "Tls",
            Self::Close => "Close",
        })
    }
}

/// Application output.
#[derive(Clone)]
pub enum Event {
    /// Check password and authorization, then Open or Reject.
    Verify(sasl::Credentials),
    /// Authorize the username and requested identity, then supply a verifier.
    Lookup(String, String),
    /// A valid SCRAM exchange completed. Open the maildrop or reject.
    Authenticated,
    /// Message number and optional TOP body line count.
    Retrieve(u32, Option<u32>),
    /// Commit these message numbers and release the lock.
    Update(Vec<u32>),
    /// Client response, with an unstuffed block on multiline success.
    Reply(Status, Option<Vec<u8>>),
    /// Drain the last cleartext write and switch transport.
    StartTls,
    /// Connection terminated. Release any outstanding lock.
    Closed,
}

/// Why a submission failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Drain the output ports first.
    Busy,
    /// Invalid state or policy.
    State,
    /// Bad octets or size violation.
    Wire(proto::Error),
    /// Invalid maildrop snapshot.
    Snapshot,
    /// Invalid SASL exchange.
    Sasl,
}

impl From<proto::Error> for Error {
    fn from(e: proto::Error) -> Self {
        Self::Wire(e)
    }
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Busy => f.write_str("drain the POP3 output ports first"),
            Self::State => f.write_str("command not permitted in this POP3 session"),
            Self::Wire(e) => write!(f, "invalid POP3 data ({e})"),
            Self::Snapshot => f.write_str("invalid maildrop snapshot or message size"),
            Self::Sasl => f.write_str("invalid SASL exchange"),
        }
    }
}

impl core::error::Error for Error {}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Wait {
    Ready,
    Verify,
    Lookup,
    Sasl,
    Respond,
    Retrieve(u32, Option<u32>),
    Update,
}

/// A clonable client or server. Each output port holds a single delivery.
#[derive(Clone)]
pub struct Pop3 {
    config: Config,
    role: Role,
    state: State,
    wait: Wait,
    pending: Option<Request>,
    initial: Option<Vec<u8>>,
    auth: Option<sasl::Server>,
    user: Option<String>,
    entries: Vec<Entry>,
    deleted: Vec<bool>,
    caps: Vec<String>,
    block: Block,
    status: Option<Status>,
    line: Vec<u8>,
    input: Vec<u8>,
    at: usize,
    output: Vec<u8>,
    sent: usize,
    event: Option<Event>,
    close_sent: bool,
    closed_sent: bool,
    now: u64,
    last: u64,
}

impl Pop3 {
    /// Open a connection. A server greets immediately.
    ///
    /// # Errors
    /// Rejects a zero segment, oversized greeting or short server timeout.
    pub fn new(now: Time, role: Role, config: Config) -> Result<Self, Error> {
        if config.segment == 0
            || (role == Role::Server && config.timeout.is_some_and(|n| n < 600_000_000))
        {
            return Err(Error::State);
        }
        let mut s = Self {
            config,
            role,
            state: State::Greeting,
            wait: Wait::Ready,
            pending: None,
            initial: None,
            auth: None,
            user: None,
            entries: Vec::new(),
            deleted: Vec::new(),
            caps: Vec::new(),
            block: Block::default(),
            status: None,
            line: Vec::new(),
            input: Vec::new(),
            at: 0,
            output: Vec::new(),
            sent: 0,
            event: None,
            close_sent: false,
            closed_sent: false,
            now: now.as_micros(),
            last: now.as_micros(),
        };
        if role == Role::Server {
            s.state = State::Authorization;
            s.output = Status::Ok(String::from("POP3 ready")).encode(config.limits)?;
        }
        Ok(s)
    }

    /// Current protocol state.
    #[must_use]
    pub const fn state(&self) -> State {
        self.state
    }

    /// Whether the connection uses verified TLS.
    #[must_use]
    pub const fn secure(&self) -> bool {
        self.config.secure
    }

    /// Lines from the latest successful CAPA.
    #[must_use]
    pub fn capabilities(&self) -> &[String] {
        &self.caps
    }

    const fn credentials(&self) -> bool {
        self.config.secure || self.config.allow_cleartext
    }
}
