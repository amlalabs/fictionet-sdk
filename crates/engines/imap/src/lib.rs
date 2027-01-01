#![no_std]
#![forbid(unsafe_code)]
//! One IMAP session. Time is in microseconds. Drain both ports, then call
//! [`Imap::step`] again when [`Imap::wake`] is zero. A server answers one
//! [`Event::Request`] at a time with zero or more data items and a completion.
//! A client sends one tagged request and receives each reply in order.
//! See the crate README for store obligations and the TLS handoff.

extern crate alloc;

mod client;
mod mailbox;
pub use mailbox::Mailbox;
use mailbox::{Changes, Operation, Pending};
mod search;
mod server;
mod session;
mod stream;

use alloc::{collections::VecDeque, string::String, vec::Vec};
use fictionet_core::Time;
pub use fictionet_interface_byte_stream::{Command as Write, Event as Read};
pub use fictionet_proto_imap as proto;
pub use fictionet_proto_message as message;
pub use fictionet_proto_sasl as sasl;
use proto::{Data, Decoder, Literals, Request, Response, Status, Text};

/// Endpoint role.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    /// Await a greeting.
    Client,
    /// Send a greeting.
    Server,
}

/// Negotiated state of the connection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    /// Await the initial greeting.
    Greeting,
    /// Login is required.
    Unauthenticated,
    /// No mailbox selected.
    Authenticated,
    /// A mailbox is open. The boolean indicates read-only access.
    Selected(bool),
    /// Plaintext input is disabled pending a TLS report.
    Tls,
    /// No more input.
    Closed,
}

/// Policy and per-connection bounds.
#[derive(Clone, Copy, Debug)]
pub struct Config {
    /// Wire bounds.
    pub limits: proto::Limits,
    /// APPEND validation and header bounds.
    pub message: message::Limits,
    /// Per-exchange SASL bounds.
    pub sasl: sasl::Limits,
    /// Maximum stream segment, 64 KiB.
    pub segment: usize,
    /// Already connected over authenticated TLS.
    pub secure: bool,
    /// Offer STARTTLS on cleartext transports. Default true.
    pub start_tls: bool,
    /// Explicitly allow authentication on a clear connection. Default false.
    pub allow_cleartext: bool,
    /// Server literal policy. Default LITERAL+.
    pub literals: Literals,
    /// Optional inactivity interval in microseconds. Default 30 minutes.
    pub timeout: Option<u64>,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            limits: proto::Limits::default(),
            message: message::Limits::default(),
            sasl: sasl::Limits::default(),
            segment: 65536,
            secure: false,
            start_tls: true,
            allow_cleartext: false,
            literals: Literals::Plus,
            timeout: Some(1_800_000_000),
        }
    }
}

/// Switches in effect for this connection.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "The four negotiated extensions are independent protocol facts."
)]
pub struct Enabled {
    /// Use the rev2 response rules.
    pub rev2: bool,
    /// Accept UTF-8 quoted strings.
    pub utf8: bool,
    /// Include modification sequences.
    pub condstore: bool,
    /// Report removals by UID.
    pub qresync: bool,
}

/// Input from the program.
#[derive(Clone)]
pub enum Command {
    /// Client request.
    Send(Request),
    /// Client ends IDLE after the continuation.
    Done,
    /// Client answers a SASL challenge. None cancels.
    Respond(Option<Vec<u8>>),
    /// Server supplies untagged data, also used for IDLE updates.
    Data(Data),
    /// Server supplies an untagged status such as UIDVALIDITY.
    Notice(Text),
    /// Server completes the outstanding request or password check.
    Finish(Text),
    /// SCRAM verifier and fresh nonce suffix after account lookup.
    Verifier(sasl::Verifier, String),
    /// Result of switching the stream to verified TLS.
    Tls(bool),
    /// Stop the connection.
    Close,
}

// A refused command may contain credentials or a private message.
impl core::fmt::Debug for Command {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Send(..) => "Send",
            Self::Done => "Done",
            Self::Respond(..) => "Respond",
            Self::Data(..) => "Data",
            Self::Notice(..) => "Notice",
            Self::Finish(..) => "Finish",
            Self::Verifier(..) => "Verifier",
            Self::Tls(..) => "Tls",
            Self::Close => "Close",
        })
    }
}

/// Output to the program. No credential material is printed by Debug.
#[derive(Clone)]
pub enum Event {
    /// A store operation. Complete it with Finish.
    Request(Request),
    /// Verify both identities and the password. Answer with Finish.
    Verify(sasl::Credentials),
    /// Check authorization and return a verifier or reject with Finish.
    Lookup(String, String),
    /// The server verified the SCRAM proof and received the acknowledgement.
    /// Answer with Finish after opening the account.
    Authenticated,
    /// IDLE has begun. Data may be pushed until DONE.
    Idle,
    /// The client received a response.
    Reply(Response),
    /// Decoded SASL challenge at the client.
    Challenge(Vec<u8>),
    /// Drain the last cleartext write, install TLS and report the result.
    StartTls,
    /// Connection terminated.
    Closed,
}

/// Why a submission failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Drain queued outputs first.
    Busy,
    /// The command is out of sequence or disallowed by policy.
    State,
    /// Encoding or configured limit failure.
    Wire(proto::Error),
    /// Authentication exchange failed.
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
            Self::Busy => f.write_str("drain the IMAP output ports first"),
            Self::State => f.write_str("command not permitted in this IMAP session"),
            Self::Wire(e) => write!(f, "invalid IMAP data ({e})"),
            Self::Sasl => f.write_str("invalid SASL exchange"),
        }
    }
}

impl core::error::Error for Error {}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Wait {
    Ready,
    Store,
    Verify,
    Lookup,
    Sasl,
    Idle,
    Challenge,
    Done,
}

/// A clonable IMAP connection. Backpressure bounds both output ports to
/// one delivery. The input slot holds at most one copied stream segment.
#[derive(Clone)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "Selection history, mailbox persistence and delivery on each port are independent."
)]
pub struct Imap {
    config: Config,
    role: Role,
    state: State,
    enabled: Enabled,
    selected_once: bool,
    caps: Vec<String>,
    pending: Option<Pending>,
    wait: Wait,
    auth: Option<sasl::Server>,
    decoder: Decoder,
    pieces: VecDeque<Vec<u8>>,
    input: Vec<u8>,
    at: usize,
    output: Vec<u8>,
    sent: usize,
    event: Option<Event>,
    close_sent: bool,
    closed_sent: bool,
    now: u64,
    last: u64,
    mailbox: Mailbox,
    changes: Changes,
}

impl Imap {
    /// Open a connection. Server timeouts are at least 30 minutes.
    ///
    /// # Errors
    /// Rejects a zero segment, a short server timeout or an oversized greeting.
    pub fn new(now: Time, role: Role, config: Config) -> Result<Self, Error> {
        if config.segment == 0
            || (role == Role::Server && config.timeout.is_some_and(|n| n < 1_800_000_000))
        {
            return Err(Error::State);
        }
        let mut s = Self {
            config,
            role,
            state: State::Greeting,
            enabled: Enabled::default(),
            selected_once: false,
            caps: Vec::new(),
            pending: None,
            wait: Wait::Ready,
            auth: None,
            decoder: Decoder::new(config.limits),
            pieces: VecDeque::new(),
            input: Vec::new(),
            at: 0,
            output: Vec::new(),
            sent: 0,
            event: None,
            close_sent: false,
            closed_sent: false,
            now: now.as_micros(),
            last: now.as_micros(),
            mailbox: Mailbox::default(),
            changes: Changes::default(),
        };
        if role == Role::Server {
            s.state = State::Unauthenticated;
            s.greet()?;
        }
        Ok(s)
    }

    /// Current protocol state.
    #[must_use]
    pub const fn state(&self) -> State {
        self.state
    }

    /// Negotiated extensions.
    #[must_use]
    pub const fn enabled(&self) -> Enabled {
        self.enabled
    }

    /// Whether credentials are protected by TLS.
    #[must_use]
    pub const fn secure(&self) -> bool {
        self.config.secure
    }

    /// Current capabilities seen by a client.
    #[must_use]
    pub fn capabilities(&self) -> &[String] {
        &self.caps
    }

    /// Mailbox facts sent or received during and after selection.
    #[must_use]
    pub const fn mailbox(&self) -> &Mailbox {
        &self.mailbox
    }

    /// Latest selected mailbox size.
    #[must_use]
    pub const fn exists(&self) -> u32 {
        match self.mailbox.exists {
            Some(n) => n,
            None => 0,
        }
    }
}
