#![no_std]
//! SMTP, submission and LMTP over one Fictionet byte stream.
//!
//! Call [`Smtp::new`] with the time in microseconds, [`Role`] and [`Config`].
//! Offer at most one stream segment when [`Smtp::room_below`] permits.
//! Drain [`Smtp::give_below`] in order and handle [`Smtp::give_above`].
//! Call [`Smtp::step`] after draining, after input and at [`Smtp::wake`].
//! Time never goes backwards. A clone owns independent buffers and state.
//!
//! A server asks for a decision on each path and then the whole message.
//! Accept the latter only after taking responsibility for delivery. The
//! application owns relay policy, trace fields, queueing, DSNs and storage.
//! A client automatically greets the peer. Wait for [`Event::Ready`] before
//! sending a transaction. A server's envelope decisions are independent
//! of the header addresses. Treat the AUTH submitter parameter as untrusted.
//!
//! After [`Event::StartTls`] flush prior writes, discard any remaining plaintext
//! in the adapter and perform TLS. Offer [`Command::TlsEstablished`] only on
//! authenticated success according to local policy. Discard the connection
//! on failure. Never replay plaintext as decrypted input.

extern crate alloc;
mod auth;
mod client;
mod connection;
mod data;
mod notification;
mod server;
pub use notification::Attempt;

use alloc::{boxed::Box, string::String, vec::Vec};
use fictionet_core::Time;
pub use fictionet_interface_byte_stream::{Command as Write, Event as Read};
use fictionet_proto_sasl as sasl;
pub use fictionet_proto_sasl::{Credentials, Mechanism, Verifier};
pub use fictionet_proto_smtp::{Body, Mail, Recipient, Reply, Status};

/// Which endpoint this connection implements.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Role {
    /// Initiates transactions.
    Client,
    /// Solicits application decisions.
    Server,
}

/// Service selected by the caller.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Service {
    /// SMTP relay.
    Smtp,
    /// Authenticated submission. Requires qualified domains.
    Submission,
    /// Local delivery with a final reply per accepted recipient.
    Lmtp,
}

/// Transport capability. TLS remains entirely with the caller.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Transport {
    /// No upgrade available.
    Plain,
    /// TLS upgrade available.
    StartTls,
    /// TLS already active.
    Encrypted,
}

/// Credential policy on both ends.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Authentication {
    /// Never advertise or attempt AUTH.
    Disabled,
    /// Only over TLS.
    Encrypted,
    /// Explicitly permit credentials over an unprotected stream.
    AllowPlaintext,
}

/// Limits in octets unless otherwise noted.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// Largest incoming or outgoing stream segment, 16 KiB.
    pub segment: usize,
    /// Whole message including headers, 25 MiB.
    pub message: usize,
    /// Aggregate header sections, 256 KiB.
    pub headers: usize,
    /// MIME entities, including the root, 1024.
    pub parts: usize,
    /// Maximum MIME nesting below the root, 24. Capped at 64.
    pub depth: usize,
    /// Message line without CRLF or transparency dot, 998.
    pub line: usize,
    /// Commands including extension parameters and CRLF, 1536.
    /// Ordinary commands remain limited to 512.
    pub command: usize,
    /// Aggregate multiline reply with framing, 16 KiB.
    pub reply: usize,
    /// Recipients per transaction, 100.
    pub recipients: usize,
    /// Decoded authentication data and SCRAM work factor.
    pub sasl: sasl::Limits,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            segment: 16384,
            message: 25 * 1024 * 1024,
            headers: 256 * 1024,
            parts: 1024,
            depth: 24,
            line: 998,
            command: 1536,
            reply: 16384,
            recipients: 100,
            sasl: sasl::Limits::default(),
        }
    }
}

/// One endpoint's settings. The default is SMTP on a plain stream with
/// credentials forbidden, a ten minute timeout and the name localhost.
#[derive(Clone, Debug)]
pub struct Config {
    /// Local domain or client address literal.
    pub name: String,
    /// Protocol profile.
    pub service: Service,
    /// Stream security and upgrade support.
    pub transport: Transport,
    /// When credentials may be used.
    pub authentication: Authentication,
    /// Resource bounds.
    pub limits: Limits,
    /// Per-command timeout in microseconds. Also limits server inactivity.
    pub timeout: u64,
}
impl Default for Config {
    fn default() -> Self {
        Self {
            name: String::from("localhost"),
            service: Service::Smtp,
            transport: Transport::Plain,
            authentication: Authentication::Encrypted,
            limits: Limits::default(),
            timeout: 600_000_000,
        }
    }
}

/// How the client will send message content.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Transfer {
    /// Dot transparency and a final period line.
    Data,
    /// Send BDAT blocks of at most this many octets.
    Chunks(usize),
}

/// An envelope and canonical message. Use CRLF for every line including the last.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Message {
    /// MAIL FROM and parameters.
    pub mail: Mail,
    /// Recipients in order, duplicates included.
    pub recipients: Vec<Recipient>,
    /// Message bytes without transparency.
    pub bytes: Vec<u8>,
}

/// Which step determined the outcome.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Stage {
    /// Sender rejected.
    Mail,
    /// Recipient rejected.
    Recipient,
    /// Content or final delivery response.
    Message,
    /// Connection lost before a result. Delivery may be uncertain.
    Interrupted,
}

/// One result per original recipient, in order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Outcome {
    /// Forward path and options.
    pub recipient: Recipient,
    /// Where the result was determined.
    pub stage: Stage,
    /// None on interruption without a reply.
    pub reply: Option<Reply>,
}

/// Policy answer. Refusals use 4xx or 5xx and a matching enhanced status.
#[derive(Clone, Debug)]
pub enum Decision {
    /// Accept this sender, recipient or delivery.
    Accept,
    /// Refuse with a single-line reply.
    Reject(Reply),
}

/// Input from the application. Debug prints only the variant name.
#[derive(Clone)]
pub enum Command {
    /// Client asks for an advertised upgrade.
    StartTls,
    /// Either end confirms the caller's TLS handshake.
    TlsEstablished,
    /// Client credentials and fresh SCRAM nonce.
    Authenticate(Mechanism, Credentials, String),
    /// Client sends an entire transaction.
    Send(Box<Message>, Transfer),
    /// Client liveness probe.
    Noop,
    /// Request verification of a mailbox or user name.
    Verify(String),
    /// Client resets the transaction.
    Reset,
    /// Client closes politely.
    Quit,
    /// Server response to a path or message question.
    Decide(Decision),
    /// LMTP server responses to a message in accepted recipient order.
    Deliver(Vec<Decision>),
    /// Server accepts or rejects a presented password and authorization.
    Verified(bool),
    /// Server returns an authorized verifier and fresh nonce suffix, or rejects.
    Account(Option<(Verifier, String)>),
}

/// A notice or a question from the engine.
#[derive(Clone)]
pub enum Event {
    /// Client greeting complete, including an optional EHLO capability list.
    Ready(Reply),
    /// Switch the transport. No further stream input until TLS is established.
    StartTls,
    /// Server asks whether to accept the reverse path.
    Sender(Mail),
    /// Server asks whether to accept a forward path.
    Recipient(Recipient),
    /// Server requests a final decision on accepted recipients.
    Message(Message),
    /// Server requests password and authorization checks.
    Verify(Credentials),
    /// Server requests an authorized SCRAM verifier.
    Lookup {
        /// Account name.
        username: String,
        /// Requested identity, empty for default.
        authorization: String,
    },
    /// Authentication succeeded at this endpoint.
    Authenticated,
    /// Client result of VRFY, NOOP, RSET, QUIT or an unsuccessful negotiation.
    Reply(Reply),
    /// Client outcomes for one transaction.
    Results(Vec<Outcome>),
    /// Connection finished, after any outstanding results.
    Closed(End),
}

/// How the session ended.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum End {
    /// QUIT or shutdown reply.
    Quit,
    /// Malformed or ambiguous framing.
    Protocol,
    /// Deadline elapsed.
    Timeout,
    /// Transport ended.
    Transport,
}

/// Why a local command was refused.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Refusal {
    /// Retry after draining pending output or events.
    Busy,
    /// Wrong role or phase.
    Sequence,
    /// Insufficient transport security or unavailable extension.
    Policy,
    /// Invalid syntax or limits.
    Invalid,
}

impl core::fmt::Display for Refusal {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Busy => "connection has pending work",
            Self::Sequence => "command out of sequence",
            Self::Policy => "transport or extension policy forbids this command",
            Self::Invalid => "invalid command or limits",
        })
    }
}
impl core::error::Error for Refusal {}

// A refused command may own a password, a verifier or a private message.
impl core::fmt::Debug for Command {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::StartTls => "StartTls",
            Self::TlsEstablished => "TlsEstablished",
            Self::Authenticate(..) => "Authenticate",
            Self::Send(..) => "Send",
            Self::Noop => "Noop",
            Self::Verify(_) => "Verify",
            Self::Reset => "Reset",
            Self::Quit => "Quit",
            Self::Decide(_) => "Decide",
            Self::Deliver(_) => "Deliver",
            Self::Verified(_) => "Verified",
            Self::Account(_) => "Account",
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Phase {
    Greeting,
    Hello,
    Helo,
    Idle,
    Upgrade,
    Tls,
    Auth,
    Verify,
    Lookup,
    Sender,
    Recipient,
    Data,
    Content,
    Chunk,
    Final,
    FailedChunk,
    Reset,
    Simple,
    Quit,
    Closed,
}

#[derive(Clone, Default)]
struct Line {
    bytes: Vec<u8>,
    overflow: bool,
    cr: bool,
}

/// All state of one endpoint. No I/O and no shared session state.
#[derive(Clone)]
pub struct Smtp {
    config: Config,
    role: Role,
    phase: Phase,
    now: u64,
    deadline: u64,
    input: Vec<u8>,
    pos: usize,
    line: Line,
    output: Vec<u8>,
    sent: usize,
    event: Option<Event>,
    end: Option<End>,
    close: bool,
    hello: Option<String>,
    extended: bool,
    authenticated: bool,
    server_auth: Option<sasl::Server>,
    client_auth: Option<sasl::Client>,
    server: server::Session,
    client: client::Session,
}
