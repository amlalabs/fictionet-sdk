//! A bounded SSH server with named decisions and channel credit.
//! Application event spans remain valid until the next mutating call.
//! The transport is a single byte flow; channels have independent storage.

mod front;
mod state;
#[cfg(test)]
use fictionet_codec::Parse;
#[cfg(test)]
use fictionet_codec::layout::Layout;
#[cfg(test)]
use front::read;
use front::{contains_algorithm, emit, first_algorithm, put, string};
pub use state::State;

use crate::shape::{Due, Gives, Row, Takes, Timed, drive, each, earliest, offer, sweep};
use core::marker::PhantomData;
use fictionet_codec::parse::Span;
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_crypto::{Aead, Hash, KeyExchange, Random, Sign};
use fictionet_protocols::ssh::{self as wire, authentication as auth, exchange};
use fictionet_protocols::ssh_connection as channel;
use state::{Message, decrease, grant, increase, name, transition};

const IDENTIFICATION: &[u8] = b"SSH-2.0-fictionet";
const KEX: &[u8] = b"curve25519-sha256";
const HOST: &[u8] = b"ssh-ed25519";
const CIPHER: &[u8] = b"aes128-gcm@openssh.com";
const MAC: &[u8] = b"hmac-sha2-256";
const WIRE: usize = wire::MAX_PACKET + 16;
const BUFFER: usize = 4096;
const RECEIVE: usize = 4096;
/// The longest bind address a forwarding listener keeps (RFC 4254 section 7.1).
const ADDRESS: usize = 255;
/// The lowest unprivileged TCP port, the least a port-0 bind may report.
const UNPRIVILEGED: u16 = 1024;
/// Channel open failure reasons, RFC 4254 section 5.1.
const PROHIBITED: u32 = 1;
const UNKNOWN: u32 = 3;
const RESOURCE: u32 = 4;
/// Room for an exit-signal's name, message and language tag.
const EXIT: usize = 1024;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Protocol(wire::Error),
    Crypto(fictionet_crypto::Error),
    State,
    Limit,
    Algorithm,
    Window,
    Channel,
    Timeout,
}

impl From<wire::Error> for Error {
    fn from(error: wire::Error) -> Self {
        Self::Protocol(error)
    }
}
impl From<fictionet_crypto::Error> for Error {
    fn from(error: fictionet_crypto::Error) -> Self {
        Self::Crypto(error)
    }
}

/// A pending name is valid for one decision, until its deadline.
/// Writable adds credit; Data consumes credit supplied with Read.
#[derive(Clone, Copy, Debug)]
pub enum Event {
    Password {
        pending: u64,
        user: Span,
        password: Span,
    },
    Opened {
        channel: u32,
    },
    /// The peer asks to open a direct-tcpip channel (RFC 4254 section 7.2).
    /// RequestResult accepts it (Opened follows) or refuses it.
    Open {
        pending: u64,
        channel: u32,
        request: channel::OpenKind,
    },
    /// A tcpip-forward or cancel-tcpip-forward request (RFC 4254 section
    /// 7.1), answered with GlobalResult.
    Global {
        pending: u64,
        request: channel::GlobalRequest,
    },
    /// A global request the application accepted that the engine refused
    /// on the wire: the listener table was full, the address and port were
    /// already bound, the port reported for a port-0 bind was privileged,
    /// or a cancel named no bound listener.
    GlobalRefused {
        pending: u64,
    },
    /// A channel this side opened, named by the token its command gave.
    Confirmed {
        token: u64,
        channel: u32,
    },
    /// A channel this side asked for was refused, by the peer or here.
    Refused {
        token: u64,
        reason: u32,
    },
    Writable {
        channel: u32,
        more: usize,
    },
    Data {
        channel: u32,
        data: Span,
        extended: Option<u32>,
    },
    Request {
        pending: u64,
        channel: u32,
        request: channel::SessionRequest,
    },
    /// A request that takes no decision and gets no reply: window-change,
    /// xon-xoff, signal, exit-status, and exit-signal (RFC 4254 sections 6.7
    /// to 6.10).
    Notice {
        channel: u32,
        request: channel::SessionRequest,
    },
    Eof {
        channel: u32,
    },
    Closed {
        channel: u32,
    },
    Disconnected,
}

/// All commands are consumed. Dead names do nothing. A write beyond
/// Writable credit closes only its channel. Read credit is additive.
/// RequestResult answers channel requests and direct-tcpip opens.
/// GlobalResult's port is the port bound, sent back only when the request
/// asked for port 0; for that request it must be an unprivileged port, 1024
/// or above (RFC 4254 section 7.1). Forward opens a forwarded-tcpip channel
/// for a listener the peer had bound; Confirmed or Refused answers its token.
/// X11 opens an x11 channel while a session has X11 forwarding accepted.
/// ExitStatus and ExitSignal report that the program ended; the notice
/// leaves after the channel's queued data and before its EOF and CLOSE,
/// and no data is taken after it. One exit per channel.
pub enum Command<B> {
    Authenticate {
        pending: u64,
        accepted: bool,
    },
    RequestResult {
        pending: u64,
        accepted: bool,
    },
    GlobalResult {
        pending: u64,
        accepted: bool,
        port: u16,
    },
    Forward {
        token: u64,
        address: Piece<B>,
        port: u16,
        originator: Piece<B>,
        originator_port: u16,
    },
    X11 {
        token: u64,
        originator: Piece<B>,
        originator_port: u16,
    },
    ExitStatus {
        channel: u32,
        status: u32,
    },
    ExitSignal {
        channel: u32,
        signal: Piece<B>,
        core_dumped: bool,
        message: Piece<B>,
        language: Piece<B>,
    },
    Read {
        channel: u32,
        more: usize,
    },
    Data {
        channel: u32,
        data: Piece<B>,
    },
    Eof {
        channel: u32,
    },
    Close {
        channel: u32,
    },
    Disconnect,
}

enum Protection<A> {
    Clear,
    Encrypted { cipher: A, iv: [u8; 12] },
}

/// What a channel this side opens asks the peer for, RFC 4254 section 7.2.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Opening {
    Forwarded { port: u16, originator_port: u16 },
    X11 { originator_port: u16 },
}

/// An exit notification the application reported, waiting to be sent
/// before EOF and CLOSE (RFC 4254 section 6.10). Signal strings wait in
/// the channel's exit buffer, one after another.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Exit {
    None,
    Status(u32),
    Signal {
        core_dumped: bool,
        signal: usize,
        message: usize,
        language: usize,
    },
}

/// X11 forwarding a session allowed, RFC 4254 section 6.3.1: for one
/// connection or for many.
#[derive(Clone, Copy, PartialEq, Eq)]
enum X11Grant {
    Off,
    Single,
    Many,
}

/// A channel this side opens: its CHANNEL_OPEN is queued (the address and
/// originator strings wait at the front of its send buffer), sent, or
/// refused. None once the peer confirms, and for channels the peer opened.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Local {
    None,
    Queued {
        opening: Opening,
        address: usize,
        originator: usize,
    },
    Sent,
    Refused(u32),
}

/// A forwarding listener the peer bound with tcpip-forward.
#[derive(Clone, Copy)]
struct Listener {
    bound: bool,
    port: u16,
    length: usize,
    address: [u8; ADDRESS],
}
impl Listener {
    const EMPTY: Self = Self {
        bound: false,
        port: 0,
        length: 0,
        address: [0; ADDRESS],
    };
}

#[derive(Clone, Copy)]
struct Channel {
    open: bool,
    deciding: bool,
    local: Local,
    token: Option<u64>,
    id: u32,
    peer: u32,
    send: u32,
    receive: u32,
    packet: u32,
    credit: u32,
    read: usize,
    outgoing: usize,
    incoming: usize,
    adjust: u32,
    confirm: bool,
    opened: bool,
    sent_eof: bool,
    emit_eof: bool,
    received_eof: bool,
    eof: bool,
    sent_close: bool,
    emit_close: bool,
    peer_closed: bool,
    closed: bool,
    started: bool,
    x11: X11Grant,
    exit: Exit,
    exited: bool,
    /// A session channel (RFC 4254 section 6): the only kind that takes
    /// channel requests, X11 grants, and exit notices.
    session: bool,
}
impl Channel {
    const EMPTY: Self = Self {
        session: false,
        open: false,
        deciding: false,
        local: Local::None,
        token: None,
        id: 0,
        peer: 0,
        send: 0,
        receive: 0,
        packet: 0,
        credit: 0,
        read: 0,
        outgoing: 0,
        incoming: 0,
        adjust: 0,
        confirm: false,
        opened: false,
        sent_eof: false,
        emit_eof: false,
        received_eof: false,
        eof: false,
        sent_close: false,
        emit_close: false,
        peer_closed: false,
        closed: false,
        started: false,
        x11: X11Grant::Off,
        exit: Exit::None,
        exited: false,
    };
}

#[derive(Clone, Copy)]
enum ChannelSignal {
    Open {
        id: u32,
        peer: u32,
        send: u32,
        receive: u32,
        packet: u32,
    },
    Propose {
        id: u32,
        peer: u32,
        send: u32,
        receive: u32,
        packet: u32,
    },
    Accept,
    Ask {
        id: u32,
        token: u64,
        receive: u32,
        local: Local,
    },
    Asked,
    Confirm {
        peer: u32,
        send: u32,
        packet: u32,
    },
    Refuse(u32),
    Reset,
    PeerEof,
    PeerClose,
    Adjust(u32),
    Read(usize),
    Write {
        count: u32,
        end: usize,
    },
    Close(bool),
    Started,
    Grant(X11Grant),
    X11Used,
    Exit(Exit),
    SentExit,
    Confirmed,
    SentData(usize),
    SentEof,
    SentClose,
    Adjusted,
    Opened,
    Writable(u32),
    Received {
        receive: u32,
        end: usize,
    },
    Delivered(usize),
    Eof,
    Release,
}

impl Row<ChannelSignal> for Channel {
    fn on(mut self, signal: ChannelSignal) -> (Self, bool) {
        match signal {
            ChannelSignal::Open {
                id,
                peer,
                send,
                receive,
                packet,
            } => {
                if self.open {
                    return (self, false);
                }
                self = Self {
                    open: true,
                    id,
                    peer,
                    send,
                    receive,
                    packet,
                    confirm: true,
                    opened: true,
                    session: true,
                    ..Self::EMPTY
                };
            }
            ChannelSignal::Propose {
                id,
                peer,
                send,
                receive,
                packet,
            } => {
                if self.open {
                    return (self, false);
                }
                self = Self {
                    open: true,
                    deciding: true,
                    id,
                    peer,
                    send,
                    receive,
                    packet,
                    ..Self::EMPTY
                };
            }
            ChannelSignal::Accept => {
                if !self.deciding {
                    return (self, false);
                }
                self.deciding = false;
                self.confirm = true;
                self.opened = true;
            }
            ChannelSignal::Ask {
                id,
                token,
                receive,
                local,
            } => {
                if self.open {
                    return (self, false);
                }
                self = Self {
                    open: true,
                    local,
                    token: Some(token),
                    id,
                    receive,
                    ..Self::EMPTY
                };
            }
            ChannelSignal::Asked => self.local = Local::Sent,
            ChannelSignal::Confirm { peer, send, packet } => {
                if self.local != Local::Sent {
                    return (self, false);
                }
                self.local = Local::None;
                self.peer = peer;
                self.send = send;
                self.packet = packet;
                self.opened = true;
            }
            ChannelSignal::Refuse(reason) => {
                if self.local != Local::Sent {
                    return (self, false);
                }
                self.local = Local::Refused(reason);
            }
            ChannelSignal::Reset => {
                self.exit = Exit::None;
                self.sent_close = true;
                self.emit_close = true;
                self.outgoing = 0;
                self.incoming = 0;
                self.credit = 0;
                self.adjust = 0;
                self.emit_eof = false;
                self.eof = false;
                self.closed = true;
            }
            ChannelSignal::PeerEof => {
                if self.received_eof {
                    return (self, false);
                }
                self.received_eof = true;
                self.eof = !self.sent_close;
            }
            ChannelSignal::PeerClose => {
                self.exit = Exit::None;
                if !self.sent_close {
                    self.sent_close = true;
                    self.emit_close = true;
                }
                self.peer_closed = true;
                self.outgoing = 0;
                self.emit_eof = false;
                self.closed = true;
                self.credit = 0;
                self.adjust = 0;
            }
            ChannelSignal::Adjust(more) => {
                if !self.sent_close {
                    let Ok(reserved) = u32::try_from(self.outgoing) else {
                        return (self, false);
                    };
                    if increase(self.send, reserved)
                        .and_then(|sum| increase(sum, more))
                        .is_none()
                    {
                        return (self, false);
                    }
                    let Some(send) = increase(self.send, more) else {
                        return (self, false);
                    };
                    self.send = send;
                }
            }
            ChannelSignal::Read(more) => {
                if !self.sent_close || self.peer_closed {
                    self.read = self.read.saturating_add(more);
                }
            }
            ChannelSignal::Write { count, end } => {
                let (Some(credit), Some(send)) =
                    (self.credit.checked_sub(count), self.send.checked_sub(count))
                else {
                    return (self, false);
                };
                self.credit = credit;
                self.send = send;
                self.outgoing = end;
            }
            ChannelSignal::Close(close) => {
                if !self.sent_close {
                    self.credit = 0;
                    if close {
                        self.sent_close = true;
                        self.emit_close = true;
                    } else if !self.sent_eof {
                        self.sent_eof = true;
                        self.emit_eof = true;
                    }
                }
            }
            ChannelSignal::Started => self.started = true,
            ChannelSignal::Grant(grant) => self.x11 = grant,
            ChannelSignal::Exit(exit) => {
                if self.sent_close || self.exited {
                    return (self, false);
                }
                self.exit = exit;
                self.exited = true;
                self.credit = 0;
            }
            ChannelSignal::SentExit => self.exit = Exit::None,
            ChannelSignal::X11Used => {
                if self.x11 == X11Grant::Single {
                    self.x11 = X11Grant::Off;
                }
            }
            ChannelSignal::Confirmed => self.confirm = false,
            ChannelSignal::SentData(count) => {
                let Some(remaining) = self.outgoing.checked_sub(count) else {
                    return (self, false);
                };
                self.outgoing = remaining;
            }
            ChannelSignal::SentEof => self.emit_eof = false,
            ChannelSignal::SentClose => self.emit_close = false,
            ChannelSignal::Adjusted => {
                let Some(receive) = increase(self.receive, self.adjust) else {
                    return (self, false);
                };
                self.receive = receive;
                self.adjust = 0;
            }
            ChannelSignal::Opened => self.opened = false,
            ChannelSignal::Writable(more) => {
                let Some(credit) = increase(self.credit, more) else {
                    return (self, false);
                };
                self.credit = credit;
            }
            ChannelSignal::Received { receive, end } => {
                self.receive = receive;
                self.incoming = end;
            }
            ChannelSignal::Delivered(count) => {
                let (Some(incoming), Some(read)) = (
                    self.incoming.checked_sub(count),
                    self.read.checked_sub(count),
                ) else {
                    return (self, false);
                };
                let adjust = if self.sent_close {
                    self.adjust
                } else {
                    let Ok(count) = u32::try_from(count) else {
                        return (self, false);
                    };
                    let Some(adjust) = increase(self.adjust, count) else {
                        return (self, false);
                    };
                    adjust
                };
                self.incoming = incoming;
                self.read = read;
                self.adjust = adjust;
            }
            ChannelSignal::Eof => self.eof = false,
            ChannelSignal::Release => self = Self::EMPTY,
        }
        (self, true)
    }
}

#[derive(Clone, Copy)]
enum Question {
    Empty,
    Password {
        user: Span,
        password: Span,
    },
    Request {
        channel: u32,
        request: channel::SessionRequest,
        reply: bool,
        starts: bool,
    },
    Open {
        channel: u32,
        request: channel::OpenKind,
    },
    Global {
        request: channel::GlobalRequest,
        reply: bool,
    },
}

/// Whose turn a decision waits for: replies keep request order per owner
/// (RFC 4254 sections 4 and 5.4).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Owner {
    None,
    Password,
    Global,
    Channel(u32),
}

/// Which command answers a decision.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Decision {
    Password,
    Channel,
    Global,
}

impl Question {
    fn decision(self) -> Option<Decision> {
        match self {
            Question::Empty => None,
            Question::Password { .. } => Some(Decision::Password),
            Question::Request { .. } | Question::Open { .. } => Some(Decision::Channel),
            Question::Global { .. } => Some(Decision::Global),
        }
    }

    fn owner(self) -> Owner {
        match self {
            Question::Empty => Owner::None,
            Question::Password { .. } => Owner::Password,
            Question::Global { .. } => Owner::Global,
            Question::Request { channel, .. } | Question::Open { channel, .. } => {
                Owner::Channel(channel)
            }
        }
    }
}
#[derive(Clone, Copy)]
struct Pending {
    question: Question,
    id: u64,
    deadline: Time,
    reported: bool,
    answer: Option<bool>,
    port: u16,
    /// REQUEST_FAILUREs owed to global requests that arrived before this
    /// reply-wanted one and took no decision; they leave before its reply.
    before: u64,
    length: usize,
    offset: usize,
}
impl Pending {
    const EMPTY: Self = Self {
        question: Question::Empty,
        id: 0,
        deadline: Time(0),
        reported: false,
        answer: None,
        port: 0,
        before: 0,
        length: 0,
        offset: 0,
    };

    /// A global request whose answer goes back to the peer.
    fn replied_global(&self) -> bool {
        matches!(self.question, Question::Global { reply: true, .. })
    }
}

#[derive(Clone, Copy)]
enum PendingSignal {
    Shift {
        end: usize,
        length: usize,
    },
    Ask {
        question: Question,
        id: u64,
        deadline: Time,
        length: usize,
        offset: usize,
    },
    Report,
    Notice,
    Answer {
        accepted: bool,
        port: u16,
    },
    Reject,
    /// Owes this many earlier refusals before the reply.
    Owe(u64),
    /// One owed refusal was sent.
    Refused,
    Release,
}

impl Row<PendingSignal> for Pending {
    fn on(mut self, signal: PendingSignal) -> (Self, bool) {
        match signal {
            PendingSignal::Shift { end, length } => {
                if self.offset < end || matches!(self.question, Question::Empty) || length == 0 {
                    return (self, false);
                }
                self.offset = self.offset.saturating_sub(length);
            }
            PendingSignal::Ask {
                question,
                id,
                deadline,
                length,
                offset,
            } => {
                if !matches!(self.question, Question::Empty) {
                    return (self, false);
                }
                self = Self {
                    question,
                    id,
                    deadline,
                    reported: false,
                    answer: None,
                    port: 0,
                    before: 0,
                    length,
                    offset,
                };
            }
            PendingSignal::Report => self.reported = true,
            PendingSignal::Notice => self.answer = Some(true),
            PendingSignal::Answer { accepted, port } => {
                self.answer = Some(accepted);
                self.port = port;
            }
            PendingSignal::Reject => {
                self.reported = true;
                self.answer = Some(false);
            }
            PendingSignal::Owe(count) => self.before = count,
            PendingSignal::Refused => match self.before.checked_sub(1) {
                Some(before) => self.before = before,
                None => return (self, false),
            },
            PendingSignal::Release => self = Self::EMPTY,
        }
        (self, true)
    }
}

// Transport replies are held by the single transport state, never appended.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reply {
    None,
    Identification,
    Offer,
    Exchange,
    NewKeys,
    Service,
    OpenFailure { peer: u32, reason: u32 },
    Unimplemented(u32),
    Disconnect,
}

/// N bounds both channels and unanswered decisions. Each decision owns
/// a payload until answered or timed out. Storage never grows.
pub struct Server<K: KeyExchange, S: Sign, H: Hash, A, R, const N: usize> {
    state: State,
    resume: State,
    rx: [u8; WIRE],
    used: usize,
    needed: usize,
    payload: Span,
    view: [u8; RECEIVE],
    view_pending: Option<usize>,
    view_len: usize,
    lines: wire::Lines,
    tx: [u8; WIRE],
    sent: usize,
    written: usize,
    reply: Reply,
    exchange_bytes: [u8; 256],
    exchange_reply: Option<exchange::Reply>,
    send_key: [u8; 16],
    send_iv: [u8; 12],
    incoming: Protection<A>,
    outgoing: Protection<A>,
    receive_key: [u8; 16],
    receive_iv: [u8; 12],
    session: [u8; 32],
    has_session: bool,
    client: [u8; wire::MAX_VERSION_LINE],
    client_len: usize,
    algorithms: [u8; 512],
    algorithms_len: usize,
    transcript: H,
    discard_guess: bool,
    private: S::Private,
    public: [u8; 32],
    random: R,
    channels: [Channel; N],
    received: [[u8; RECEIVE]; N],
    extended: [[u32; RECEIVE]; N],
    is_extended: [[bool; RECEIVE]; N],
    sending: [[u8; BUFFER]; N],
    exits: [[u8; EXIT]; N],
    pending: [Pending; N],
    listeners: [Listener; N],
    refused: Option<(u64, u32)>,
    /// REQUEST_FAILUREs owed after every pending reply-wanted global
    /// request: unknown requests and requests that found no room.
    refusals: u64,
    /// A global request the application accepted that the engine refused,
    /// until the application is told.
    overruled: Option<u64>,
    questions: [u8; WIRE],
    question_used: usize,
    next_channel: u64,
    next_pending: u64,
    wire_cursor: usize,
    event_cursor: usize,
    timeout: u64,
    now: Time,
    window: u32,
    packet: u32,
    sequence: u32,
    error: Option<Error>,
    disconnected: bool,
    algorithms_type: PhantomData<(K, S)>,
}

fn hash_string<H: Hash>(hash: &mut H, bytes: &[u8]) -> Result<(), Error> {
    let length = u32::try_from(bytes.len()).map_err(|_| Error::Limit)?;
    hash.update(&length.to_be_bytes());
    hash.update(bytes);
    Ok(())
}

fn hash_secret<H: Hash>(hash: &mut H, secret: &[u8; 32]) -> Result<(), Error> {
    let mut start = 0usize;
    let mut looking = true;
    while looking {
        match secret.get(start) {
            Some(0) => start = start.saturating_add(1),
            _ => looking = false,
        }
    }
    let bytes = secret.get(start..).ok_or(Error::Limit)?;
    let positive = match bytes.first() {
        Some(byte) => byte & 0x80 != 0,
        None => false,
    };
    let length = bytes
        .len()
        .checked_add(usize::from(positive))
        .ok_or(Error::Limit)?;
    hash.update(
        &u32::try_from(length)
            .map_err(|_| Error::Limit)?
            .to_be_bytes(),
    );
    if positive {
        hash.update(&[0]);
    }
    hash.update(bytes);
    Ok(())
}

fn derive<H: Hash<Out = [u8; 32]>>(
    secret: &[u8; 32],
    hash: &[u8; 32],
    label: u8,
    session: &[u8; 32],
) -> Result<[u8; 32], Error> {
    let mut state = H::new();
    hash_secret(&mut state, secret)?;
    state.update(hash);
    state.update(&[label]);
    state.update(session);
    Ok(state.finish())
}

fn next_iv(iv: &mut [u8; 12]) -> Result<(), Error> {
    let counter = u64::from_be_bytes(
        iv.get(4..)
            .ok_or(Error::Limit)?
            .try_into()
            .map_err(|_| Error::Limit)?,
    );
    let counter = counter.checked_add(1).ok_or(Error::Limit)?;
    iv.get_mut(4..)
        .ok_or(Error::Limit)?
        .copy_from_slice(&counter.to_be_bytes());
    Ok(())
}

impl<K, S, H, A, R, const N: usize> Server<K, S, H, A, R, N>
where
    K: KeyExchange<Answer = [u8; 32], Shared = [u8; 32]>,
    S: Sign,
    H: Hash<Out = [u8; 32]>,
    A: Aead,
    R: Random,
{
    /// Window is capped by the fixed receive storage. Timeout uses Time units.
    pub fn new(
        random: R,
        private: S::Private,
        public: [u8; 32],
        window: u32,
        packet: u32,
        timeout: u64,
    ) -> Result<Self, Error> {
        if A::KEY != 16 || H::LEN != 32 || packet == 0 || packet > 32755 || timeout == 0 {
            return Err(Error::Limit);
        }
        Ok(Self {
            state: State::Version,
            resume: State::Service,
            rx: [0; WIRE],
            used: 0,
            needed: 4,
            payload: Span::EMPTY,
            view: [0; RECEIVE],
            view_pending: None,
            view_len: 0,
            lines: wire::Lines::new(),
            tx: [0; WIRE],
            sent: 0,
            written: 0,
            reply: Reply::Identification,
            exchange_bytes: [0; 256],
            exchange_reply: None,
            send_key: [0; 16],
            send_iv: [0; 12],
            incoming: Protection::Clear,
            outgoing: Protection::Clear,
            receive_key: [0; 16],
            receive_iv: [0; 12],
            session: [0; 32],
            has_session: false,
            client: [0; wire::MAX_VERSION_LINE],
            client_len: 0,
            algorithms: [0; 512],
            algorithms_len: 0,
            transcript: H::new(),
            discard_guess: false,
            private,
            public,
            random,
            channels: [Channel::EMPTY; N],
            received: [[0; RECEIVE]; N],
            extended: [[0; RECEIVE]; N],
            is_extended: [[false; RECEIVE]; N],
            sending: [[0; BUFFER]; N],
            exits: [[0; EXIT]; N],
            pending: [Pending::EMPTY; N],
            listeners: [Listener::EMPTY; N],
            refused: None,
            refusals: 0,
            overruled: None,
            questions: [0; WIRE],
            question_used: 0,
            next_channel: 0,
            next_pending: 0,
            timeout,
            now: Time(0),
            wire_cursor: 0,
            event_cursor: 0,
            window: window.min(u32::try_from(RECEIVE).map_err(|_| Error::Limit)?),
            packet,
            sequence: 0,
            error: None,
            disconnected: false,
            algorithms_type: PhantomData,
        })
    }

    pub fn state(&self) -> State {
        self.state
    }

    /// Valid until the next call that mutates the server.
    pub fn bytes(&self, span: Span) -> Result<&[u8], Error> {
        let bytes = match self.view_pending {
            Some(index) => {
                let pending = self.pending.get(index).ok_or(Error::Limit)?;
                let end = pending
                    .offset
                    .checked_add(pending.length)
                    .ok_or(Error::Limit)?;
                self.questions
                    .get(pending.offset..end)
                    .ok_or(Error::Limit)?
            }
            None => self.view.get(..self.view_len).ok_or(Error::Limit)?,
        };
        span.of(bytes).ok_or(Error::Limit)
    }

    fn payload_bytes(&self, span: Span) -> Result<&[u8], Error> {
        span.of(self.payload.of(&self.rx).ok_or(Error::Limit)?)
            .ok_or(Error::Limit)
    }

    fn phase(&mut self, message: Message) -> Result<(), Error> {
        self.state = transition(self.state, message, self.resume).ok_or(Error::State)?;
        Ok(())
    }

    fn fail(&mut self, error: Error) {
        let _ = self.phase(Message::Disconnect);
        self.reply = Reply::None;
        self.written = 0;
        self.sent = 0;
        self.error = Some(error);
        each(&mut self.pending, PendingSignal::Release);
        self.question_used = 0;
    }

    fn algorithms(&mut self, value: wire::KexInit) -> Result<(), Error> {
        let payload = self.payload.of(&self.rx).ok_or(Error::Limit)?;
        let supported = [
            (value.kex_algorithms, KEX),
            (value.server_host_key_algorithms, HOST),
            (value.encryption_client_to_server, CIPHER),
            (value.encryption_server_to_client, CIPHER),
            (value.mac_client_to_server, MAC),
            (value.mac_server_to_client, MAC),
            (value.compression_client_to_server, &b"none"[..]),
            (value.compression_server_to_client, &b"none"[..]),
        ];
        let mut agreed = Ok(true);
        for (span, name) in supported {
            if let Ok(prior) = agreed {
                agreed = match span.of(payload) {
                    Some(list) => Ok(prior && contains_algorithm(list, name)),
                    None => Err(Error::Limit),
                };
            }
        }
        if !agreed? {
            return Err(Error::Algorithm);
        }
        let guessed = first_algorithm(value.kex_algorithms.of(payload).ok_or(Error::Limit)?, KEX)
            && first_algorithm(
                value
                    .server_host_key_algorithms
                    .of(payload)
                    .ok_or(Error::Limit)?,
                HOST,
            );
        self.discard_guess = value.first_kex_packet_follows.value != 0 && !guessed;
        self.transcript = H::new();
        hash_string(
            &mut self.transcript,
            self.client.get(..self.client_len).ok_or(Error::Limit)?,
        )?;
        hash_string(&mut self.transcript, IDENTIFICATION)?;
        hash_string(&mut self.transcript, payload)?;
        hash_string(
            &mut self.transcript,
            self.algorithms
                .get(..self.algorithms_len)
                .ok_or(Error::Limit)?,
        )?;
        let mut host = [0; 64];
        let end = string(&mut host, 0, HOST)?;
        let end = string(&mut host, end, &self.public)?;
        hash_string(&mut self.transcript, host.get(..end).ok_or(Error::Limit)?)
    }

    fn exchange_message(&mut self, init: exchange::Init) -> Result<(), Error> {
        let client = self.payload_bytes(init.public)?;
        let client: [u8; 32] = client.try_into().map_err(|_| Error::Limit)?;
        let (public, shared) = K::answer(&mut self.random, &client)?;
        hash_string(&mut self.transcript, &client)?;
        hash_string(&mut self.transcript, &public)?;
        hash_secret(&mut self.transcript, &shared)?;
        let hash = self.transcript.clone().finish();
        let mut signature = [0; 64];
        let size = S::sign(&self.private, &mut self.random, &hash, &mut signature)?;
        if size != signature.len() {
            return Err(Error::Algorithm);
        }
        S::verify(&self.public, &hash, &signature)?;
        if !self.has_session {
            self.session = hash;
            self.has_session = true;
        }
        let mut source = [0; 256];
        let host_end = string(&mut source, 0, HOST)?;
        let host_end = string(&mut source, host_end, &self.public)?;
        let public_end = put(&mut source, host_end, &public)?;
        let sig_end = string(&mut source, public_end, HOST)?;
        let sig_end = string(&mut source, sig_end, &signature)?;
        let reply = exchange::Message::Reply(exchange::Reply {
            host_key: Span {
                start: 0,
                end: host_end,
            },
            public: Span {
                start: host_end,
                end: public_end,
            },
            signature: Span {
                start: public_end,
                end: sig_end,
            },
        });
        self.exchange_bytes = source;
        self.exchange_reply = Some(match reply {
            exchange::Message::Reply(reply) => reply,
            _ => return Err(Error::State),
        });
        self.reply = Reply::Exchange;
        let receive_iv = derive::<H>(&shared, &hash, b'A', &self.session)?;
        let send_iv = derive::<H>(&shared, &hash, b'B', &self.session)?;
        let receive_key = derive::<H>(&shared, &hash, b'C', &self.session)?;
        let send_key = derive::<H>(&shared, &hash, b'D', &self.session)?;
        self.receive_key
            .copy_from_slice(receive_key.get(..16).ok_or(Error::Limit)?);
        self.receive_iv
            .copy_from_slice(receive_iv.get(..12).ok_or(Error::Limit)?);
        self.send_iv
            .copy_from_slice(send_iv.get(..12).ok_or(Error::Limit)?);
        self.send_key
            .copy_from_slice(send_key.get(..16).ok_or(Error::Limit)?);
        Ok(())
    }

    fn channel_signal(&mut self, index: usize, signal: ChannelSignal) -> Result<(), Error> {
        let end = index.checked_add(1).ok_or(Error::Channel)?;
        let rows = self.channels.get_mut(index..end).ok_or(Error::Channel)?;
        if offer(rows, signal) {
            Ok(())
        } else {
            Err(Error::Window)
        }
    }

    fn pending_signal(&mut self, index: usize, signal: PendingSignal) -> Result<(), Error> {
        let end = index.checked_add(1).ok_or(Error::Limit)?;
        let rows = self.pending.get_mut(index..end).ok_or(Error::Limit)?;
        if offer(rows, signal) {
            Ok(())
        } else {
            Err(Error::Limit)
        }
    }

    /// A channel both sides know: not waiting for the application's or the
    /// peer's answer to its open.
    fn channel(&self, id: u32) -> Option<usize> {
        let mut found = None;
        for (i, slot) in self.channels.iter().enumerate() {
            if slot.open && slot.id == id && !slot.deciding && slot.local == Local::None {
                found = Some(i);
            }
        }
        found
    }

    /// A channel the peer opened that waits for the application's answer.
    fn proposed(&self, id: u32) -> Option<usize> {
        let mut found = None;
        for (i, slot) in self.channels.iter().enumerate() {
            if slot.open && slot.id == id && slot.deciding {
                found = Some(i);
            }
        }
        found
    }

    /// A channel this side opened that waits for the peer's answer.
    fn asked(&self, id: u32) -> Option<usize> {
        let mut found = None;
        for (i, slot) in self.channels.iter().enumerate() {
            if slot.open && slot.id == id && slot.local == Local::Sent {
                found = Some(i);
            }
        }
        found
    }

    /// Whether a channel the peer knows already uses this peer number.
    fn peer_used(&self, peer: u32) -> bool {
        let mut used = false;
        for slot in &self.channels {
            if slot.open && slot.local == Local::None && slot.peer == peer {
                used = true;
            }
        }
        used
    }

    /// A session whose x11-req was accepted and that is still open.
    fn x11(&self) -> Option<usize> {
        let mut found = None;
        for (i, slot) in self.channels.iter().enumerate() {
            if found.is_none()
                && slot.open
                && slot.session
                && !slot.deciding
                && slot.local == Local::None
                && !slot.sent_close
                && slot.x11 != X11Grant::Off
            {
                found = Some(i);
            }
        }
        found
    }

    /// A session that can still report its program's exit: open, not
    /// closing, and with no exit reported yet.
    fn exiting(&self, id: u32) -> Result<Option<usize>, Error> {
        let Some(index) = self.channel(id) else {
            return Ok(None);
        };
        let slot = self.channels.get(index).ok_or(Error::Channel)?;
        if !slot.session || slot.sent_close || slot.exited {
            Ok(None)
        } else {
            Ok(Some(index))
        }
    }

    /// Keeps an exit-signal's strings for sending. Strings that do not fit
    /// or that RFC 4254 section 6.10 does not allow close the channel.
    fn exit_signal(
        &mut self,
        index: usize,
        core_dumped: bool,
        signal: &[u8],
        message: &[u8],
        language: &[u8],
    ) -> Result<(), Error> {
        let fits = signal
            .len()
            .checked_add(message.len())
            .and_then(|length| length.checked_add(language.len()))
            .is_some_and(|length| length <= EXIT);
        if !fits {
            return self.reset(index);
        }
        let buffer = self.exits.get_mut(index).ok_or(Error::Channel)?;
        let at = put(buffer, 0, signal)?;
        let after = put(buffer, at, message)?;
        put(buffer, after, language)?;
        let value = exit_signal(core_dumped, signal.len(), message.len(), language.len())?;
        // The codec checks the fields before writing anything: a signal
        // name the RFC lists or name@domain, a UTF-8 message, and a
        // language tag.
        if <channel::ExitSignal as Layout>::emitter(&value, buffer).is_err() {
            return self.reset(index);
        }
        self.channel_signal(
            index,
            ChannelSignal::Exit(Exit::Signal {
                core_dumped,
                signal: signal.len(),
                message: message.len(),
                language: language.len(),
            }),
        )
    }

    fn vacant(&self) -> Option<usize> {
        let mut vacant = None;
        for (i, slot) in self.channels.iter().enumerate() {
            if !slot.open && vacant.is_none() {
                vacant = Some(i);
            }
        }
        vacant
    }

    fn listener(&self, address: &[u8], port: u16) -> Option<usize> {
        let mut found = None;
        for (i, entry) in self.listeners.iter().enumerate() {
            if entry.bound
                && entry.port == port
                && entry.address.get(..entry.length) == Some(address)
            {
                found = Some(i);
            }
        }
        found
    }

    /// Opens a channel toward the peer, or refuses it here when it is not
    /// allowed or has no room. The strings wait in the slot's send buffer.
    fn ask(
        &mut self,
        token: u64,
        allowed: bool,
        opening: Opening,
        address: &[u8],
        originator: &[u8],
    ) -> Result<bool, Error> {
        if !allowed || self.state != State::Connection {
            self.refused = Some((token, PROHIBITED));
            return Ok(false);
        }
        let length = address.len().checked_add(originator.len());
        let (Some(index), Ok(id), Some(length)) =
            (self.vacant(), u32::try_from(self.next_channel), length)
        else {
            self.refused = Some((token, RESOURCE));
            return Ok(false);
        };
        if length > BUFFER {
            self.refused = Some((token, RESOURCE));
            return Ok(false);
        }
        let (_, after) = name(self.next_channel).ok_or(Error::Limit)?;
        let buffer = self.sending.get_mut(index).ok_or(Error::Channel)?;
        let at = put(buffer, 0, address)?;
        put(buffer, at, originator)?;
        self.channel_signal(
            index,
            ChannelSignal::Ask {
                id,
                token,
                receive: self.window,
                local: Local::Queued {
                    opening,
                    address: address.len(),
                    originator: originator.len(),
                },
            },
        )?;
        self.next_channel = after;
        Ok(true)
    }

    /// Applies an answered tcpip-forward or cancel-tcpip-forward to the
    /// listener table. Some holds the reply's bound port, when it has one.
    fn forward(
        &mut self,
        slot: Pending,
        request: channel::GlobalRequest,
    ) -> Result<Option<Option<u16>>, Error> {
        if slot.answer != Some(true) {
            return Ok(None);
        }
        let (forward, cancel) = match request {
            channel::GlobalRequest::TcpIpForward(forward) => (forward, false),
            channel::GlobalRequest::CancelTcpIpForward(forward) => (forward, true),
            channel::GlobalRequest::Other { .. } => return Ok(None),
        };
        let start = slot
            .offset
            .checked_add(forward.address.start)
            .ok_or(Error::Limit)?;
        let end = slot
            .offset
            .checked_add(forward.address.end)
            .ok_or(Error::Limit)?;
        // TCP ports are 16 bits; a port-0 request binds the unprivileged
        // port the application chose (RFC 4254 section 7.1).
        let Ok(asked) = u16::try_from(forward.port) else {
            return Ok(None);
        };
        let port = if asked == 0 && !cancel {
            slot.port
        } else {
            asked
        };
        let mut free = None;
        for (i, entry) in self.listeners.iter().enumerate() {
            if !entry.bound && free.is_none() {
                free = Some(i);
            }
        }
        let address = self.questions.get(start..end).ok_or(Error::Limit)?;
        let existing = self.listener(address, port);
        let target = if cancel { existing } else { free };
        let Some(index) = target else {
            return Ok(None);
        };
        if !cancel
            && ((asked == 0 && port < UNPRIVILEGED)
                || address.len() > ADDRESS
                || existing.is_some())
        {
            return Ok(None);
        }
        let entry = self.listeners.get_mut(index).ok_or(Error::Limit)?;
        if cancel {
            *entry = Listener::EMPTY;
            return Ok(Some(None));
        }
        put(&mut entry.address, 0, address)?;
        entry.bound = true;
        entry.port = port;
        entry.length = address.len();
        Ok(Some(if asked == 0 { Some(port) } else { None }))
    }

    fn insert(&mut self, question: Question) -> Result<usize, Error> {
        let mut vacant = None;
        for (i, slot) in self.pending.iter().enumerate() {
            if vacant.is_none() && matches!(slot.question, Question::Empty) {
                vacant = Some(i);
            }
        }
        let index = vacant.ok_or(Error::Limit)?;
        let (id, after) = name(self.next_pending).ok_or(Error::Limit)?;
        let deadline = Time(self.now.0.checked_add(self.timeout).ok_or(Error::Limit)?);
        let payload = self.payload.of(&self.rx).ok_or(Error::Limit)?;
        let offset = self.question_used;
        let length = payload.len();
        let end = put(&mut self.questions, offset, payload)?;
        self.pending_signal(
            index,
            PendingSignal::Ask {
                question,
                id,
                deadline,
                length,
                offset,
            },
        )?;
        self.question_used = end;
        self.next_pending = after;
        Ok(index)
    }

    fn password(&mut self, user: Span, password: Option<Span>) -> Result<(), Error> {
        if let Some(password) = password {
            self.insert(Question::Password { user, password })?;
        } else {
            let index = self.insert(Question::Password {
                user: Span::EMPTY,
                password: Span::EMPTY,
            })?;
            self.pending_signal(index, PendingSignal::Reject)?;
        }
        Ok(())
    }

    fn reset(&mut self, index: usize) -> Result<(), Error> {
        let id = self.channels.get(index).ok_or(Error::Channel)?.id;
        self.channel_signal(index, ChannelSignal::Reset)?;
        self.cancel(id)?;
        Ok(())
    }

    fn remove_pending(&mut self, index: usize) -> Result<(), Error> {
        let slot = *self.pending.get(index).ok_or(Error::Limit)?;
        let end = slot.offset.checked_add(slot.length).ok_or(Error::Limit)?;
        let length = self
            .question_used
            .checked_sub(slot.offset)
            .ok_or(Error::Limit)?;
        shift(
            self.questions
                .get_mut(slot.offset..self.question_used)
                .ok_or(Error::Limit)?,
            slot.length,
            length,
        )?;
        each(
            &mut self.pending,
            PendingSignal::Shift {
                end,
                length: slot.length,
            },
        );
        self.question_used = self
            .question_used
            .checked_sub(slot.length)
            .ok_or(Error::Limit)?;
        self.pending_signal(index, PendingSignal::Release)?;
        Ok(())
    }

    fn cancel(&mut self, id: u32) -> Result<(), Error> {
        for index in 0..N {
            let slot = *self.pending.get(index).ok_or(Error::Limit)?;
            if let Question::Request { channel, .. } = slot.question
                && channel == id
            {
                self.remove_pending(index)?;
            }
        }
        Ok(())
    }

    fn connection_message(&mut self, message: channel::Message) -> Result<(), Error> {
        match message {
            channel::Message::ChannelOpen(open) => {
                if self.peer_used(open.head.sender) {
                    return Err(Error::Channel);
                }
                let session = matches!(open.request, channel::OpenKind::Session(_));
                let direct = matches!(open.request, channel::OpenKind::DirectTcpIp(_));
                if (session || direct)
                    && let Some(index) = self.vacant()
                    && open.head.max_packet > 0
                    && let Ok(id) = u32::try_from(self.next_channel)
                {
                    let (_, after) = name(self.next_channel).ok_or(Error::Limit)?;
                    let (peer, send, receive, packet) = (
                        open.head.sender,
                        open.head.window,
                        self.window,
                        open.head.max_packet,
                    );
                    let signal = if session {
                        ChannelSignal::Open {
                            id,
                            peer,
                            send,
                            receive,
                            packet,
                        }
                    } else {
                        ChannelSignal::Propose {
                            id,
                            peer,
                            send,
                            receive,
                            packet,
                        }
                    };
                    self.channel_signal(index, signal)?;
                    self.next_channel = after;
                    if direct {
                        let question = Question::Open {
                            channel: id,
                            request: open.request,
                        };
                        match self.insert(question) {
                            Ok(_) => {}
                            Err(Error::Limit) => {
                                self.channel_signal(index, ChannelSignal::Release)?;
                                self.reply = Reply::OpenFailure {
                                    peer,
                                    reason: RESOURCE,
                                };
                            }
                            Err(error) => return Err(error),
                        }
                    }
                } else {
                    let reason = match open.request {
                        channel::OpenKind::Session(_) | channel::OpenKind::DirectTcpIp(_) => {
                            RESOURCE
                        }
                        channel::OpenKind::Other { .. } => UNKNOWN,
                        _ => PROHIBITED,
                    };
                    self.reply = Reply::OpenFailure {
                        peer: open.head.sender,
                        reason,
                    };
                }
            }
            channel::Message::ChannelOpenConfirmation(value) => {
                let index = self.asked(value.recipient).ok_or(Error::Channel)?;
                if self.peer_used(value.sender) || value.max_packet == 0 {
                    return Err(Error::Channel);
                }
                self.channel_signal(
                    index,
                    ChannelSignal::Confirm {
                        peer: value.sender,
                        send: value.window,
                        packet: value.max_packet,
                    },
                )?;
            }
            channel::Message::ChannelOpenFailure(value) => {
                let index = self.asked(value.recipient).ok_or(Error::Channel)?;
                self.channel_signal(index, ChannelSignal::Refuse(value.reason))?;
            }
            channel::Message::WindowAdjust(adjust) => {
                let index = self.channel(adjust.recipient).ok_or(Error::Channel)?;
                self.channel_signal(index, ChannelSignal::Adjust(adjust.bytes))?;
            }
            channel::Message::Data(data) => self.data(data.recipient, data.data, None)?,
            channel::Message::ExtendedData(data) => {
                self.data(data.recipient, data.data, Some(data.kind))?
            }
            channel::Message::Eof(value) => {
                let index = self.channel(value.recipient).ok_or(Error::Channel)?;
                if self.channels.get(index).ok_or(Error::Channel)?.received_eof {
                    return Err(Error::Channel);
                }
                self.channel_signal(index, ChannelSignal::PeerEof)?;
            }
            channel::Message::Close(value) => {
                let index = self.channel(value.recipient).ok_or(Error::Channel)?;
                self.channel_signal(index, ChannelSignal::PeerClose)?;
                self.cancel(value.recipient)?;
            }
            channel::Message::ChannelRequest(value) => {
                let index = self.channel(value.recipient).ok_or(Error::Channel)?;
                let slot = *self.channels.get(index).ok_or(Error::Channel)?;
                if slot.sent_close {
                    return Ok(());
                }
                let starts = matches!(
                    value.request.request,
                    channel::SessionRequest::Shell(_)
                        | channel::SessionRequest::Exec(_)
                        | channel::SessionRequest::Subsystem(_)
                );
                let question = Question::Request {
                    channel: value.recipient,
                    request: value.request.request,
                    reply: value.request.head.want_reply.value != 0,
                    starts,
                };
                match self.insert(question) {
                    Ok(index) => {
                        // RFC 4254 section 6 defines its requests for
                        // session channels; other kinds refuse them.
                        if !slot.session {
                            self.pending_signal(index, PendingSignal::Reject)?;
                        } else if notice(value.request.request) {
                            self.pending_signal(index, PendingSignal::Notice)?;
                        } else if starts && slot.started {
                            self.pending_signal(index, PendingSignal::Reject)?;
                        }
                    }
                    Err(Error::Limit) => self.reset(index)?,
                    Err(error) => return Err(error),
                }
            }
            channel::Message::GlobalRequest(value) => {
                // A known request takes a decision slot. An unknown one, or
                // one with no room, owes a refusal that leaves after the
                // replies to older reply-wanted requests (RFC 4254 section 4).
                let reply = value.head.want_reply.value != 0;
                let known = match value.request {
                    channel::GlobalRequest::TcpIpForward(forward)
                    | channel::GlobalRequest::CancelTcpIpForward(forward) => {
                        forward.address.len() <= ADDRESS && u16::try_from(forward.port).is_ok()
                    }
                    channel::GlobalRequest::Other { .. } => false,
                };
                let mut inserted = None;
                if known {
                    let question = Question::Global {
                        request: value.request,
                        reply,
                    };
                    match self.insert(question) {
                        Ok(index) => inserted = Some(index),
                        Err(Error::Limit) => {}
                        Err(error) => return Err(error),
                    }
                }
                match inserted {
                    Some(index) if reply => {
                        let owed = self.refusals;
                        self.pending_signal(index, PendingSignal::Owe(owed))?;
                        self.refusals = 0;
                    }
                    Some(_) => {}
                    None if reply => {
                        self.refusals = self.refusals.checked_add(1).ok_or(Error::Limit)?;
                    }
                    None => {}
                }
            }
            _ => return Err(Error::State),
        }
        Ok(())
    }

    fn data(&mut self, id: u32, data: Span, extended: Option<u32>) -> Result<(), Error> {
        let index = self.channel(id).ok_or(Error::Channel)?;
        let slot = *self.channels.get(index).ok_or(Error::Channel)?;
        if slot.sent_close {
            return Ok(());
        }
        if slot.received_eof {
            return Err(Error::Channel);
        }
        let bytes = self.payload_bytes(data)?;
        let count = u32::try_from(bytes.len()).map_err(|_| Error::Limit)?;
        let receive = decrease(slot.receive, count, self.packet).ok_or(Error::Window)?;
        let end = slot.incoming.checked_add(bytes.len()).ok_or(Error::Limit)?;
        self.received
            .get_mut(index)
            .ok_or(Error::Channel)?
            .get_mut(slot.incoming..end)
            .ok_or(Error::Window)?
            .copy_from_slice(
                data.of(self.payload.of(&self.rx).ok_or(Error::Limit)?)
                    .ok_or(Error::Limit)?,
            );
        self.extended
            .get_mut(index)
            .ok_or(Error::Channel)?
            .get_mut(slot.incoming..end)
            .ok_or(Error::Window)?
            .fill(match extended {
                Some(kind) => kind,
                None => 0,
            });
        self.is_extended
            .get_mut(index)
            .ok_or(Error::Channel)?
            .get_mut(slot.incoming..end)
            .ok_or(Error::Window)?
            .fill(extended.is_some());
        self.channel_signal(index, ChannelSignal::Received { receive, end })?;
        Ok(())
    }

    fn command<B: AsRef<[u8]>>(&mut self, command: Command<B>) -> Result<(), Error> {
        match command {
            Command::Authenticate { pending, accepted }
            | Command::RequestResult { pending, accepted }
            | Command::GlobalResult {
                pending, accepted, ..
            } => {
                let kind = match command {
                    Command::Authenticate { .. } => Decision::Password,
                    Command::GlobalResult { .. } => Decision::Global,
                    _ => Decision::Channel,
                };
                let port = match command {
                    Command::GlobalResult { port, .. } => port,
                    _ => 0,
                };
                let mut found = None;
                for (i, slot) in self.pending.iter().enumerate() {
                    if slot.id == pending
                        && slot.reported
                        && slot.answer.is_none()
                        && slot.question.decision() == Some(kind)
                    {
                        found = Some(i);
                    }
                }
                let Some(index) = found else {
                    return Ok(());
                };
                self.pending_signal(index, PendingSignal::Answer { accepted, port })?;
            }
            Command::Forward {
                token,
                address,
                port,
                originator,
                originator_port,
            } => {
                let allowed = self.listener(address.as_ref(), port).is_some();
                self.ask(
                    token,
                    allowed,
                    Opening::Forwarded {
                        port,
                        originator_port,
                    },
                    address.as_ref(),
                    originator.as_ref(),
                )?;
            }
            Command::X11 {
                token,
                originator,
                originator_port,
            } => {
                let granted = self.x11();
                let opened = self.ask(
                    token,
                    granted.is_some(),
                    Opening::X11 { originator_port },
                    &[],
                    originator.as_ref(),
                )?;
                if opened && let Some(index) = granted {
                    self.channel_signal(index, ChannelSignal::X11Used)?;
                }
            }
            Command::Read { channel: id, more } => {
                if let Some(index) = self.channel(id) {
                    self.channel_signal(index, ChannelSignal::Read(more))?;
                }
            }
            Command::Data { channel: id, data } => {
                let Some(index) = self.channel(id) else {
                    return Ok(());
                };
                let slot = *self.channels.get(index).ok_or(Error::Channel)?;
                if slot.sent_close {
                    return Ok(());
                }
                let count = match u32::try_from(data.len()) {
                    Ok(count) if count <= slot.credit && !slot.sent_eof && !slot.exited => count,
                    _ => return self.reset(index),
                };
                let end = slot.outgoing.checked_add(data.len()).ok_or(Error::Limit)?;
                self.sending
                    .get_mut(index)
                    .ok_or(Error::Channel)?
                    .get_mut(slot.outgoing..end)
                    .ok_or(Error::Limit)?
                    .copy_from_slice(data.as_ref());
                self.channel_signal(index, ChannelSignal::Write { count, end })?;
            }
            Command::ExitStatus {
                channel: id,
                status,
            } => {
                if let Some(index) = self.exiting(id)? {
                    self.channel_signal(index, ChannelSignal::Exit(Exit::Status(status)))?;
                }
            }
            Command::ExitSignal {
                channel: id,
                signal,
                core_dumped,
                message,
                language,
            } => {
                if let Some(index) = self.exiting(id)? {
                    self.exit_signal(
                        index,
                        core_dumped,
                        signal.as_ref(),
                        message.as_ref(),
                        language.as_ref(),
                    )?;
                }
            }
            Command::Eof { channel: id } | Command::Close { channel: id } => {
                let close = matches!(command, Command::Close { .. });
                let Some(index) = self.channel(id) else {
                    return Ok(());
                };
                if self.channels.get(index).ok_or(Error::Channel)?.sent_close {
                    return Ok(());
                }
                self.channel_signal(index, ChannelSignal::Close(close))?;
                if close {
                    self.cancel(id)?;
                }
            }
            Command::Disconnect => {
                self.phase(Message::Disconnect)?;
                self.reply = Reply::Disconnect;
                self.pending = [Pending::EMPTY; N];
                self.question_used = 0;
                self.disconnected = true;
            }
        }
        Ok(())
    }

    fn expire(&mut self, index: usize) -> Result<bool, Error> {
        let slot = *self.pending.get(index).ok_or(Error::Limit)?;
        if !matches!(slot.question, Question::Empty)
            && slot.answer.is_none()
            && slot.deadline <= self.now
        {
            match slot.question {
                Question::Password { .. } => return Err(Error::Timeout),
                Question::Request { channel, .. } => {
                    if let Some(index) = self.channel(channel) {
                        self.reset(index)?;
                    }
                }
                // An unanswered open or global request is refused, in its
                // turn, like any other answer.
                Question::Open { .. } | Question::Global { .. } => {
                    self.pending_signal(index, PendingSignal::Reject)?;
                    return Ok(true);
                }
                Question::Empty => {}
            }
            if !matches!(
                self.pending.get(index).ok_or(Error::Limit)?.question,
                Question::Empty
            ) {
                self.remove_pending(index)?;
            }

            return Ok(true);
        }
        Ok(false)
    }
    fn clock(&mut self, now: Time) -> Result<bool, Error> {
        self.now = self.now.max(now);
        let mut result = Ok(false);
        for index in 0..N {
            if let Ok(did) = result {
                result = self.expire(index).map(|more| did || more);
            }
        }
        result
    }

    /// Sends one owed REQUEST_FAILURE when its turn has come: after the
    /// replies to every older reply-wanted global request. Global requests
    /// that get no reply hold nothing back.
    fn refuse(&mut self) -> Result<bool, Error> {
        let mut first = None;
        let mut oldest = u64::MAX;
        for (i, slot) in self.pending.iter().enumerate() {
            if slot.replied_global() && slot.id < oldest {
                first = Some(i);
                oldest = slot.id;
            }
        }
        match first {
            Some(index) => {
                if self.pending.get(index).ok_or(Error::Limit)?.before == 0 {
                    return Ok(false);
                }
                self.pending_signal(index, PendingSignal::Refused)?;
            }
            None => match self.refusals.checked_sub(1) {
                Some(left) => self.refusals = left,
                None => return Ok(false),
            },
        }
        self.encode::<channel::Message>(&channel::Message::RequestFailure([]), &[])?;
        Ok(true)
    }

    fn answer(&mut self) -> Result<bool, Error> {
        if self.refuse()? {
            return Ok(true);
        }
        let mut ready = None;
        for (i, slot) in self.pending.iter().enumerate() {
            if slot.answer.is_some() && slot.reported && slot.before == 0 {
                let owner = slot.question.owner();
                // One overruled bind at a time waits for the application.
                let mut blocked = owner == Owner::Global && self.overruled.is_some();
                for older in &self.pending {
                    blocked |= older.question.owner() == owner && older.id < slot.id;
                }
                if !blocked && ready.is_none() {
                    ready = Some(i);
                }
            }
        }
        let Some(index) = ready else {
            return Ok(false);
        };
        let slot = *self.pending.get(index).ok_or(Error::Limit)?;
        let accepted = slot.answer.ok_or(Error::State)?;
        match slot.question {
            Question::Password { .. } => {
                if accepted && self.state == State::Authentication {
                    self.encode::<auth::Message>(&auth::Message::Success([]), &[])?;
                    self.phase(Message::Authenticated)?;
                } else {
                    self.encode::<auth::Message>(
                        &auth::Message::Failure(auth::Failure {
                            methods: Span { start: 0, end: 8 },
                            partial: wire::Boolean { value: 0 },
                        }),
                        b"password",
                    )?;
                }
            }
            Question::Request {
                channel: id,
                request,
                reply,
                starts,
            } => {
                if let Some(index) = self.channel(id) {
                    let channel = *self.channels.get(index).ok_or(Error::Channel)?;
                    let accepted = accepted && (!starts || !channel.started);
                    if reply && !channel.sent_close {
                        let value = channel::Channel {
                            recipient: channel.peer,
                        };
                        let message = if accepted {
                            channel::Message::ChannelSuccess(value)
                        } else {
                            channel::Message::ChannelFailure(value)
                        };
                        self.encode::<channel::Message>(&message, &[])?;
                    }
                    if accepted && starts && !channel.sent_close {
                        self.channel_signal(index, ChannelSignal::Started)?;
                    }
                    if accepted
                        && !channel.sent_close
                        && let channel::SessionRequest::X11(x11) = request
                    {
                        let grant = if x11.single.value != 0 {
                            X11Grant::Single
                        } else {
                            X11Grant::Many
                        };
                        self.channel_signal(index, ChannelSignal::Grant(grant))?;
                    }
                }
            }
            Question::Open { channel: id, .. } => {
                if let Some(index) = self.proposed(id) {
                    if accepted {
                        self.channel_signal(index, ChannelSignal::Accept)?;
                    } else {
                        let peer = self.channels.get(index).ok_or(Error::Channel)?.peer;
                        self.encode::<channel::Message>(
                            &channel::Message::ChannelOpenFailure(channel::ChannelOpenFailure {
                                recipient: peer,
                                reason: PROHIBITED,
                                description: Span::EMPTY,
                                language: Span::EMPTY,
                            }),
                            &[],
                        )?;
                        self.channel_signal(index, ChannelSignal::Release)?;
                    }
                }
            }
            Question::Global { request, reply } => {
                let result = self.forward(slot, request)?;
                if accepted && result.is_none() {
                    self.overruled = Some(slot.id);
                }
                if reply {
                    // The bound port goes back only for a request for port 0.
                    let (message, port) = match result {
                        Some(Some(port)) => (
                            channel::Message::RequestSuccess(channel::Success {
                                data: Span { start: 0, end: 4 },
                            }),
                            u32::from(port).to_be_bytes(),
                        ),
                        Some(None) => (
                            channel::Message::RequestSuccess(channel::Success {
                                data: Span::EMPTY,
                            }),
                            [0; 4],
                        ),
                        None => (channel::Message::RequestFailure([]), [0; 4]),
                    };
                    self.encode::<channel::Message>(&message, &port)?;
                }
            }
            Question::Empty => return Err(Error::State),
        }
        self.remove_pending(index)?;
        Ok(true)
    }

    fn event(&mut self) -> Result<Option<Event>, Error> {
        if self.disconnected {
            self.disconnected = false;
            return Ok(Some(Event::Disconnected));
        }
        if self.state == State::Closed {
            return Ok(None);
        }
        if let Some(pending) = self.overruled.take() {
            return Ok(Some(Event::GlobalRefused { pending }));
        }
        if let Some((token, reason)) = self.refused.take() {
            return Ok(Some(Event::Refused { token, reason }));
        }
        let mut pending = None;
        let mut oldest = u64::MAX;
        for (i, slot) in self.pending.iter().enumerate() {
            if !matches!(slot.question, Question::Empty) && !slot.reported && slot.id < oldest {
                pending = Some(i);
                oldest = slot.id;
            }
        }
        if let Some(index) = pending {
            let slot = *self.pending.get(index).ok_or(Error::Limit)?;
            self.view_pending = Some(index);
            self.view_len = slot.length;
            self.pending_signal(index, PendingSignal::Report)?;
            return Ok(Some(match slot.question {
                Question::Password { user, password } => Event::Password {
                    pending: slot.id,
                    user,
                    password,
                },
                Question::Request {
                    channel, request, ..
                } => {
                    if notice(request) {
                        Event::Notice { channel, request }
                    } else {
                        Event::Request {
                            pending: slot.id,
                            channel,
                            request,
                        }
                    }
                }
                Question::Open { channel, request } => Event::Open {
                    pending: slot.id,
                    channel,
                    request,
                },
                Question::Global { request, .. } => Event::Global {
                    pending: slot.id,
                    request,
                },
                Question::Empty => return Err(Error::State),
            }));
        }
        match sweep::<Result<Event, Error>, _>(self, self.event_cursor) {
            Some((index, result)) => {
                self.event_cursor = advance(index, N);
                result.map(Some)
            }
            None => Ok(None),
        }
    }

    fn channel_event(&mut self, index: usize) -> Result<Option<Event>, Error> {
        let slot = *self.channels.get(index).ok_or(Error::Channel)?;
        if !slot.open {
            return Ok(None);
        }
        if let Local::Refused(reason) = slot.local {
            self.channel_signal(index, ChannelSignal::Release)?;
            let token = slot.token.ok_or(Error::State)?;
            return Ok(Some(Event::Refused { token, reason }));
        }
        if slot.deciding || slot.local != Local::None {
            return Ok(None);
        }
        if slot.opened {
            self.channel_signal(index, ChannelSignal::Opened)?;
            return Ok(Some(match slot.token {
                Some(token) => Event::Confirmed {
                    token,
                    channel: slot.id,
                },
                None => Event::Opened { channel: slot.id },
            }));
        }
        if !slot.sent_eof && !slot.sent_close && !slot.exited {
            let more = grant(
                slot.send,
                u32::try_from(slot.outgoing).map_err(|_| Error::Limit)?,
                slot.credit,
                u32::try_from(BUFFER).map_err(|_| Error::Limit)?,
            )
            .ok_or(Error::Window)?;
            if more != 0 {
                self.channel_signal(index, ChannelSignal::Writable(more))?;
                return Ok(Some(Event::Writable {
                    channel: slot.id,
                    more: usize::try_from(more).map_err(|_| Error::Limit)?,
                }));
            }
        }
        if slot.incoming != 0 && slot.read != 0 {
            let kinds = self.extended.get(index).ok_or(Error::Channel)?;
            let flags = self.is_extended.get(index).ok_or(Error::Channel)?;
            let kind = *kinds.first().ok_or(Error::Limit)?;
            let flag = *flags.first().ok_or(Error::Limit)?;
            let extended = if flag { Some(kind) } else { None };
            let limit = slot.incoming.min(slot.read);
            let mut count = 0usize;
            while count < limit
                && flags.get(count) == Some(&flag)
                && (!flag || kinds.get(count) == Some(&kind))
            {
                count = count.checked_add(1).ok_or(Error::Limit)?;
            }
            self.view_pending = None;
            self.view_len = put(
                &mut self.view,
                0,
                self.received
                    .get(index)
                    .ok_or(Error::Channel)?
                    .get(..count)
                    .ok_or(Error::Limit)?,
            )?;
            shift(
                self.received.get_mut(index).ok_or(Error::Channel)?,
                count,
                slot.incoming,
            )?;
            shift(
                self.extended.get_mut(index).ok_or(Error::Channel)?,
                count,
                slot.incoming,
            )?;
            shift(
                self.is_extended.get_mut(index).ok_or(Error::Channel)?,
                count,
                slot.incoming,
            )?;
            self.channel_signal(index, ChannelSignal::Delivered(count))?;
            return Ok(Some(Event::Data {
                channel: slot.id,
                data: Span {
                    start: 0,
                    end: count,
                },
                extended,
            }));
        }
        if slot.incoming == 0 && slot.eof {
            self.channel_signal(index, ChannelSignal::Eof)?;
            return Ok(Some(Event::Eof { channel: slot.id }));
        }
        if slot.incoming == 0 && !slot.eof && slot.closed && !slot.emit_close && !slot.confirm {
            self.channel_signal(index, ChannelSignal::Release)?;
            return Ok(Some(Event::Closed { channel: slot.id }));
        }
        Ok(None)
    }
}

/// The exit-signal fields over strings kept one after another.
fn exit_signal(
    core_dumped: bool,
    signal: usize,
    message: usize,
    language: usize,
) -> Result<channel::ExitSignal, Error> {
    let after = signal.checked_add(message).ok_or(Error::Limit)?;
    let end = after.checked_add(language).ok_or(Error::Limit)?;
    Ok(channel::ExitSignal {
        signal: Span {
            start: 0,
            end: signal,
        },
        core_dumped: wire::Boolean {
            value: u8::from(core_dumped),
        },
        message: Span {
            start: signal,
            end: after,
        },
        language: Span { start: after, end },
    })
}

/// Requests that take no decision and get no reply.
fn notice(request: channel::SessionRequest) -> bool {
    matches!(
        request,
        channel::SessionRequest::WindowChange(_)
            | channel::SessionRequest::XonXoff(_)
            | channel::SessionRequest::Signal(_)
            | channel::SessionRequest::ExitStatus(_)
            | channel::SessionRequest::ExitSignal(_)
    )
}

fn advance(index: usize, length: usize) -> usize {
    match index.checked_add(1) {
        Some(next) if next < length => next,
        _ => 0,
    }
}

fn shift<T: Copy>(buffer: &mut [T], count: usize, length: usize) -> Result<(), Error> {
    if count > length || length > buffer.len() {
        return Err(Error::Limit);
    }
    for from in count..length {
        let byte = *buffer.get(from).ok_or(Error::Limit)?;
        let to = from.checked_sub(count).ok_or(Error::Limit)?;
        *buffer.get_mut(to).ok_or(Error::Limit)? = byte;
    }
    Ok(())
}

impl Due for Pending {
    fn due(&self) -> Option<Time> {
        if !matches!(self.question, Question::Empty) && self.answer.is_none() {
            Some(self.deadline)
        } else {
            None
        }
    }
}
impl<K, S, H, A, R, const N: usize> Timed for Server<K, S, H, A, R, N>
where
    K: KeyExchange<Answer = [u8; 32], Shared = [u8; 32]>,
    S: Sign,
    H: Hash<Out = [u8; 32]>,
    A: Aead,
    R: Random,
{
    fn tick(&mut self, now: Time) -> bool {
        match self.clock(now) {
            Ok(did) => did,
            Err(error) => {
                self.fail(error);
                true
            }
        }
    }
    fn wake(&self) -> Option<Time> {
        earliest(&self.pending)
    }
}
impl<K, S, H, A, R, const N: usize> Takes<u8> for Server<K, S, H, A, R, N>
where
    K: KeyExchange<Answer = [u8; 32], Shared = [u8; 32]>,
    S: Sign,
    H: Hash<Out = [u8; 32]>,
    A: Aead,
    R: Random,
{
    fn room(&self) -> bool {
        self.state != State::Closed && self.reply == Reply::None
    }
    fn take(&mut self, _now: Time, byte: u8) {
        if let Err(error) = self.byte(byte) {
            self.fail(error);
        }
    }
}
impl<K, S, H, A, R, const N: usize> SM<u8> for Server<K, S, H, A, R, N>
where
    K: KeyExchange<Answer = [u8; 32], Shared = [u8; 32]>,
    S: Sign,
    H: Hash<Out = [u8; 32]>,
    A: Aead,
    R: Random,
{
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}
impl<B: AsRef<[u8]>, K, S, H, A, R, const N: usize> Takes<Command<B>> for Server<K, S, H, A, R, N>
where
    K: KeyExchange<Answer = [u8; 32], Shared = [u8; 32]>,
    S: Sign,
    H: Hash<Out = [u8; 32]>,
    A: Aead,
    R: Random,
{
    fn room(&self) -> bool {
        // A refusal made here waits for the application to take it.
        self.refused.is_none()
    }
    fn take(&mut self, _now: Time, command: Command<B>) {
        if self.state != State::Closed
            && let Err(error) = self.command(command)
        {
            self.fail(error);
        }
    }
}
impl<B: AsRef<[u8]>, K, S, H, A, R, const N: usize> SM<Command<B>> for Server<K, S, H, A, R, N>
where
    K: KeyExchange<Answer = [u8; 32], Shared = [u8; 32]>,
    S: Sign,
    H: Hash<Out = [u8; 32]>,
    A: Aead,
    R: Random,
{
    fn step<I: Source<Command<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}

impl<K, S, H, A, R, const N: usize> Source<u8> for Server<K, S, H, A, R, N>
where
    K: KeyExchange<Answer = [u8; 32], Shared = [u8; 32]>,
    S: Sign,
    H: Hash<Out = [u8; 32]>,
    A: Aead,
    R: Random,
{
    fn ready(&self) -> &[u8] {
        match self.tx.get(self.sent..self.written) {
            Some(bytes) => bytes,
            None => &[],
        }
    }

    fn skip(&mut self, count: usize) {
        self.sent = self
            .sent
            .saturating_add(count.min(self.written.saturating_sub(self.sent)));
    }

    fn next(&mut self) -> Option<u8> {
        if self.sent == self.written {
            self.sent = 0;
            self.written = 0;
            match self.output() {
                Ok(true) => {}
                Ok(false) => return None,
                Err(error) => {
                    self.fail(error);
                    return None;
                }
            }
        }
        let byte = self.tx.get(self.sent).copied()?;
        self.sent = self.sent.checked_add(1)?;
        Some(byte)
    }
}

impl<K, S, H, A, R, const N: usize> Source<Result<Event, Error>> for Server<K, S, H, A, R, N>
where
    K: KeyExchange<Answer = [u8; 32], Shared = [u8; 32]>,
    S: Sign,
    H: Hash<Out = [u8; 32]>,
    A: Aead,
    R: Random,
{
    fn next(&mut self) -> Option<Result<Event, Error>> {
        if let Some(error) = self.error.take() {
            return Some(Err(error));
        }
        match self.event() {
            Ok(event) => event.map(Ok),
            Err(error) => {
                self.fail(error);
                self.error.take().map(Err)
            }
        }
    }
}

impl<K, S, H, A, R, const N: usize> Gives<Result<Event, Error>> for Server<K, S, H, A, R, N>
where
    K: KeyExchange<Answer = [u8; 32], Shared = [u8; 32]>,
    S: Sign,
    H: Hash<Out = [u8; 32]>,
    A: Aead,
    R: Random,
{
    fn rows(&self) -> usize {
        N
    }
    fn give(&mut self, index: usize) -> Option<Result<Event, Error>> {
        match self.channel_event(index) {
            Ok(event) => event.map(Ok),
            Err(error) => Some(Err(error)),
        }
    }
}

impl<K, S, H, A, R, const N: usize> Gives<Result<(), Error>> for Server<K, S, H, A, R, N>
where
    K: KeyExchange<Answer = [u8; 32], Shared = [u8; 32]>,
    S: Sign,
    H: Hash<Out = [u8; 32]>,
    A: Aead,
    R: Random,
{
    fn rows(&self) -> usize {
        N
    }
    fn give(&mut self, index: usize) -> Option<Result<(), Error>> {
        match self.channel_output(index) {
            Ok(true) => Some(Ok(())),
            Ok(false) => None,
            Err(error) => Some(Err(error)),
        }
    }
}

#[cfg(test)]
mod tests;
