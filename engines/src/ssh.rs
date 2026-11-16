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
use front::{emit, read};
use front::{put, string};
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
pub enum Command<B> {
    Authenticate { pending: u64, accepted: bool },
    RequestResult { pending: u64, accepted: bool },
    Read { channel: u32, more: usize },
    Data { channel: u32, data: Piece<B> },
    Eof { channel: u32 },
    Close { channel: u32 },
    Disconnect,
}

enum Protection<A> {
    Clear,
    Encrypted { cipher: A, iv: [u8; 12] },
}

#[derive(Clone, Copy)]
struct Channel {
    open: bool,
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
}
impl Channel {
    const EMPTY: Self = Self {
        open: false,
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
                    ..Self::EMPTY
                };
            }
            ChannelSignal::Reset => {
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
}
#[derive(Clone, Copy)]
struct Pending {
    question: Question,
    id: u64,
    deadline: Time,
    reported: bool,
    answer: Option<bool>,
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
        length: 0,
        offset: 0,
    };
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
    Answer(bool),
    Reject,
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
                    length,
                    offset,
                };
            }
            PendingSignal::Report => self.reported = true,
            PendingSignal::Answer(accepted) => self.answer = Some(accepted),
            PendingSignal::Reject => {
                self.reported = true;
                self.answer = Some(false);
            }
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
    GlobalFailure,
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
    pending: [Pending; N],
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
fn limit<T>(_: T) -> Error {
    Error::Limit
}

fn hash_string<H: Hash>(hash: &mut H, bytes: &[u8]) -> Result<(), Error> {
    let length = u32::try_from(bytes.len()).map_err(limit)?;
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
    hash.update(&u32::try_from(length).map_err(limit)?.to_be_bytes());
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
    let counter = u64::from_be_bytes(iv.get(4..).ok_or(Error::Limit)?.try_into().map_err(limit)?);
    let counter = counter.checked_add(1).ok_or(Error::Limit)?;
    iv.get_mut(4..)
        .ok_or(Error::Limit)?
        .copy_from_slice(&counter.to_be_bytes());
    Ok(())
}

fn contains_algorithm(list: &[u8], name: &[u8]) -> bool {
    let mut found = false;
    for item in list.split(comma) {
        found |= item == name;
    }
    found
}

fn comma(byte: &u8) -> bool {
    *byte == b','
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
            pending: [Pending::EMPTY; N],
            questions: [0; WIRE],
            question_used: 0,
            next_channel: 0,
            next_pending: 0,
            timeout,
            now: Time(0),
            wire_cursor: 0,
            event_cursor: 0,
            window: window.min(u32::try_from(RECEIVE).map_err(limit)?),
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
        let next = transition(self.state, message).ok_or(Error::State)?;
        self.state = if message == Message::NewKeys {
            self.resume
        } else {
            next
        };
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
        let guessed = value
            .kex_algorithms
            .of(payload)
            .ok_or(Error::Limit)?
            .split(comma)
            .next()
            == Some(KEX)
            && value
                .server_host_key_algorithms
                .of(payload)
                .ok_or(Error::Limit)?
                .split(comma)
                .next()
                == Some(HOST);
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
        let client: [u8; 32] = client.try_into().map_err(limit)?;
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

    fn channel(&self, id: u32) -> Option<usize> {
        let mut found = None;
        for (i, slot) in self.channels.iter().copied().enumerate() {
            if slot.open && slot.id == id {
                found = Some(i);
            }
        }
        found
    }

    fn insert(&mut self, question: Question) -> Result<usize, Error> {
        let mut vacant = None;
        for (i, slot) in self.pending.iter().copied().enumerate() {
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
                let mut vacant = None;
                let mut duplicate = false;
                for (i, slot) in self.channels.iter().copied().enumerate() {
                    if slot.open && slot.peer == open.head.sender {
                        duplicate = true;
                    }
                    if !slot.open && vacant.is_none() {
                        vacant = Some(i);
                    }
                }
                if duplicate {
                    return Err(Error::Channel);
                }
                if let (channel::OpenKind::Session(_), Some(index)) = (open.request, vacant)
                    && open.head.max_packet > 0
                    && let Ok(id) = u32::try_from(self.next_channel)
                {
                    let (_, after) = name(self.next_channel).ok_or(Error::Limit)?;
                    self.channel_signal(
                        index,
                        ChannelSignal::Open {
                            id,
                            peer: open.head.sender,
                            send: open.head.window,
                            receive: self.window,
                            packet: open.head.max_packet,
                        },
                    )?;
                    self.next_channel = after;
                } else {
                    let reason = if matches!(open.request, channel::OpenKind::Session(_)) {
                        4
                    } else {
                        3
                    };
                    self.reply = Reply::OpenFailure {
                        peer: open.head.sender,
                        reason,
                    };
                }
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
                if matches!(
                    value.request.request,
                    channel::SessionRequest::ExitStatus(_) | channel::SessionRequest::ExitSignal(_)
                ) {
                    return Err(Error::State);
                }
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
                        if starts && slot.started {
                            self.pending_signal(index, PendingSignal::Reject)?;
                        }
                    }
                    Err(Error::Limit) => self.reset(index)?,
                    Err(error) => return Err(error),
                }
            }
            channel::Message::GlobalRequest(value) => {
                if value.head.want_reply.value != 0 {
                    self.reply = Reply::GlobalFailure;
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
        let count = u32::try_from(bytes.len()).map_err(limit)?;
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
            | Command::RequestResult { pending, accepted } => {
                let password = matches!(command, Command::Authenticate { .. });
                let mut found = None;
                for (i, slot) in self.pending.iter().copied().enumerate() {
                    if slot.id == pending
                        && slot.reported
                        && slot.answer.is_none()
                        && matches!(
                            (password, slot.question),
                            (true, Question::Password { .. }) | (false, Question::Request { .. })
                        )
                    {
                        found = Some(i);
                    }
                }
                let Some(index) = found else {
                    return Ok(());
                };
                self.pending_signal(index, PendingSignal::Answer(accepted))?;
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
                    Ok(count) if count <= slot.credit && !slot.sent_eof => count,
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

    fn answer(&mut self) -> Result<bool, Error> {
        let mut ready = None;
        for (i, slot) in self.pending.iter().copied().enumerate() {
            if slot.answer.is_some() {
                let mut blocked = false;
                for older in self.pending.iter().copied() {
                    let same = match (slot.question, older.question) {
                        (Question::Password { .. }, Question::Password { .. }) => true,
                        (
                            Question::Request { channel: a, .. },
                            Question::Request { channel: b, .. },
                        ) => a == b,
                        _ => false,
                    };
                    blocked |= same && older.id < slot.id;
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
                reply,
                starts,
                ..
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
        let mut pending = None;
        let mut oldest = u64::MAX;
        for (i, slot) in self.pending.iter().copied().enumerate() {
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
                } => Event::Request {
                    pending: slot.id,
                    channel,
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
        if slot.opened {
            self.channel_signal(index, ChannelSignal::Opened)?;
            return Ok(Some(Event::Opened { channel: slot.id }));
        }
        if !slot.sent_eof && !slot.sent_close {
            let more = grant(
                slot.send,
                u32::try_from(slot.outgoing).map_err(limit)?,
                slot.credit,
                u32::try_from(BUFFER).map_err(limit)?,
            )
            .ok_or(Error::Window)?;
            if more != 0 {
                self.channel_signal(index, ChannelSignal::Writable(more))?;
                return Ok(Some(Event::Writable {
                    channel: slot.id,
                    more: usize::try_from(more).map_err(limit)?,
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
        true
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
