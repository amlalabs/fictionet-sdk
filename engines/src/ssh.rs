//! A bounded SSH server. RFC 4253, RFC 4252 and RFC 4254 define its ordering.
//! The supported suite is Curve25519 with SHA-256, Ed25519 and AES-128-GCM.
//! The type parameters supply those algorithms and randomness.
//!
//! Wire input stays in a `Piece`. Output bytes are pulled without allocating.
//! Event spans refer to `bytes` until the application answers the event with
//! a command. That answer releases the receive buffer; pulling an event does
//! not release it. A server owns one transport and its bounded channel table.

mod state;

pub use state::State;

use core::marker::PhantomData;
use fictionet_codec::layout::Layout;
use fictionet_codec::parse::Span;
use fictionet_codec::{Emit, Parse};
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_crypto::{Aead, Hash, KeyExchange, Random, Sign};
use fictionet_protocols::ssh::{self as wire, authentication as auth, exchange};
use fictionet_protocols::ssh_connection as channel;
use state::{Message, decrease, increase, transition};

const IDENTIFICATION: &[u8] = b"SSH-2.0-fictionet";
const KEX: &[u8] = b"curve25519-sha256";
const HOST: &[u8] = b"ssh-ed25519";
const CIPHER: &[u8] = b"aes128-gcm@openssh.com";
const MAC: &[u8] = b"hmac-sha2-256";
const WIRE: usize = wire::MAX_PACKET + 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Protocol(wire::Error),
    Crypto(fictionet_crypto::Error),
    State,
    Limit,
    Algorithm,
    Window,
    Channel,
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

/// Event spans count from the start of the current transport payload.
#[derive(Clone, Copy, Debug)]
pub enum Event {
    Password {
        user: Span,
        password: Span,
    },
    Opened {
        channel: u32,
    },
    Data {
        channel: u32,
        data: Span,
        extended: Option<u32>,
    },
    Request {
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

/// Authenticate and RequestResult answer their corresponding events.
/// Release acknowledges other channel events, returning consumed data credit.
/// Data must fit the channel's current send_capacity. Invalid commands
/// terminate the transport and produce an error event.
pub enum Command<B> {
    Authenticate(bool),
    RequestResult(bool),
    Release,
    Data { channel: u32, data: Piece<B> },
    Eof { channel: u32 },
    Close { channel: u32 },
    Disconnect,
}

enum Input<B> {
    Empty,
    Bytes(Piece<B>),
}

enum Protection<A> {
    Clear,
    Encrypted { cipher: A, iv: [u8; 12] },
}

#[derive(Clone, Copy)]
struct Channel {
    open: bool,
    peer: u32,
    send: u32,
    receive: u32,
    packet: u32,
    sent_eof: bool,
    received_eof: bool,
    sent_close: bool,
    started: bool,
}

impl Channel {
    const EMPTY: Self = Self {
        open: false,
        peer: 0,
        send: 0,
        receive: 0,
        packet: 0,
        sent_eof: false,
        received_eof: false,
        sent_close: false,
        started: false,
    };
}

#[derive(Clone, Copy)]
enum Answer {
    None,
    Password,
    Data {
        channel: u32,
        bytes: u32,
    },
    Request {
        channel: u32,
        reply: bool,
        starts: bool,
    },
    Release,
}

/// All storage has a fixed bound. No timer is needed to make progress;
/// the world may disconnect a transport according to its own policy.
pub struct Server<B, K: KeyExchange, S: Sign, H: Hash, A, R, const CHANNELS: usize> {
    state: State,
    resume: State,
    input: Input<B>,
    rx: [u8; WIRE],
    used: usize,
    needed: usize,
    payload: Span,
    lines: wire::Lines,
    tx: [u8; WIRE],
    sent: usize,
    written: usize,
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
    channels: [Channel; CHANNELS],
    window: u32,
    packet: u32,
    sequence: u32,
    event: Option<Result<Event, Error>>,
    answer: Answer,
    algorithms_type: PhantomData<(K, S)>,
}

fn read<'wire, L: Layout<'wire, Error = wire::Error>>(bytes: &[u8]) -> Result<L::Value, Error> {
    let mut parser = L::parser();
    let mut piece = Piece::new(bytes);
    parser.step(Time(0), &mut piece);
    parser.end().map_err(Into::<wire::Error>::into)?;
    let found = parser
        .next()
        .ok_or(Error::Limit)?
        .map_err(Into::<wire::Error>::into)?;
    if !piece.is_empty() {
        Err(Error::State)
    } else {
        Ok(found.found())
    }
}

fn emit<'wire, L: Layout<'wire, Error = wire::Error>>(
    out: &mut [u8],
    value: &L::Value,
    bytes: &'wire [u8],
) -> Result<usize, Error> {
    let mut emitter = L::emitter(value, bytes)?;
    let (used, done) = emitter.emit(out);
    if done { Ok(used) } else { Err(Error::Limit) }
}

fn put(out: &mut [u8], at: usize, bytes: &[u8]) -> Result<usize, Error> {
    let end = at.checked_add(bytes.len()).ok_or(Error::Limit)?;
    out.get_mut(at..end)
        .ok_or(Error::Limit)?
        .copy_from_slice(bytes);
    Ok(end)
}

fn string(out: &mut [u8], at: usize, bytes: &[u8]) -> Result<usize, Error> {
    let length = u32::try_from(bytes.len()).map_err(|_| Error::Limit)?;
    let at = put(out, at, &length.to_be_bytes())?;
    put(out, at, bytes)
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
    let positive = bytes.first().is_some_and(|byte| byte & 0x80 != 0);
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

impl<B, K, S, H, A, R, const N: usize> Server<B, K, S, H, A, R, N>
where
    B: AsRef<[u8]>,
    K: KeyExchange<Answer = [u8; 32], Shared = [u8; 32]>,
    S: Sign,
    H: Hash<Out = [u8; 32]>,
    A: Aead,
    R: Random,
{
    pub fn new(
        random: R,
        private: S::Private,
        public: [u8; 32],
        window: u32,
        packet: u32,
    ) -> Result<Self, Error> {
        if A::KEY != 16 || H::LEN != 32 || packet == 0 || packet > 32755 {
            return Err(Error::Limit);
        }
        let mut tx = [0; WIRE];
        let written = put(&mut tx, 0, IDENTIFICATION)?;
        let written = put(&mut tx, written, b"\r\n")?;
        Ok(Self {
            state: State::Version,
            resume: State::Service,
            input: Input::Empty,
            rx: [0; WIRE],
            used: 0,
            needed: 4,
            payload: Span::EMPTY,
            lines: wire::Lines::new(),
            tx,
            sent: 0,
            written,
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
            window,
            packet,
            sequence: 0,
            event: None,
            answer: Answer::None,
            algorithms_type: PhantomData,
        })
    }

    pub fn state(&self) -> State {
        self.state
    }

    pub fn send_capacity(&self, id: u32) -> Result<u32, Error> {
        if self.state != State::Connection {
            return Err(Error::State);
        }
        let channel = self.channels.get(self.channel(id)?).ok_or(Error::Channel)?;
        if channel.sent_eof || channel.sent_close {
            Ok(0)
        } else {
            Ok(channel.send.min(channel.packet).min(32759))
        }
    }

    /// Valid only until the pending event has been answered.
    pub fn bytes(&self, span: Span) -> Result<&[u8], Error> {
        let payload = self.payload.of(&self.rx).ok_or(Error::Limit)?;
        span.of(payload).ok_or(Error::Limit)
    }

    fn fail(&mut self, error: Error) {
        self.state = State::Closed;
        self.input = Input::Empty;
        self.written = 0;
        self.sent = 0;
        self.event = Some(Err(error));
        self.answer = Answer::None;
    }

    fn queue<'wire, L: Layout<'wire, Error = wire::Error>>(
        &mut self,
        value: &L::Value,
        bytes: &'wire [u8],
    ) -> Result<(), Error> {
        let base = self.written;
        let payload_at = base.checked_add(5).ok_or(Error::Limit)?;
        let size = emit::<L>(
            self.tx.get_mut(payload_at..).ok_or(Error::Limit)?,
            value,
            bytes,
        )?;
        if size == 0 || size > wire::MAX_PAYLOAD {
            return Err(Error::Limit);
        }
        let encrypted = matches!(self.outgoing, Protection::Encrypted { .. });
        let block = if encrypted { 16usize } else { 8usize };
        let overhead = if encrypted { 1usize } else { 5usize };
        let content = size.checked_add(overhead).ok_or(Error::Limit)?;
        let mut padding = block.checked_sub(content % block).ok_or(Error::Limit)?;
        if padding < 4 {
            padding = padding.checked_add(block).ok_or(Error::Limit)?;
        }
        let length = size
            .checked_add(padding)
            .and_then(|n| n.checked_add(1))
            .ok_or(Error::Limit)?;
        let end = base
            .checked_add(4)
            .and_then(|n| n.checked_add(length))
            .ok_or(Error::Limit)?;
        let pad_at = payload_at.checked_add(size).ok_or(Error::Limit)?;
        self.random
            .fill(self.tx.get_mut(pad_at..end).ok_or(Error::Limit)?);
        put(
            &mut self.tx,
            base,
            &u32::try_from(length)
                .map_err(|_| Error::Limit)?
                .to_be_bytes(),
        )?;
        *self
            .tx
            .get_mut(base.checked_add(4).ok_or(Error::Limit)?)
            .ok_or(Error::Limit)? = u8::try_from(padding).map_err(|_| Error::Limit)?;
        match &mut self.outgoing {
            Protection::Clear => self.written = end,
            Protection::Encrypted { cipher, iv } => {
                let body_at = base.checked_add(4).ok_or(Error::Limit)?;
                let aad: [u8; 4] = self
                    .tx
                    .get(base..body_at)
                    .ok_or(Error::Limit)?
                    .try_into()
                    .map_err(|_| Error::Limit)?;
                let mut tag = [0; 16];
                cipher.seal(
                    iv,
                    &aad,
                    self.tx.get_mut(body_at..end).ok_or(Error::Limit)?,
                    &mut tag,
                )?;
                self.written = put(&mut self.tx, end, &tag)?;
                next_iv(iv)?;
            }
        }
        Ok(())
    }

    fn offer(&mut self) -> Result<(), Error> {
        let mut cookie = [0; 16];
        self.random.fill(&mut cookie);
        let mut source = [0; 256];
        let mut used = 0usize;
        let mut spans = [Span::EMPTY; 10];
        let mut result = Ok(());
        let names: [&[u8]; 10] = [
            KEX, HOST, CIPHER, CIPHER, MAC, MAC, b"none", b"none", b"", b"",
        ];
        for (slot, name) in spans.iter_mut().zip(names) {
            let start = used;
            if result.is_ok() {
                match put(&mut source, used, name) {
                    Ok(end) => {
                        used = end;
                        *slot = Span { start, end };
                    }
                    Err(error) => result = Err(error),
                }
            }
        }
        result?;
        let [
            kex_algorithms,
            server_host_key_algorithms,
            encryption_client_to_server,
            encryption_server_to_client,
            mac_client_to_server,
            mac_server_to_client,
            compression_client_to_server,
            compression_server_to_client,
            languages_client_to_server,
            languages_server_to_client,
        ] = spans;
        let value = wire::Message::KexInit(wire::KexInit {
            cookie,
            kex_algorithms,
            server_host_key_algorithms,
            encryption_client_to_server,
            encryption_server_to_client,
            mac_client_to_server,
            mac_server_to_client,
            compression_client_to_server,
            compression_server_to_client,
            languages_client_to_server,
            languages_server_to_client,
            first_kex_packet_follows: wire::Boolean { value: 0 },
            reserved: 0,
        });
        self.algorithms_len = emit::<wire::Message>(&mut self.algorithms, &value, &source)?;
        self.queue::<wire::Message>(&value, &source)
    }

    fn version(&mut self, byte: u8) -> Result<(), Error> {
        self.lines.step(Time(0), &mut Piece::new([byte]));
        if let Some(line) = self.lines.next() {
            match line?.found() {
                wire::Line::Version(id) => {
                    let bytes = self.rx.get(..self.used).ok_or(Error::Limit)?;
                    if id.protocol.of(bytes) != Some(&b"2.0"[..]) {
                        return Err(Error::State);
                    }
                    let text = bytes
                        .strip_suffix(b"\r\n")
                        .or_else(|| bytes.strip_suffix(b"\n"))
                        .ok_or(Error::State)?;
                    self.client_len = put(&mut self.client, 0, text)?;
                    self.state = transition(self.state, Message::Version).ok_or(Error::State)?;
                    self.offer()?;
                    self.used = 0;
                }
                wire::Line::Banner(_) => return Err(Error::State),
            }
        }
        Ok(())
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
        let mut agreed = true;
        for (span, name) in supported {
            agreed &= span
                .of(payload)
                .is_some_and(|list| list.split(|byte| *byte == b',').any(|item| item == name));
        }
        if !agreed {
            return Err(Error::Algorithm);
        }
        let guessed = value
            .kex_algorithms
            .of(payload)
            .and_then(|list| list.split(|byte| *byte == b',').next())
            == Some(KEX)
            && value
                .server_host_key_algorithms
                .of(payload)
                .and_then(|list| list.split(|byte| *byte == b',').next())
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

    fn exchange(&mut self) -> Result<(), Error> {
        let value = read::<exchange::Message>(self.payload.of(&self.rx).ok_or(Error::Limit)?)?;
        let exchange::Message::Init(init) = value else {
            return Err(Error::State);
        };
        let client = self.bytes(init.public)?;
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
        self.queue::<exchange::Message>(&reply, &source)?;
        self.queue::<wire::Message>(&wire::Message::NewKeys([]), &[])?;
        let receive_iv = derive::<H>(&shared, &hash, b'A', &self.session)?;
        let send_iv = derive::<H>(&shared, &hash, b'B', &self.session)?;
        let receive_key = derive::<H>(&shared, &hash, b'C', &self.session)?;
        let send_key = derive::<H>(&shared, &hash, b'D', &self.session)?;
        self.receive_key
            .copy_from_slice(receive_key.get(..16).ok_or(Error::Limit)?);
        self.receive_iv
            .copy_from_slice(receive_iv.get(..12).ok_or(Error::Limit)?);
        let mut iv = [0; 12];
        iv.copy_from_slice(send_iv.get(..12).ok_or(Error::Limit)?);
        self.outgoing = Protection::Encrypted {
            cipher: A::new(send_key.get(..16).ok_or(Error::Limit)?)?,
            iv,
        };
        Ok(())
    }

    fn authentication(&mut self) -> Result<(), Error> {
        let value = read::<auth::Message>(self.payload.of(&self.rx).ok_or(Error::Limit)?)?;
        let auth::Message::Request(request) = value else {
            return Err(Error::State);
        };
        if self.bytes(request.service)? != b"ssh-connection" {
            return Err(Error::State);
        }
        if self.bytes(request.method)? == b"password" {
            let password = read::<auth::Password>(self.bytes(request.data)?)?;
            if password.change.value == 0 && password.extra.is_empty() {
                let password = auth::Password::shifted(password, request.data.start)
                    .map_err(wire::Error::from)?;
                self.event = Some(Ok(Event::Password {
                    user: request.user,
                    password: password.password,
                }));
                self.answer = Answer::Password;
            } else {
                self.reject_authentication()?;
            }
        } else {
            self.reject_authentication()?;
        }
        Ok(())
    }

    fn reject_authentication(&mut self) -> Result<(), Error> {
        self.queue::<auth::Message>(
            &auth::Message::Failure(auth::Failure {
                methods: Span { start: 0, end: 8 },
                partial: wire::Boolean { value: 0 },
            }),
            b"password",
        )
    }

    fn channel(&self, id: u32) -> Result<usize, Error> {
        let index = usize::try_from(id).map_err(|_| Error::Channel)?;
        if self.channels.get(index).is_some_and(|channel| channel.open) {
            Ok(index)
        } else {
            Err(Error::Channel)
        }
    }

    fn connection(&mut self) -> Result<(), Error> {
        let message = read::<channel::Message>(self.payload.of(&self.rx).ok_or(Error::Limit)?)?;
        match message {
            channel::Message::ChannelOpen(open) => {
                if self
                    .channels
                    .iter()
                    .any(|channel| channel.open && channel.peer == open.head.sender)
                {
                    return Err(Error::Channel);
                }
                match (
                    open.request,
                    self.channels.iter().position(|channel| !channel.open),
                ) {
                    (channel::OpenKind::Session(_), Some(index)) if open.head.max_packet > 0 => {
                        let id = u32::try_from(index).map_err(|_| Error::Limit)?;
                        self.queue::<channel::Message>(
                            &channel::Message::ChannelOpenConfirmation(
                                channel::ChannelOpenConfirmation {
                                    recipient: open.head.sender,
                                    sender: id,
                                    window: self.window,
                                    max_packet: self.packet,
                                    data: Span::EMPTY,
                                },
                            ),
                            &[],
                        )?;
                        *self.channels.get_mut(index).ok_or(Error::Channel)? = Channel {
                            open: true,
                            peer: open.head.sender,
                            send: open.head.window,
                            receive: self.window,
                            packet: open.head.max_packet,
                            ..Channel::EMPTY
                        };
                        self.event = Some(Ok(Event::Opened { channel: id }));
                        self.answer = Answer::Release;
                    }
                    _ => {
                        let reason = if matches!(open.request, channel::OpenKind::Session(_)) {
                            4
                        } else {
                            3
                        };
                        self.queue::<channel::Message>(
                            &channel::Message::ChannelOpenFailure(channel::ChannelOpenFailure {
                                recipient: open.head.sender,
                                reason,
                                description: Span::EMPTY,
                                language: Span::EMPTY,
                            }),
                            &[],
                        )?;
                    }
                }
            }
            channel::Message::WindowAdjust(adjust) => {
                let index = self.channel(adjust.recipient)?;
                let channel = self.channels.get_mut(index).ok_or(Error::Channel)?;
                channel.send = increase(channel.send, adjust.bytes).ok_or(Error::Window)?;
            }
            channel::Message::Data(data) => self.data(data.recipient, data.data, None)?,
            channel::Message::ExtendedData(data) => {
                self.data(data.recipient, data.data, Some(data.kind))?
            }
            channel::Message::Eof(value) => {
                let index = self.channel(value.recipient)?;
                let channel = self.channels.get_mut(index).ok_or(Error::Channel)?;
                if channel.received_eof {
                    return Err(Error::Channel);
                }
                channel.received_eof = true;
                self.event = Some(Ok(Event::Eof {
                    channel: value.recipient,
                }));
                self.answer = Answer::Release;
            }
            channel::Message::Close(value) => {
                let index = self.channel(value.recipient)?;
                let channel = *self.channels.get(index).ok_or(Error::Channel)?;
                if !channel.sent_close {
                    self.queue::<channel::Message>(
                        &channel::Message::Close(channel::Channel {
                            recipient: channel.peer,
                        }),
                        &[],
                    )?;
                }
                *self.channels.get_mut(index).ok_or(Error::Channel)? = Channel::EMPTY;
                self.event = Some(Ok(Event::Closed {
                    channel: value.recipient,
                }));
                self.answer = Answer::Release;
            }
            channel::Message::ChannelRequest(value) => {
                if matches!(
                    value.request.request,
                    channel::SessionRequest::ExitStatus(_) | channel::SessionRequest::ExitSignal(_)
                ) {
                    return Err(Error::State);
                }
                let index = self.channel(value.recipient)?;
                let channel = *self.channels.get(index).ok_or(Error::Channel)?;
                let starts = matches!(
                    value.request.request,
                    channel::SessionRequest::Shell(_)
                        | channel::SessionRequest::Exec(_)
                        | channel::SessionRequest::Subsystem(_)
                );
                let reply = value.request.head.want_reply.value != 0;
                if channel.sent_close || (starts && channel.started) {
                    if reply {
                        self.queue::<channel::Message>(
                            &channel::Message::ChannelFailure(channel::Channel {
                                recipient: channel.peer,
                            }),
                            &[],
                        )?;
                    }
                } else {
                    self.event = Some(Ok(Event::Request {
                        channel: value.recipient,
                        request: value.request.request,
                    }));
                    self.answer = Answer::Request {
                        channel: value.recipient,
                        reply,
                        starts,
                    };
                }
            }
            channel::Message::GlobalRequest(value) => {
                if value.head.want_reply.value != 0 {
                    self.queue::<channel::Message>(&channel::Message::RequestFailure([]), &[])?;
                }
            }
            _ => return Err(Error::State),
        }
        Ok(())
    }

    fn data(&mut self, id: u32, data: Span, extended: Option<u32>) -> Result<(), Error> {
        let index = self.channel(id)?;
        let channel = self.channels.get_mut(index).ok_or(Error::Channel)?;
        if channel.received_eof || channel.sent_close {
            return Err(Error::Channel);
        }
        let bytes = u32::try_from(data.len()).map_err(|_| Error::Limit)?;
        channel.receive = decrease(channel.receive, bytes, self.packet).ok_or(Error::Window)?;
        self.event = Some(Ok(Event::Data {
            channel: id,
            data,
            extended,
        }));
        self.answer = Answer::Data { channel: id, bytes };
        Ok(())
    }

    fn packet(&mut self) -> Result<(), Error> {
        let tag = self
            .payload
            .of(&self.rx)
            .and_then(|bytes| bytes.first())
            .copied()
            .ok_or(Error::Limit)?;
        if self.discard_guess {
            self.discard_guess = false;
        } else {
            let kind = match tag {
                1 => Message::Disconnect,
                2..=4 => Message::Ignore,
                5 => Message::Service,
                20 => Message::Algorithms,
                21 => Message::NewKeys,
                30 => Message::Exchange,
                50 => Message::Authentication,
                80..=82 | 90..=100 => Message::Connection,
                _ => Message::Ignore,
            };
            let next = transition(self.state, kind).ok_or(Error::State)?;
            match kind {
                Message::Algorithms => {
                    let value =
                        read::<wire::Message>(self.payload.of(&self.rx).ok_or(Error::Limit)?)?;
                    let wire::Message::KexInit(value) = value else {
                        return Err(Error::State);
                    };
                    if self.state != State::Algorithms {
                        self.resume = self.state;
                        self.offer()?;
                    }
                    self.algorithms(value)?;
                }
                Message::Exchange => self.exchange()?,
                Message::NewKeys => {
                    let value =
                        read::<wire::Message>(self.payload.of(&self.rx).ok_or(Error::Limit)?)?;
                    if !matches!(value, wire::Message::NewKeys(_)) {
                        return Err(Error::State);
                    }
                    self.incoming = Protection::Encrypted {
                        cipher: A::new(&self.receive_key)?,
                        iv: self.receive_iv,
                    };
                }
                Message::Service => {
                    let value =
                        read::<wire::Message>(self.payload.of(&self.rx).ok_or(Error::Limit)?)?;
                    let wire::Message::ServiceRequest(request) = value else {
                        return Err(Error::State);
                    };
                    if self.bytes(request.name)? != b"ssh-userauth" {
                        return Err(Error::State);
                    }
                    self.queue::<wire::Message>(
                        &wire::Message::ServiceAccept(wire::ServiceAccept {
                            name: Span { start: 0, end: 12 },
                        }),
                        b"ssh-userauth",
                    )?;
                }
                Message::Authentication => self.authentication()?,
                Message::Connection => self.connection()?,
                Message::Ignore | Message::Disconnect => {
                    let value =
                        read::<wire::Message>(self.payload.of(&self.rx).ok_or(Error::Limit)?)?;
                    if matches!(value, wire::Message::Other(_, _)) {
                        self.queue::<wire::Message>(
                            &wire::Message::Unimplemented(wire::Unimplemented {
                                sequence: self.sequence,
                            }),
                            &[],
                        )?;
                    } else if !matches!(
                        value,
                        wire::Message::Ignore(_)
                            | wire::Message::Debug(_)
                            | wire::Message::Unimplemented(_)
                            | wire::Message::Disconnect(_)
                    ) {
                        return Err(Error::State);
                    }
                    if kind == Message::Disconnect {
                        self.event = Some(Ok(Event::Disconnected));
                        self.answer = Answer::Release;
                    }
                }
                Message::Version | Message::Authenticated => return Err(Error::State),
            }
            self.state = if kind == Message::NewKeys {
                self.resume
            } else {
                next
            };
        }
        self.sequence = self.sequence.wrapping_add(1);
        Ok(())
    }

    fn byte(&mut self, byte: u8) -> Result<(), Error> {
        *self.rx.get_mut(self.used).ok_or(Error::Limit)? = byte;
        self.used = self.used.checked_add(1).ok_or(Error::Limit)?;
        if self.state == State::Version {
            self.version(byte)?;
        } else if self.used == 4 {
            let length = u32::from_be_bytes(
                self.rx
                    .get(..4)
                    .ok_or(Error::Limit)?
                    .try_into()
                    .map_err(|_| Error::Limit)?,
            );
            let encrypted = matches!(self.incoming, Protection::Encrypted { .. });
            let aligned = if encrypted {
                length.is_multiple_of(16)
            } else {
                u64::from(length).saturating_add(4).is_multiple_of(8)
            };
            if !(12..=wire::MAX_PACKET_LENGTH).contains(&length) || !aligned {
                return Err(Error::Limit);
            }
            self.needed = usize::try_from(length)
                .map_err(|_| Error::Limit)?
                .checked_add(if encrypted { 20 } else { 4 })
                .ok_or(Error::Limit)?;
        } else if self.used == self.needed {
            let encrypted = matches!(self.incoming, Protection::Encrypted { .. });
            let end = self
                .used
                .checked_sub(if encrypted { 16 } else { 0 })
                .ok_or(Error::Limit)?;
            match &mut self.incoming {
                Protection::Clear => {
                    let mut parser = wire::Packet::parser();
                    let mut input = Piece::new(self.rx.get(..end).ok_or(Error::Limit)?);
                    parser.step(Time(0), &mut input);
                    parser.end()?;
                    self.payload = parser.next().ok_or(Error::Limit)??.found().payload;
                }
                Protection::Encrypted { cipher, iv } => {
                    let tag: [u8; 16] = self
                        .rx
                        .get(end..self.used)
                        .ok_or(Error::Limit)?
                        .try_into()
                        .map_err(|_| Error::Limit)?;
                    let aad: [u8; 4] = self
                        .rx
                        .get(..4)
                        .ok_or(Error::Limit)?
                        .try_into()
                        .map_err(|_| Error::Limit)?;
                    cipher.open(iv, &aad, self.rx.get_mut(4..end).ok_or(Error::Limit)?, &tag)?;
                    next_iv(iv)?;
                    let padding = usize::from(*self.rx.get(4).ok_or(Error::Limit)?);
                    let payload_end = end.checked_sub(padding).ok_or(Error::Limit)?;
                    if padding < 4
                        || payload_end <= 5
                        || payload_end.saturating_sub(5) > wire::MAX_PAYLOAD
                    {
                        return Err(Error::Limit);
                    }
                    self.payload = Span {
                        start: 5,
                        end: payload_end,
                    };
                }
            }
            self.packet()?;
            self.used = 0;
            self.needed = 4;
        }
        Ok(())
    }

    fn command(&mut self, command: Command<B>) -> Result<(), Error> {
        match command {
            Command::Authenticate(accepted) => {
                if !matches!(self.answer, Answer::Password) || self.state != State::Authentication {
                    return Err(Error::State);
                }
                if accepted {
                    self.queue::<auth::Message>(&auth::Message::Success([]), &[])?;
                    self.state =
                        transition(self.state, Message::Authenticated).ok_or(Error::State)?;
                } else {
                    self.reject_authentication()?;
                }
                self.answer = Answer::None;
            }
            Command::RequestResult(accepted) => {
                let Answer::Request {
                    channel: id,
                    reply,
                    starts,
                } = self.answer
                else {
                    return Err(Error::State);
                };
                let index = self.channel(id)?;
                let channel = *self.channels.get(index).ok_or(Error::Channel)?;
                if reply {
                    let value = channel::Channel {
                        recipient: channel.peer,
                    };
                    let message = if accepted {
                        channel::Message::ChannelSuccess(value)
                    } else {
                        channel::Message::ChannelFailure(value)
                    };
                    self.queue::<channel::Message>(&message, &[])?;
                }
                if accepted && starts {
                    self.channels.get_mut(index).ok_or(Error::Channel)?.started = true;
                }
                self.answer = Answer::None;
            }
            Command::Release => {
                match self.answer {
                    Answer::Data { channel: id, bytes } => {
                        let index = self.channel(id)?;
                        let channel = *self.channels.get(index).ok_or(Error::Channel)?;
                        let receive = increase(channel.receive, bytes).ok_or(Error::Window)?;
                        self.queue::<channel::Message>(
                            &channel::Message::WindowAdjust(channel::WindowAdjust {
                                recipient: channel.peer,
                                bytes,
                            }),
                            &[],
                        )?;
                        self.channels.get_mut(index).ok_or(Error::Channel)?.receive = receive;
                    }
                    Answer::Release => {}
                    _ => return Err(Error::State),
                }
                self.answer = Answer::None;
            }
            Command::Data { channel: id, data } => {
                if self.state != State::Connection {
                    return Err(Error::State);
                }
                let index = self.channel(id)?;
                let channel = *self.channels.get(index).ok_or(Error::Channel)?;
                if channel.sent_eof || channel.sent_close {
                    return Err(Error::Channel);
                }
                let bytes = u32::try_from(data.len()).map_err(|_| Error::Limit)?;
                let send = decrease(channel.send, bytes, channel.packet).ok_or(Error::Window)?;
                self.queue::<channel::Message>(
                    &channel::Message::Data(channel::Data {
                        recipient: channel.peer,
                        data: Span {
                            start: 0,
                            end: data.len(),
                        },
                    }),
                    data.as_ref(),
                )?;
                self.channels.get_mut(index).ok_or(Error::Channel)?.send = send;
            }
            Command::Eof { channel: id } | Command::Close { channel: id } => {
                if self.state != State::Connection {
                    return Err(Error::State);
                }
                let index = self.channel(id)?;
                let channel = *self.channels.get(index).ok_or(Error::Channel)?;
                let close = matches!(command, Command::Close { .. });
                if channel.sent_close || (!close && channel.sent_eof) {
                    return Err(Error::Channel);
                }
                let value = channel::Channel {
                    recipient: channel.peer,
                };
                let message = if close {
                    channel::Message::Close(value)
                } else {
                    channel::Message::Eof(value)
                };
                self.queue::<channel::Message>(&message, &[])?;
                let channel = self.channels.get_mut(index).ok_or(Error::Channel)?;
                if close {
                    channel.sent_close = true;
                } else {
                    channel.sent_eof = true;
                }
            }
            Command::Disconnect => {
                self.queue::<wire::Message>(
                    &wire::Message::Disconnect(wire::Disconnect {
                        reason: wire::DisconnectReason::ByApplication([]),
                        description: Span::EMPTY,
                        language: Span::EMPTY,
                    }),
                    &[],
                )?;
                self.state = State::Closed;
            }
        }
        Ok(())
    }
}

impl<B, K, S, H, A, R, const N: usize> SM<Piece<B>> for Server<B, K, S, H, A, R, N>
where
    B: AsRef<[u8]>,
    K: KeyExchange<Answer = [u8; 32], Shared = [u8; 32]>,
    S: Sign,
    H: Hash<Out = [u8; 32]>,
    A: Aead,
    R: Random,
{
    fn step<I: Source<Piece<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = false;
        let mut running = self.state != State::Closed
            && self.sent == self.written
            && self.event.is_none()
            && matches!(self.answer, Answer::None);
        if running {
            self.sent = 0;
            self.written = 0;
        }
        while running {
            if matches!(self.input, Input::Empty) {
                match inputs.next() {
                    Some(piece) => {
                        self.input = Input::Bytes(piece);
                        did = true;
                    }
                    None => running = false,
                }
            }
            if running {
                let byte = match &mut self.input {
                    Input::Empty => None,
                    Input::Bytes(piece) => piece.next(),
                };
                match byte {
                    Some(byte) => {
                        did = true;
                        if let Err(error) = self.byte(byte) {
                            self.fail(error);
                        }
                    }
                    None => self.input = Input::Empty,
                }
                running = self.state != State::Closed
                    && self.written == 0
                    && self.event.is_none()
                    && matches!(self.answer, Answer::None);
            }
        }
        if did { Some(now) } else { None }
    }
}

impl<B, K, S, H, A, R, const N: usize> SM<Command<B>> for Server<B, K, S, H, A, R, N>
where
    B: AsRef<[u8]>,
    K: KeyExchange<Answer = [u8; 32], Shared = [u8; 32]>,
    S: Sign,
    H: Hash<Out = [u8; 32]>,
    A: Aead,
    R: Random,
{
    fn step<I: Source<Command<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = false;
        if self.state != State::Closed
            && self.sent == self.written
            && self.event.is_none()
            && let Some(command) = inputs.next()
        {
            self.sent = 0;
            self.written = 0;
            did = true;
            if let Err(error) = self.command(command) {
                self.fail(error);
            }
        }
        if did { Some(now) } else { None }
    }
}

impl<B, K: KeyExchange, S: Sign, H: Hash, A, R, const N: usize> Source<u8>
    for Server<B, K, S, H, A, R, N>
{
    fn next(&mut self) -> Option<u8> {
        if self.sent >= self.written {
            None
        } else {
            let byte = self.tx.get(self.sent).copied()?;
            self.sent = self.sent.checked_add(1)?;
            Some(byte)
        }
    }
}

impl<B, K: KeyExchange, S: Sign, H: Hash, A, R, const N: usize> Source<Result<Event, Error>>
    for Server<B, K, S, H, A, R, N>
{
    fn next(&mut self) -> Option<Result<Event, Error>> {
        self.event.take()
    }
}

#[cfg(test)]
mod tests;
