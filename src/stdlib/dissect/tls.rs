use std::borrow::Cow;

use fictionet::stdlib::codec::be24;
use fictionet::stdlib::dissect::{
    Conversation, Decoded, KeyLog, Layer, LiveKeys, Match, Observed, Place, Placement, Present,
    Protocol, Registry, Seen, protocols,
};
use fictionet::stdlib::layer::Termination;
use fictionet::stdlib::network::Transport;
use rustls::budget::crypto::{CryptoBox, CryptoRoom};
use rustls::crypto::cipher::{InboundOpaqueMessage, MessageDecrypter, RecordDecrypter};
use rustls::crypto::tls13::OkmBlock;
use rustls::internal::msgs::codec::Reader;
use rustls::internal::msgs::enums::KeyUpdateRequest;
use rustls::internal::msgs::handshake::HandshakeMessagePayload;
use rustls::internal::{derive_next_traffic_secret, derive_traffic_iv, derive_traffic_key};
use rustls::{
    ContentType, HandshakeType, InvalidMessage, ProtocolVersion, SupportedCipherSuite,
    Tls13CipherSuite,
};

/// Deliberately breaks one record-processing rule during exploration.
#[cfg(feature = "explore")]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum TlsMutation {
    #[default]
    /// Preserves every production rule.
    Correct,
    /// Retries old nonces after authentication fails.
    CheckSeq,
    /// Advances the sequence after authentication fails.
    KeepSeq,
    /// Omits the application key trial during the handshake.
    AppAtZero,
    /// Applies a key update to the opposite direction.
    UpdateOwn,
    /// Retains the old sequence after a key update.
    ResetSeq,
    /// Omits evidence of an unopened record.
    MarkUnopened,
    /// Treats a cut or unopened final record as complete.
    WholeEnd,
    /// Forwards plaintext from refused content types or handshake keys.
    AppDataOnly,
}

/// One TLS connection: what its hellos said, and its keys.
struct Tls {
    #[cfg(feature = "explore")]
    mutation: TlsMutation,
    registry: Registry,
    /// The capture's TLS secrets.
    key_log: KeyLog,
    ports: (u16, u16),
    client_random: Option<Vec<u8>>,
    /// Which direction is the client's.
    client: Option<usize>,
    sni: Option<String>,
    cipher: Option<u16>,
    tls13: bool,
    alpn: Option<String>,
    /// Each direction's decryption, once the keys are known.
    keys: [Option<DirKeys>; 2],
    /// The decrypted stream of each direction, and its protocol.
    inner: Option<Conversation>,
    inner_offsets: [u64; 2],
    /// Handshake messages cut across records, plain and decrypted, until
    /// they are whole.
    hs_plain: [HandshakeState; 2],
    hs_sealed: [HandshakeState; 2],
    /// A KeyUpdate came in this direction: its next records use new keys.
    key_update: [Option<KeyUpdateRequest>; 2],
    /// A record of this direction was not opened since the decrypted
    /// stream last got bytes, such as early data under a key the key log
    /// does not have: what it carried is missing from that stream.
    unopened: [bool; 2],
    live: Option<LiveKeys>,
}

/// The key log labels of each side's secrets (the SSLKEYLOGFILE format):
/// its handshake traffic secret, then its first application traffic
/// secret. The client's come first.
const SECRET_LABELS: [[&str; 2]; 2] = [
    ["CLIENT_HANDSHAKE_TRAFFIC_SECRET", "CLIENT_TRAFFIC_SECRET_0"],
    ["SERVER_HANDSHAKE_TRAFFIC_SECRET", "SERVER_TRAFFIC_SECRET_0"],
];

/// A TLS capture session with record framing, handshake state, and TLS 1.3
/// decryption from the capture's key log. Register with [`Self::register`].
/// The supplied registry also selects protocols in the decrypted stream,
/// and the sessions it makes there read the same key log.
/// Secrets are adopted only when a record authenticates. Each record tries
/// at most the log's capacity of pending lines plus its current key.
/// Handshake and application secrets are tried independently, never as a
/// Cartesian product, and only authenticated lines are retired.
pub struct TlsSession {
    tls: Tls,
    /// Each direction's records, until bytes go missing in it. Past a gap,
    /// where the next record starts and which sequence number it has are
    /// unknown, so that direction's records are not read again.
    dirs: [Option<Observed<protocols::TlsRecords>>; 2],
    ended: [bool; 2],
}

/// The session's mutable state, apart from its fixed protocol registry.
/// The selected inner protocol must be keyed separately by its owner.
/// Cipher state is determined by the suite, secret and sequence number;
/// the AEAD decrypter itself has no mutable state between records.
#[doc(hidden)]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TlsSnapshot {
    #[cfg(feature = "explore")]
    mutation: TlsMutation,
    ports: (u16, u16),
    client_random: Option<Vec<u8>>,
    client: Option<usize>,
    sni: Option<String>,
    cipher: Option<u16>,
    tls13: bool,
    alpn: Option<String>,
    keys: [Option<TrafficSnapshot>; 2],
    inner: Option<super::SelectionState>,
    inner_offsets: [u64; 2],
    hs_plain: [HandshakeSnapshot; 2],
    hs_sealed: [HandshakeSnapshot; 2],
    key_update: [Option<u8>; 2],
    unopened: [bool; 2],
    key_log: super::KeyLogSnapshot,
    live: Option<(Vec<u8>, super::TlsSessionId, usize)>,
    dirs: [Option<super::ObservedSnapshot<protocols::TlsRecords>>; 2],
    ended: [bool; 2],
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct TrafficSnapshot {
    #[cfg(feature = "explore")]
    mutation: TlsMutation,
    suite: u16,
    phase: TrafficPhase,
    seq: u64,
    secret: Vec<u8>,
}

impl std::fmt::Debug for TrafficSnapshot {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("TrafficSnapshot")
            .field("suite", &self.suite)
            .field("phase", &self.phase)
            .field("seq", &self.seq)
            .finish_non_exhaustive()
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum HandshakeSnapshot {
    Idle,
    Holding { bytes: Vec<u8>, capacity: usize },
    Skipping(usize),
}

impl HandshakeState {
    fn snapshot(&self) -> HandshakeSnapshot {
        match self {
            Self::Idle => HandshakeSnapshot::Idle,
            Self::Holding(bytes) => HandshakeSnapshot::Holding {
                bytes: bytes.clone(),
                capacity: bytes.capacity(),
            },
            Self::Skipping(left) => HandshakeSnapshot::Skipping(*left),
        }
    }
}

impl TlsSession {
    /// Selects a production-rule mutation for a bounded exploration.
    #[cfg(feature = "explore")]
    pub fn with_mutation(mut self, mutation: TlsMutation) -> Self {
        self.tls.mutation = mutation;
        self
    }
    /// Copies the session state without opening records or consuming output.
    #[doc(hidden)]
    pub fn snapshot(&self) -> TlsSnapshot {
        let tls = &self.tls;
        TlsSnapshot {
            #[cfg(feature = "explore")]
            mutation: tls.mutation,
            ports: tls.ports,
            client_random: tls.client_random.clone(),
            client: tls.client,
            sni: tls.sni.clone(),
            cipher: tls.cipher,
            tls13: tls.tls13,
            alpn: tls.alpn.clone(),
            keys: std::array::from_fn(|i| {
                tls.keys[i].as_ref().map(|key| TrafficSnapshot {
                    #[cfg(feature = "explore")]
                    mutation: key.mutation,
                    suite: u16::from(key.suite.common.suite),
                    phase: key.phase,
                    seq: key.seq,
                    secret: key.secret.as_ref().to_vec(),
                })
            }),
            inner: tls.inner.as_ref().map(Conversation::selection_state),
            inner_offsets: tls.inner_offsets,
            hs_plain: std::array::from_fn(|i| tls.hs_plain[i].snapshot()),
            hs_sealed: std::array::from_fn(|i| tls.hs_sealed[i].snapshot()),
            key_update: tls.key_update.map(|update| update.map(u8::from)),
            unopened: tls.unopened,
            key_log: tls.key_log.snapshot(),
            live: tls.live.as_ref().map(|live| {
                (
                    live.random.clone(),
                    live.session,
                    live.lost.load(std::sync::atomic::Ordering::Acquire),
                )
            }),
            dirs: std::array::from_fn(|i| self.dirs[i].as_ref().map(Observed::exploration_key)),
            ended: self.ended,
        }
    }
    /// Registers `tls` for TCP starting with a TLS handshake record prefix.
    /// Each session clones the active registry to select decrypted
    /// protocols, and the capture's key log to decrypt.
    pub fn register(registry: &mut Registry) {
        registry.register_protocol(
            "tls",
            |s| {
                if s.transport == Transport::Tcp && s.first.starts_with(&[0x16, 0x03]) {
                    Match::Yes
                } else {
                    Match::No
                }
            },
            |s, cx| Box::new(Self::new(s.ports, cx.registry.clone(), cx.keys.clone())),
        );
    }
    /// Creates both record directions using the conversation ports, the
    /// registry, and the capture's key log.
    pub fn new(ports: (u16, u16), registry: Registry, key_log: KeyLog) -> Self {
        Self {
            tls: Tls::new(ports, registry, key_log),
            ended: [false; 2],
            dirs: std::array::from_fn(|_| {
                Some(Observed::with_buffer(
                    protocols::TlsRecords::default(),
                    65_540,
                ))
            }),
        }
    }
}
impl Protocol for TlsSession {
    fn data(&mut self, reverse: bool, bytes: &[u8], at: Place, d: &mut Decoded) {
        if let Some(live) = &self.tls.live {
            live.report(d);
        }
        let i = usize::from(reverse);
        match &mut self.dirs[i] {
            Some(dir) => dir.data_with(bytes, at, d, |item, raw, start, place, d| {
                self.tls.present_record(i, item, raw, start, place, d)
            }),
            None => d.application(1, "TLS", "Not decoded: earlier bytes were not captured"),
        }
        if let Some(live) = &self.tls.live {
            live.report(d);
        }
    }
    /// Whether this direction holds part of a record, or the decrypted
    /// stream holds part of a message.
    fn waiting(&self, reverse: bool) -> bool {
        self.dirs[usize::from(reverse)]
            .as_ref()
            .is_some_and(Observed::waiting)
            || self
                .tls
                .inner
                .as_ref()
                .is_some_and(|inner| inner.waiting(reverse))
    }
    /// Ends the records of this direction, then the decrypted stream they
    /// carried, the same way: a clean end finishes both, so a message
    /// read to the end of the stream completes; any other end discards
    /// what both held. The decrypted stream ends cleanly only where its
    /// records did: after a whole record, with every record opened.
    /// Otherwise bytes it carried are missing, and it ends as truncated.
    fn end(&mut self, reverse: bool, how: Termination, d: &mut Decoded) {
        if let Some(live) = &self.tls.live {
            live.report(d);
        }
        self.ended[usize::from(reverse)] = true;
        if self.ended == [true; 2]
            && let Some(live) = self.tls.live.take()
        {
            live.end(d);
        }
        if !how.is_clean() {
            return self.lost(reverse);
        }
        let i = usize::from(reverse);
        let whole = self.dirs[i]
            .as_ref()
            .is_some_and(|dir| !dir.waiting() && dir.failed().is_none())
            && !self.tls.unopened[i];
        #[cfg(feature = "explore")]
        let whole = whole || self.tls.mutation == TlsMutation::WholeEnd;
        if let Some(dir) = &mut self.dirs[i] {
            // The end comes in a later packet than the bytes, or in none.
            dir.placement().packet(Place::default());
            dir.end(d);
        }
        if let Some(inner) = &mut self.tls.inner {
            inner.end(reverse, if whole { how } else { Termination::Truncated }, d);
        }
    }
    /// Stops reading this direction's records, and tells the decrypted
    /// stream its bytes are missing.
    fn lost(&mut self, reverse: bool) {
        let i = usize::from(reverse);
        self.dirs[i] = None;
        if let Some(inner) = &mut self.tls.inner {
            inner.lost(reverse);
        }
        self.tls.hs_plain[i] = HandshakeState::Idle;
        self.tls.hs_sealed[i] = HandshakeState::Idle;
        self.tls.unopened[i] = false;
    }
}

/// The longest handshake message put together from several records.
const MAX_HANDSHAKE: usize = 64 << 10;

/// Framing for one handshake stream. Oversized messages retain only their
/// remaining length; their payload can never become a new message header.
#[derive(Default)]
enum HandshakeState {
    #[default]
    Idle,
    Holding(Vec<u8>),
    Skipping(usize),
}

impl HandshakeState {
    /// Consumes bytes through one complete, bounded message, borrowing it
    /// when it lies in this input alone. A partial header is at most four
    /// bytes; its declared size is checked before holding any payload.
    fn next<'a>(&mut self, input: &mut &'a [u8]) -> Option<Cow<'a, [u8]>> {
        while !input.is_empty() {
            match self {
                Self::Idle => {
                    let Some(length) = be24(input, 1).map(|length| length as usize + 4) else {
                        *self = Self::Holding(input.to_vec());
                        *input = &[];
                        return None;
                    };
                    if length > MAX_HANDSHAKE {
                        *self = Self::Skipping(length);
                    } else if input.len() >= length {
                        let (message, rest) = input.split_at(length);
                        *input = rest;
                        return Some(Cow::Borrowed(message));
                    } else {
                        let mut held = Vec::with_capacity(length);
                        held.extend_from_slice(input);
                        *self = Self::Holding(held);
                        *input = &[];
                        return None;
                    }
                }
                Self::Holding(held) => {
                    if held.len() < 4 {
                        let take = (4 - held.len()).min(input.len());
                        held.extend_from_slice(&input[..take]);
                        *input = &input[take..];
                    }
                    let length = be24(held, 1).map(|length| length as usize + 4)?;
                    if length > MAX_HANDSHAKE {
                        *self = Self::Skipping(length - held.len());
                        continue;
                    }
                    let take = (length - held.len()).min(input.len());
                    held.reserve(length - held.len());
                    held.extend_from_slice(&input[..take]);
                    *input = &input[take..];
                    if held.len() != length {
                        return None;
                    }
                    let message = std::mem::take(held);
                    *self = Self::Idle;
                    return Some(Cow::Owned(message));
                }
                Self::Skipping(remaining) => {
                    let take = (*remaining).min(input.len());
                    *remaining -= take;
                    *input = &input[take..];
                    if *remaining == 0 {
                        *self = Self::Idle;
                    }
                }
            }
        }
        None
    }
}

/// The traffic phase authenticated by a direction's current key.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum TrafficPhase {
    Handshake,
    Application,
}

/// One authenticated key and its record sequence number. The application
/// phase replaces the handshake phase; each KeyUpdate replaces this key.
/// rustls owns the key schedule and record authentication.
struct DirKeys {
    #[cfg(feature = "explore")]
    mutation: TlsMutation,
    suite: &'static Tls13CipherSuite,
    phase: TrafficPhase,
    key: CryptoBox<RecordDecrypter>,
    seq: u64,
    secret: OkmBlock,
}

/// The TLS 1.3 cipher suite numbered `cipher`, if rustls has it.
fn suite(cipher: u16) -> Option<&'static Tls13CipherSuite> {
    rustls::crypto::ring::ALL_CIPHER_SUITES
        .iter()
        .filter_map(SupportedCipherSuite::tls13)
        .find(|suite| u16::from(suite.common.suite) == cipher)
}

/// Opens records protected with the key and IV of traffic secret
/// `secret`.
fn decrypter(suite: &'static Tls13CipherSuite, secret: &OkmBlock) -> CryptoBox<RecordDecrypter> {
    let mut room = CryptoRoom::new(None);
    assert!(room.reserve(suite.aead_alg.decrypter_size()));
    let expander = suite.hkdf_provider.expander_for_okm(secret);
    suite
        .aead_alg
        .decrypter(
            derive_traffic_key(&expander, suite.aead_alg),
            derive_traffic_iv(&expander),
            &mut room,
        )
        .expect("built-in cipher fits its declared storage")
}

/// Decrypts one TLS 1.3 record body at sequence number `seq`: the inner
/// content type and the plaintext.
fn open_with(key: &mut RecordDecrypter, seq: u64, body: &[u8]) -> Option<(u8, Vec<u8>)> {
    let mut buf = body.to_vec();
    let message = InboundOpaqueMessage::new(
        ContentType::ApplicationData,
        ProtocolVersion::TLSv1_2,
        &mut buf,
    );
    let plain = key.decrypt(message, seq).ok()?;
    Some((u8::from(plain.typ), plain.payload.to_vec()))
}

impl DirKeys {
    fn new(suite: &'static Tls13CipherSuite, secret: &[u8], phase: TrafficPhase) -> Option<Self> {
        if secret.len() != suite.common.hash_provider.output_len() {
            return None;
        }
        let secret = OkmBlock::new(secret);
        Some(Self {
            #[cfg(feature = "explore")]
            mutation: TlsMutation::Correct,
            suite,
            phase,
            key: decrypter(suite, &secret),
            seq: 0,
            secret,
        })
    }

    /// Replaces the application key and starts its sequence at zero.
    fn update(&mut self) {
        let expander = self.suite.hkdf_provider.expander_for_okm(&self.secret);
        self.secret = derive_next_traffic_secret(&expander);
        self.key = decrypter(self.suite, &self.secret);
        #[cfg(feature = "explore")]
        if self.mutation == TlsMutation::ResetSeq {
            return;
        }
        self.seq = 0;
    }

    fn open(&mut self, body: &[u8]) -> Option<(u8, Vec<u8>, bool)> {
        let opened = open_with(&mut self.key, self.seq, body);
        #[cfg(feature = "explore")]
        let opened = if self.mutation == TlsMutation::CheckSeq && opened.is_none() {
            (0..self.seq).find_map(|seq| open_with(&mut self.key, seq, body))
        } else {
            opened
        };
        #[cfg(feature = "explore")]
        if self.mutation == TlsMutation::KeepSeq && opened.is_none() {
            self.seq = self.seq.checked_add(1)?;
        }
        let (kind, plain) = opened?;
        self.seq = self.seq.checked_add(1)?;
        Some((kind, plain, self.phase == TrafficPhase::Application))
    }
}

fn cipher_name(c: u16) -> String {
    match c {
        0x1301 => "TLS_AES_128_GCM_SHA256".into(),
        0x1302 => "TLS_AES_256_GCM_SHA384".into(),
        0x1303 => "TLS_CHACHA20_POLY1305_SHA256".into(),
        0xc02b => "TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256".into(),
        0xc02f => "TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256".into(),
        0xc030 => "TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384".into(),
        0xcca8 => "TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256".into(),
        0xcca9 => "TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256".into(),
        c => format!("0x{c:04x}"),
    }
}

fn handshake_name(kind: HandshakeType) -> &'static str {
    match kind {
        HandshakeType::ClientHello => "Client Hello",
        HandshakeType::ServerHello => "Server Hello",
        HandshakeType::HelloRetryRequest => "Hello Retry Request",
        HandshakeType::NewSessionTicket => "New Session Ticket",
        HandshakeType::EncryptedExtensions => "Encrypted Extensions",
        HandshakeType::Certificate => "Certificate",
        HandshakeType::CertificateRequest => "Certificate Request",
        HandshakeType::CertificateVerify => "Certificate Verify",
        HandshakeType::Finished => "Finished",
        HandshakeType::KeyUpdate => "Key Update",
        _ => "Handshake",
    }
}

impl Tls {
    fn new(ports: (u16, u16), registry: Registry, key_log: KeyLog) -> Self {
        Self {
            #[cfg(feature = "explore")]
            mutation: TlsMutation::Correct,
            ports,
            registry,
            key_log,
            client_random: None,
            client: None,
            sni: None,
            cipher: None,
            tls13: false,
            alpn: None,
            keys: [None, None],
            inner: None,
            inner_offsets: [0; 2],
            hs_plain: [HandshakeState::Idle, HandshakeState::Idle],
            hs_sealed: [HandshakeState::Idle, HandshakeState::Idle],
            key_update: [None; 2],
            unopened: [false; 2],
            live: None,
        }
    }

    /// Authenticates before adopting a source line. Handshake and application
    /// candidates are independent: at most one trial per pending line for
    /// this random (bounded by the log capacity), plus the current key.
    /// An adopted handshake key only gives way to an application key; an
    /// adopted application key never falls back to pending candidates.
    fn open_record(&mut self, i: usize, body: &[u8]) -> Option<(u8, Vec<u8>, bool)> {
        if let Some(key) = &mut self.keys[i] {
            if let Some(opened) = key.open(body) {
                return Some(opened);
            }
            if key.phase == TrafficPhase::Application {
                return None;
            }
        }
        let (Some(random), Some(cipher), Some(client)) =
            (&self.client_random, self.cipher, self.client)
        else {
            return None;
        };
        if !self.tls13 {
            return None;
        }
        let suite = suite(cipher)?;
        let labels = SECRET_LABELS[usize::from(i != client)];
        let handshake = self.keys[i].is_none();
        let (key, source, opened) =
            self.key_log
                .read_new(random, &mut Seen::default(), |lines| {
                    lines.iter().find_map(|entry| {
                        let phase = if handshake && entry.line.label == labels[0] {
                            TrafficPhase::Handshake
                        } else if entry.line.label == labels[1] {
                            #[cfg(feature = "explore")]
                            if self.mutation == TlsMutation::AppAtZero && self.keys[i].is_some() {
                                return None;
                            }
                            TrafficPhase::Application
                        } else {
                            return None;
                        };
                        let mut key = DirKeys::new(suite, &entry.line.secret, phase)?;
                        #[cfg(feature = "explore")]
                        {
                            key.mutation = self.mutation;
                        }
                        let opened = key.open(body)?;
                        Some((key, entry.clone(), opened))
                    })
                })??;
        self.keys[i] = Some(key);
        self.key_log.retire(&source);
        Some(opened)
    }

    fn present_record(
        &mut self,
        i: usize,
        item: protocols::Record,
        record: &[u8],
        start: u64,
        place: &Placement,
        d: &mut Decoded,
    ) {
        if item.oversized {
            let mut layer = Layer::new("Transport Layer Security", 0, (0, record.len()));
            layer.summary = protocols::TlsRecords::summary(&item);
            protocols::TlsRecords::fields(&item, record, &mut layer);
            place.push(d, start, record, "TLS record header", layer);
            d.tag("malformed");
            d.application(1, "TLS", "Record too long");
        } else {
            let (buf, base) = place.locate(d, start, record, "Reassembled TLS record");
            self.record(i, record, buf, base, d);
        }
    }

    fn record(&mut self, i: usize, record: &[u8], buf: usize, base: usize, d: &mut Decoded) {
        let kind = record[0];
        let body = &record[5..];
        let version = |tls: &Tls| {
            if tls.tls13 {
                "TLSv1.3"
            } else if tls.cipher.is_some() {
                "TLSv1.2"
            } else {
                "TLS"
            }
        };
        let place = Placement::new(Place {
            stream_start: 0,
            buf,
            offset: Some(base),
            len: record.len(),
        });
        let push =
            |d: &mut Decoded, layer| place.push(d, 0, record, "Reassembled TLS record", layer);
        let mut l = Layer::new("Transport Layer Security", 0, (0, record.len()));
        protocols::TlsRecords::fields(
            &protocols::Record {
                length: body.len(),
                oversized: false,
            },
            record,
            &mut l,
        );
        match kind {
            22 => {
                let names = self.handshake_records(i, body, buf, 5, d, &mut l, false);
                let version = version(self);
                l.summary = format!("{version} Handshake: {}", names.join(", "));
                push(d, l);
                d.application(1, version, &names.join(", "));
            }
            20 => {
                let version = version(self);
                l.summary = "Change Cipher Spec".into();
                push(d, l);
                d.application(1, version, "Change Cipher Spec");
            }
            21 if body.len() >= 2 => {
                let version = version(self);
                l.summary = format!("Alert: level {}, description {}", body[0], body[1]);
                push(d, l);
                d.application(1, version, &format!("Alert ({})", body[1]));
            }
            23 => {
                let version = version(self);
                let opened = self.open_record(i, body);
                match opened {
                    None => {
                        self.unopened[i] = true;
                        #[cfg(feature = "explore")]
                        if self.mutation == TlsMutation::MarkUnopened {
                            self.unopened[i] = false;
                        }
                        l.summary = format!("{version} Application Data, encrypted");
                        let why = if !self.tls13 {
                            "only TLS 1.3 is decrypted; download the capture to decrypt it in Wireshark"
                        } else if self.keys[i].is_none() {
                            "no keys for this session"
                        } else {
                            "could not be decrypted"
                        };
                        l.note("Decryption", why);
                        push(d, l);
                        d.application(1, version, "Application Data");
                    }
                    Some((inner, plain, app)) => {
                        d.tag("decrypted");
                        let pb = d.buffer("Decrypted TLS", plain.clone());
                        l.note("Decryption", format!("decrypted {} bytes", plain.len()));
                        let forwarded = inner == 23 && app;
                        #[cfg(feature = "explore")]
                        let forwarded = forwarded || self.mutation == TlsMutation::AppDataOnly;
                        match inner {
                            22 => {
                                let mut hl =
                                    Layer::new("TLS handshake (decrypted)", pb, (0, plain.len()));
                                let names =
                                    self.handshake_records(i, &plain, pb, 0, d, &mut hl, true);
                                // A KeyUpdate counts only under the application key.
                                let update_dir = i;
                                #[cfg(feature = "explore")]
                                let update_dir = if self.mutation == TlsMutation::UpdateOwn {
                                    1 - i
                                } else {
                                    update_dir
                                };
                                if self.key_update[i].take().is_some()
                                    && app
                                    && let Some(k) = self.keys[update_dir].as_mut()
                                {
                                    k.update();
                                }
                                l.summary =
                                    format!("{version} Application Data: {}", names.join(", "));
                                hl.summary = names.join(", ");
                                push(d, l);
                                d.push(hl);
                                d.application(1, version, &names.join(", "));
                            }
                            21 => {
                                l.summary = format!("{version} Alert (decrypted)");
                                push(d, l);
                                d.application(1, version, "Encrypted Alert");
                            }
                            // Application data comes only under an
                            // application key: an endpoint refuses it under
                            // the handshake key, and refuses any other
                            // content type, so neither is part of the
                            // stream the protocol inside reads.
                            _ if forwarded => {
                                l.summary = format!(
                                    "{version} Application Data, {} bytes decrypted",
                                    plain.len()
                                );
                                push(d, l);
                                let inner_place = Place {
                                    stream_start: self.inner_offsets[i],
                                    buf: pb,
                                    offset: Some(0),
                                    len: plain.len(),
                                };
                                self.inner_data(i, &plain, inner_place, d);
                            }
                            _ => {
                                l.summary = format!("{version} Record type {inner} (decrypted)");
                                l.note(
                                    "Content",
                                    if inner == 23 {
                                        "application data under the handshake key, which an endpoint refuses"
                                    } else {
                                        "a content type an endpoint refuses in a protected record"
                                    },
                                );
                                push(d, l);
                                d.tag("malformed");
                                d.application(1, version, &format!("Record type {inner}"));
                            }
                        }
                    }
                }
            }
            _ => {
                l.summary = format!("Record type {kind}");
                push(d, l);
            }
        }
    }

    /// Supplies negotiated ALPN to the registry's protocol matchers.
    /// Selection spans records; eight unmatched
    /// bytes reject plaintext permanently, bounding retries and retained bytes.
    fn inner_data(&mut self, i: usize, plain: &[u8], place: Place, d: &mut Decoded) {
        self.inner_offsets[i] = self.inner_offsets[i].saturating_add(plain.len() as u64);
        if self.inner.is_none() {
            let mut registry = self.registry.clone();
            registry.automatic(Transport::Tcp);
            let inner =
                Conversation::new(self.ports.0, self.ports.1, registry, self.key_log.clone())
                    .with_alpn(self.alpn.clone());
            self.inner = Some(inner);
        }
        if let Some(conversation) = &mut self.inner {
            if std::mem::take(&mut self.unopened[i]) {
                conversation.lost(i != 0);
            }
            conversation.data(i != 0, plain, place, d);
        }
    }

    /// Decodes the handshake messages that `body`, at `base` in buffer
    /// `buf`, completes, keeping a message cut across records until the
    /// rest comes. Returns their names.
    #[allow(clippy::too_many_arguments)]
    fn handshake_records(
        &mut self,
        i: usize,
        body: &[u8],
        buf: usize,
        base: usize,
        d: &mut Decoded,
        l: &mut Layer,
        decrypted: bool,
    ) -> Vec<String> {
        let mut input = body;
        let mut names = Vec::new();
        while !input.is_empty() {
            let state = if decrypted {
                &mut self.hs_sealed[i]
            } else {
                &mut self.hs_plain[i]
            };
            let Some(message) = state.next(&mut input) else {
                break;
            };
            let result = match message {
                Cow::Borrowed(message) => {
                    let at = body.len() - input.len() - message.len();
                    self.handshake(i, message, base + at, l, decrypted)
                }
                Cow::Owned(message) => {
                    let rb = d.buffer("Reassembled TLS handshake", message.clone());
                    let mut rl = Layer::new("TLS handshake (reassembled)", rb, (0, message.len()));
                    let result = self.handshake(i, &message, 0, &mut rl, decrypted);
                    rl.summary = result
                        .as_deref()
                        .unwrap_or("Malformed handshake")
                        .to_owned();
                    d.push(rl);
                    result
                }
            };
            match result {
                Ok(name) => names.push(name),
                Err(error) => {
                    l.note("Malformed handshake", format!("{error:?}"));
                    d.tag("malformed");
                    names.push("Malformed handshake".into());
                }
            }
        }
        let _ = buf;
        if names.is_empty() {
            names.push("part of a handshake message".into());
        }
        names
    }

    /// Reads one handshake through the endpoint's parser. All validation
    /// precedes changes to the session's facts.
    fn handshake(
        &mut self,
        i: usize,
        bytes: &[u8],
        base: usize,
        layer: &mut Layer,
        decrypted: bool,
    ) -> Result<String, InvalidMessage> {
        let mut reader = Reader::init(bytes);
        let message = HandshakeMessagePayload::read_version(
            &mut reader,
            if self.tls13 {
                ProtocolVersion::TLSv1_3
            } else {
                ProtocolVersion::TLSv1_2
            },
        )?;
        reader.expect_empty("handshake")?;
        let update = message.key_update_request();
        if matches!(update, Some(KeyUpdateRequest::Unknown(_))) {
            return Err(InvalidMessage::InvalidKeyUpdate);
        }
        let mut name = handshake_name(message.handshake_type()).to_owned();
        layer.field("Handshake", name.clone(), (base, base + bytes.len()));
        if decrypted {
            if let Some(request) = update {
                self.key_update[i] = Some(request);
            }
        } else {
            if let Some(random) = message.client_random() {
                if self.client_random.as_deref() != Some(random) {
                    self.live = Some(self.key_log.register(random));
                }
                if let Some(previous) = self.client_random.replace(random.to_vec())
                    && previous != random
                {
                    self.keys = [None, None];
                }
                self.client = Some(i);
                self.sni = message.server_name().map(str::to_owned);
                layer.field(
                    "Random",
                    fictionet::stdlib::dissect::hex(random),
                    (base, base + bytes.len()),
                );
                let offered: Vec<_> = message
                    .offered_alpn()
                    .map(String::from_utf8_lossy)
                    .collect();
                if !offered.is_empty() {
                    layer.note("ALPN offered", offered.join(", "));
                }
                if let Some(sni) = &self.sni {
                    layer.note("Server name (SNI)", sni.clone());
                    name = format!("Client Hello ({sni})");
                }
            }
            if let Some(cipher) = message.server_cipher_suite() {
                self.cipher = Some(u16::from(cipher));
                self.tls13 = message.negotiated_version() == Some(ProtocolVersion::TLSv1_3);
                layer.note("Cipher suite", cipher_name(u16::from(cipher)));
                if self.tls13 {
                    layer.note("Version", "TLS 1.3");
                }
            }
        }
        if let Some(protocol) = message.encrypted_extensions_alpn() {
            let protocol = String::from_utf8_lossy(protocol).into_owned();
            layer.note("ALPN chosen", protocol.clone());
            self.alpn = Some(protocol);
        }
        Ok(name)
    }
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use fictionet::stdlib::dissect::{KeyLine, Match};

    #[test]
    fn invalid_key_updates_keep_the_application_key() {
        for body in [&[][..], &[2][..], &[0, 0][..]] {
            let keys = KeyLog::default();
            keys.extend(key_lines(7, 2, 1));
            let mut records = Records::new(Registry::default(), keys);
            let [client, server] = hellos(7);
            records.feed(false, &client);
            records.feed(true, &server);
            let invalid = records.feed(false, &seal(&[1; 32], 0, 22, &handshake_message(24, body)));
            let old = records.feed(false, &seal(&[1; 32], 1, 23, b"hello"));
            assert!(
                old.tags.contains(&"decrypted"),
                "invalid update rotated the key"
            );
            let next = records.feed(false, &seal(&next_secret(&[1; 32]), 0, 23, b"hello"));
            assert!(!next.tags.contains(&"decrypted"));
            assert!(invalid.tags.contains(&"malformed"));
        }
    }

    #[test]
    fn skipped_handshakes_preserve_the_next_message_boundary() {
        for decrypted in [false, true] {
            let mut tls = Tls::new((0, 0), Registry::new(), KeyLog::default());
            let mut packet = Decoded::default();
            let mut layer = Layer::new("TLS", 0, (0, 0));
            let [client, server] = hellos(7);
            tls.handshake_records(0, &client[5..], 0, 0, &mut packet, &mut layer, false);
            let random = tls.client_random.clone();
            let [embedded, _] = hellos(9);
            let mut oversized = handshake_message(11, &vec![0; MAX_HANDSHAKE + embedded.len()]);
            let split = MAX_HANDSHAKE + 1;
            oversized[split..split + embedded.len() - 5].copy_from_slice(&embedded[5..]);
            for chunk in oversized[..3]
                .chunks(1)
                .chain(oversized[3..split].chunks(16_384))
            {
                tls.handshake_records(0, chunk, 0, 0, &mut packet, &mut layer, decrypted);
            }
            let mut tail = oversized[split..].to_vec();
            tail.extend_from_slice(if decrypted {
                &[24, 0, 0, 1, 0]
            } else {
                &server[5..]
            });
            tls.handshake_records(0, &tail, 0, 0, &mut packet, &mut layer, decrypted);
            assert!(
                tls.client_random == random,
                "a skipped payload replaced the client random"
            );
            // A complete message after the skipped bytes must still be read.
            if decrypted {
                assert!(tls.key_update[0].is_some());
            } else {
                assert!(tls.cipher.is_some());
                assert!(tls.tls13);
            }
        }
    }

    #[test]
    fn malformed_hellos_do_not_set_session_facts() {
        let mut tls = Tls::new((0, 0), Registry::new(), KeyLog::default());
        let mut packet = Decoded::default();
        let mut layer = Layer::new("TLS", 0, (0, 0));
        tls.handshake_records(
            0,
            &handshake_message(1, &[0; 34]),
            0,
            0,
            &mut packet,
            &mut layer,
            false,
        );
        assert!(tls.client_random.is_none());
        assert!(tls.client.is_none());
        assert!(packet.tags.contains(&"malformed"));
    }

    #[test]
    fn alpn_matchers_choose_registered_protocols() {
        use std::sync::{
            Arc,
            atomic::{AtomicUsize, Ordering},
        };
        for (alpn, expected) in [
            (Some("h2"), 1),
            (Some("http/1.1"), 2),
            (Some("http/1.0"), 3),
            (Some("custom"), 3),
            (None, 3),
        ] {
            let selected = Arc::new(AtomicUsize::new(0));
            let mut registry = Registry::new();
            for (name, id) in [("automatic", 3), ("custom_h2", 1), ("custom_http1", 2)] {
                let selected = selected.clone();
                registry.register(
                    name,
                    move |s| {
                        if id == 3
                            || (id == 1 && s.alpn == Some("h2"))
                            || (id == 2 && s.alpn == Some("http/1.1"))
                        {
                            Match::Yes
                        } else {
                            Match::No
                        }
                    },
                    move |_| {
                        selected.store(id, Ordering::Relaxed);
                        [Tiny, Tiny]
                    },
                );
            }
            // An outer explicit choice must not leak into plaintext selection.
            assert!(registry.choose(Transport::Tcp, "custom_http1"));
            let mut tls = Tls::new((40000, 443), registry, KeyLog::default());
            tls.alpn = alpn.map(str::to_owned);
            let mut packet = Decoded::default();
            tls.inner_data(0, b"\x01x", Place::default(), &mut packet);
            assert_eq!(selected.load(Ordering::Relaxed), expected, "{alpn:?}");
            assert_eq!(packet.info, "x");
        }
    }

    #[test]
    fn eight_unmatched_plaintext_bytes_reject_later_records() {
        for count in [7, 8] {
            let mut tls = Tls::new((40000, 443), Registry::default(), KeyLog::default());
            for byte in &b"banner!!"[..count] {
                let mut packet = Decoded::default();
                tls.inner_data(0, &[*byte], Place::default(), &mut packet);
                assert!(packet.layers.is_empty());
            }
            // A fresh prefix in the other direction can select HTTP until
            // the eighth unmatched byte rejects the entire conversation.
            let mut packet = Decoded::default();
            tls.inner_data(1, b"GET / HTTP/1.1\r\n\r\n", Place::default(), &mut packet);
            assert_eq!(packet.layers.is_empty(), count == 8);
        }
    }

    #[test]
    fn gaps_release_handshake_allocations() {
        let mut session = TlsSession::new((40000, 443), Registry::new(), KeyLog::default());
        for i in 0..2 {
            session.tls.hs_plain[i] = HandshakeState::Holding(vec![1; MAX_HANDSHAKE]);
            session.tls.hs_sealed[i] = HandshakeState::Holding(vec![2; MAX_HANDSHAKE]);
            session.lost(i != 0);
            assert!(matches!(session.tls.hs_plain[i], HandshakeState::Idle));
            assert!(matches!(session.tls.hs_sealed[i], HandshakeState::Idle));
        }
    }

    #[test]
    fn oversized_handshakes_release_their_allocation() {
        for decrypted in [false, true] {
            let mut tls = Tls::new((0, 0), Registry::new(), KeyLog::default());
            let mut packet = Decoded::default();
            let mut layer = Layer::new("TLS", 0, (0, 0));
            tls.handshake_records(
                0,
                &[11, 0xff, 0xff, 0xff],
                0,
                0,
                &mut packet,
                &mut layer,
                decrypted,
            );
            tls.handshake_records(
                0,
                &vec![0; MAX_HANDSHAKE],
                0,
                0,
                &mut packet,
                &mut layer,
                decrypted,
            );
            let held = if decrypted {
                &tls.hs_sealed[0]
            } else {
                &tls.hs_plain[0]
            };
            assert!(matches!(held, HandshakeState::Skipping(_)));
        }
    }
    /// HKDF-Expand-Label from TLS 1.3 (RFC 8446, 7.1), with an empty
    /// context, written here from the RFC with ring, apart from the
    /// rustls key schedule the reader uses.
    fn expand_label(secret: &[u8], label: &str, len: usize) -> Vec<u8> {
        struct Len(usize);
        impl ring::hkdf::KeyType for Len {
            fn len(&self) -> usize {
                self.0
            }
        }
        let prk = ring::hkdf::Prk::new_less_safe(ring::hkdf::HKDF_SHA256, secret);
        let full = format!("tls13 {label}");
        let info = [
            &(len as u16).to_be_bytes()[..],
            &[full.len() as u8],
            full.as_bytes(),
            &[0u8],
        ];
        let mut out = vec![0u8; len];
        prk.expand(&info, Len(len)).unwrap().fill(&mut out).unwrap();
        out
    }

    /// Seals one TLS_AES_128_GCM_SHA256 record with the key from `secret`.
    pub(in super::super) fn seal(secret: &[u8], seq: u64, kind: u8, plain: &[u8]) -> Vec<u8> {
        use ring::aead::{AES_128_GCM, Aad, LessSafeKey, Nonce, UnboundKey};
        let key = LessSafeKey::new(
            UnboundKey::new(&AES_128_GCM, &expand_label(secret, "key", 16)).unwrap(),
        );
        let iv: [u8; 12] = expand_label(secret, "iv", 12).try_into().unwrap();
        let mut inner = plain.to_vec();
        inner.push(kind);
        let len = inner.len() + 16;
        let header = [23, 3, 3, (len >> 8) as u8, len as u8];
        let mut nonce = iv;
        for (n, b) in nonce[4..].iter_mut().zip(seq.to_be_bytes()) {
            *n ^= b;
        }
        key.seal_in_place_append_tag(
            Nonce::assume_unique_for_key(nonce),
            Aad::from(header),
            &mut inner,
        )
        .unwrap();
        [&header[..], &inner].concat()
    }

    struct Tiny;
    impl fictionet::stdlib::codec::Decode for Tiny {
        type Item = Vec<u8>;
        type Error = std::convert::Infallible;
        const NAME: &'static str = "Tiny";
        fn capacity(&self) -> usize {
            256
        }
        fn decode(
            &mut self,
            input: &[u8],
            _: bool,
        ) -> Result<fictionet::stdlib::codec::Step<Vec<u8>>, Self::Error> {
            use fictionet::stdlib::codec::Step;
            let Some(&len) = input.first() else {
                return Ok(Step::Need);
            };
            let end = 1 + usize::from(len);
            Ok(match input.get(1..end) {
                Some(bytes) => Step::Item(bytes.to_vec(), end),
                None => Step::Need,
            })
        }
    }
    impl Present for Tiny {
        fn summary(item: &Vec<u8>) -> String {
            String::from_utf8_lossy(item).into_owned()
        }
        fn fields(_: &Vec<u8>, _: &[u8], _: &mut Layer) {}
    }

    pub(in super::super) fn handshake_message(kind: u8, body: &[u8]) -> Vec<u8> {
        let mut message = vec![
            kind,
            (body.len() >> 16) as u8,
            (body.len() >> 8) as u8,
            body.len() as u8,
        ];
        message.extend_from_slice(body);
        message
    }

    fn tls_user_protocol(alpn: Option<&str>, replacement: bool, http_builtins: bool) {
        let mut registry = if http_builtins {
            Registry::default()
        } else {
            let mut registry = Registry::new();
            registry.register_protocol(
                "tls",
                |s| {
                    if s.first.starts_with(&[22, 3]) {
                        Match::Yes
                    } else {
                        Match::No
                    }
                },
                |s, cx| {
                    Box::new(TlsSession::new(
                        s.ports,
                        cx.registry.clone(),
                        cx.keys.clone(),
                    ))
                },
            );
            registry
        };
        let expected_alpn = alpn.map(str::to_owned);
        registry.register(
            if replacement { "http1" } else { "tiny" },
            move |s| {
                if replacement {
                    return if s.alpn == Some("http/1.1") {
                        Match::Yes
                    } else {
                        Match::No
                    };
                }
                if s.ports != (40000, 9443) {
                    return Match::No;
                }
                if matches!(
                    expected_alpn.as_deref(),
                    Some("alpn-only" | "h2" | "http/1.1")
                ) {
                    return if s.alpn == expected_alpn.as_deref() {
                        Match::Yes
                    } else {
                        Match::No
                    };
                }
                if s.first.starts_with(b"\x05hello") {
                    assert_eq!(s.alpn, expected_alpn.as_deref());
                    Match::Yes
                } else if b"\x05hello".starts_with(s.first) {
                    Match::More
                } else {
                    Match::No
                }
            },
            |_| [Tiny, Tiny],
        );
        let keys = KeyLog::default();
        keys.extend(key_lines(7, 2, 1));
        let mut conversation = Conversation::new(40000, 9443, registry, keys);
        let mut offsets = [0; 2];
        let mut feed = |reverse: bool, record: &[u8]| {
            let i = usize::from(reverse);
            let mut packet = Decoded::default();
            conversation.data(
                reverse,
                record,
                Place {
                    stream_start: offsets[i],
                    offset: Some(0),
                    len: record.len(),
                    ..Place::default()
                },
                &mut packet,
            );
            offsets[i] += record.len() as u64;
            packet
        };
        let clear_record = |message: &[u8]| {
            let mut record = vec![22, 3, 3, (message.len() >> 8) as u8, message.len() as u8];
            record.extend_from_slice(message);
            record
        };
        let mut client = vec![3, 3];
        client.extend_from_slice(&[7; 32]);
        client.extend_from_slice(&[0, 0, 2, 0x13, 1, 1, 0, 0, 0]);
        feed(false, &clear_record(&handshake_message(1, &client)));
        let mut server = vec![3, 3];
        server.extend_from_slice(&[8; 32]);
        server.extend_from_slice(&[0, 0x13, 1, 0, 0, 6, 0, 43, 0, 2, 3, 4]);
        feed(true, &clear_record(&handshake_message(2, &server)));
        if let Some(alpn) = alpn {
            let mut extension = vec![
                0,
                16,
                0,
                (alpn.len() + 3) as u8,
                0,
                (alpn.len() + 1) as u8,
                alpn.len() as u8,
            ];
            extension.extend_from_slice(alpn.as_bytes());
            let mut body = (extension.len() as u16).to_be_bytes().to_vec();
            body.extend_from_slice(&extension);
            feed(true, &seal(&[2; 32], 0, 22, &handshake_message(8, &body)));
        }
        // Split the plaintext prefix across records to exercise deferred selection.
        feed(false, &seal(&[1; 32], 0, 23, b"\x05he"));
        let packet = feed(false, &seal(&[1; 32], 1, 23, b"llo"));
        assert!(packet.tags.contains(&"decrypted"));
        assert_eq!(packet.proto, "Tiny");
        assert_eq!(packet.info, "hello");
        assert_eq!(packet.extra.last().unwrap().1, b"\x05hello");
    }

    #[test]
    fn tls_selects_a_user_protocol_with_custom_alpn() {
        tls_user_protocol(Some("tiny"), false, true);
    }

    #[test]
    fn tls_selects_a_user_protocol_without_alpn() {
        tls_user_protocol(None, false, true);
    }

    #[test]
    fn tls_uses_a_user_replacement_for_http1() {
        tls_user_protocol(Some("http/1.1"), true, true);
    }

    #[test]
    fn tls_matchers_can_use_alpn_and_missing_http_hints_fall_back() {
        tls_user_protocol(Some("alpn-only"), false, true);
        for alpn in ["h2", "http/1.1"] {
            tls_user_protocol(Some(alpn), false, false);
            tls_user_protocol(Some(alpn), false, true);
        }
    }

    /// The plaintext records of a TLS 1.3 session's hellos, the client's
    /// with random `random` and the server's choosing
    /// TLS_AES_128_GCM_SHA256.
    fn hellos(random: u8) -> [Vec<u8>; 2] {
        let record = |message: Vec<u8>| {
            let mut record = vec![22, 3, 3, (message.len() >> 8) as u8, message.len() as u8];
            record.extend_from_slice(&message);
            record
        };
        let mut client = vec![3, 3];
        client.extend_from_slice(&[random; 32]);
        client.extend_from_slice(&[0, 0, 2, 0x13, 1, 1, 0, 0, 0]);
        let mut server = vec![3, 3];
        server.extend_from_slice(&[random.wrapping_add(1); 32]);
        server.extend_from_slice(&[0, 0x13, 1, 0, 0, 6, 0, 43, 0, 2, 3, 4]);
        [
            record(handshake_message(1, &client)),
            record(handshake_message(2, &server)),
        ]
    }

    fn session_record(session: &mut TlsSession, reverse: bool, record: &[u8]) {
        session.data(
            reverse,
            record,
            Place {
                len: record.len(),
                ..Place::default()
            },
            &mut Decoded::default(),
        );
    }

    fn open_session(keys: KeyLog, random: u8) -> TlsSession {
        let mut session = TlsSession::new((40000, 443), Registry::default(), keys);
        session_record(&mut session, false, &hellos(random)[0]);
        session_record(&mut session, true, &hellos(random)[1]);
        session
    }

    #[test]
    fn pending_secrets_with_the_same_random_are_authenticated_independently() {
        let keys = KeyLog::default();
        // A completed connection's log lines arrive before the next
        // connection's lines, with the same peer-chosen random.
        keys.extend(key_lines(7, 1, 2));
        keys.extend(key_lines(7, 3, 4));
        let mut real = open_session(keys.clone(), 7);
        let finished = handshake_message(20, &[0; 32]);
        session_record(&mut real, false, &seal(&[3; 32], 0, 22, &finished));
        assert!(!real.tls.unopened[0]);
        session_record(
            &mut real,
            false,
            &seal(&[4; 32], 0, 23, b"GET / HTTP/1.1\r\n\r\n"),
        );
        assert!(real.tls.inner.is_some());
        let mut earlier = open_session(keys, 7);
        session_record(
            &mut earlier,
            false,
            &seal(&[2; 32], 0, 23, b"GET / HTTP/1.1\r\n\r\n"),
        );
        assert!(earlier.tls.inner.is_some());
    }

    #[test]
    fn pending_secrets_lost_from_an_all_live_log_reach_the_affected_session() {
        let keys = KeyLog::new(std::num::NonZeroUsize::new(8).unwrap());
        keys.extend(key_lines(7, 1, 2));
        keys.extend(key_lines(9, 3, 4));
        let mut real = open_session(keys.clone(), 7);
        let mut other = open_session(keys.clone(), 9);
        keys.extend([key_lines(11, 5, 6).remove(0)]);
        let record = seal(&[1; 32], 0, 22, &handshake_message(20, &[0; 32]));
        let mut decoded = Decoded::default();
        real.data(
            false,
            &record,
            Place {
                len: record.len(),
                ..Place::default()
            },
            &mut decoded,
        );
        assert!(decoded.tls_key_losses.iter().any(|loss| {
            real.tls
                .live
                .as_ref()
                .is_some_and(|live| loss.session == live.session)
                && loss.lines > 0
        }));
        assert!(!decoded.tags.contains(&"decrypted"));
        let mut ended = Decoded::default();
        real.end(false, Termination::Reset, &mut ended);
        assert!(ended.tls_key_losses.is_empty(), "losses are delivered once");
        other.end(false, Termination::Reset, &mut ended);
        assert!(
            ended.tls_key_losses.is_empty(),
            "unaffected sessions report no loss"
        );
    }

    #[test]
    fn pending_secrets_of_a_live_session_survive_an_unclaimed_flood() {
        let keys = KeyLog::new(std::num::NonZeroUsize::new(8).unwrap());
        keys.extend(key_lines(7, 1, 2));
        let mut real = open_session(keys.clone(), 7);
        keys.extend((0..32).flat_map(|_| key_lines(9, 3, 4)));
        session_record(
            &mut real,
            false,
            &seal(&[2; 32], 0, 23, b"GET / HTTP/1.1\r\n\r\n"),
        );
        assert!(real.tls.inner.is_some());
    }

    #[test]
    fn ended_sessions_release_pending_secrets_for_eviction() {
        for ending in [Some(Termination::Fin), Some(Termination::Reset), None] {
            let keys = KeyLog::new(std::num::NonZeroUsize::new(8).unwrap());
            // The older live session must survive eviction in preference
            // to a newer session whose two directions have ended.
            keys.extend(key_lines(7, 1, 2));
            let mut live = open_session(keys.clone(), 7);
            keys.extend(key_lines(9, 3, 4));
            let mut ended = open_session(keys.clone(), 9);
            if let Some(ending) = ending {
                ended.end(false, ending, &mut Decoded::default());
                ended.end(true, ending, &mut Decoded::default());
            } else {
                drop(ended);
            }
            keys.extend((0..32).flat_map(|_| key_lines(11, 5, 6)));
            session_record(
                &mut live,
                false,
                &seal(&[2; 32], 0, 23, b"GET / HTTP/1.1\r\n\r\n"),
            );
            assert!(live.tls.inner.is_some());
        }
    }

    #[test]
    fn a_decoy_hello_cannot_remove_another_sessions_secrets() {
        for (decoy, server, forged) in [
            (false, false, false),
            (true, false, false),
            (true, true, false),
            (true, true, true),
        ] {
            let keys = KeyLog::default();
            keys.extend(key_lines(7, 1, 2));
            if decoy {
                let mut session = TlsSession::new((40000, 443), Registry::default(), keys.clone());
                session_record(&mut session, false, &hellos(7)[0]);
                if server {
                    session_record(&mut session, true, &hellos(7)[1]);
                }
                if forged {
                    session_record(
                        &mut session,
                        false,
                        &seal(&[8; 32], 0, 23, b"GET / HTTP/1.1\r\n\r\n"),
                    );
                    assert!(session.tls.inner.is_none());
                }
                session.end(false, Termination::Reset, &mut Decoded::default());
                session.end(true, Termination::Reset, &mut Decoded::default());
            }
            let mut real = open_session(keys, 7);
            session_record(
                &mut real,
                false,
                &seal(&[2; 32], 0, 23, b"GET / HTTP/1.1\r\n\r\n"),
            );
            assert!(
                real.tls.inner.is_some(),
                "decoy {decoy}, server {server}, forged {forged}"
            );
        }
    }

    #[test]
    fn a_tunneled_decoy_cannot_remove_another_sessions_secrets() {
        let keys = KeyLog::default();
        keys.extend(key_lines(7, 1, 2).into_iter().chain(key_lines(9, 3, 4)));
        let mut outer = open_session(keys.clone(), 9);
        session_record(&mut outer, false, &seal(&[4; 32], 0, 23, &hellos(7)[0]));
        assert!(outer.tls.inner.is_some());
        drop(outer);
        let mut real = open_session(keys, 7);
        session_record(
            &mut real,
            false,
            &seal(&[2; 32], 0, 23, b"GET / HTTP/1.1\r\n\r\n"),
        );
        assert!(real.tls.inner.is_some());
    }

    #[test]
    fn unclaimed_secrets_cannot_lock_out_later_sessions() {
        let keys = KeyLog::default();
        for n in 0u32..1100 {
            let mut lines = key_lines(7, 1, 2);
            for line in &mut lines {
                line.client_random[..4].copy_from_slice(&n.to_be_bytes());
            }
            keys.extend(lines);
        }
        keys.extend(key_lines(9, 3, 4));
        let mut real = open_session(keys, 9);
        session_record(
            &mut real,
            false,
            &seal(&[4; 32], 0, 23, b"GET / HTTP/1.1\r\n\r\n"),
        );
        assert!(real.tls.inner.is_some());
    }

    #[test]
    fn authentication_retires_only_the_lines_used_and_keeps_live_keys() {
        let keys = KeyLog::default();
        keys.extend(key_lines(7, 1, 2));
        let mut real = open_session(keys.clone(), 7);
        let payload = b"GET / HTTP/1.1\r\n\r\n";
        session_record(
            &mut real,
            false,
            &seal(&[1; 32], 0, 22, &handshake_message(20, &[0; 32])),
        );
        session_record(&mut real, false, &seal(&[2; 32], 0, 23, payload));
        assert!(real.tls.inner.is_some());
        assert_eq!(
            keys.read_new(&[7; 32], &mut Seen::default(), |lines| lines.len()),
            Some(2)
        );
        // New lines with the same random do not belong to this session.
        keys.extend(key_lines(7, 3, 4));
        drop(real);
        let mut replacement = open_session(keys.clone(), 7);
        session_record(&mut replacement, false, &seal(&[4; 32], 0, 23, payload));
        assert!(replacement.tls.inner.is_some());
        // Eviction of pending lines cannot invalidate derived keys.
        keys.extend((0..4097).map(|_| key_lines(9, 5, 6).remove(0)));
        session_record(&mut replacement, false, &seal(&[4; 32], 1, 23, payload));
        assert_eq!(replacement.tls.inner_offsets[0], (payload.len() * 2) as u64);
    }

    /// The session's handshake and application secrets in each direction.
    fn key_lines(random: u8, handshake: u8, traffic: u8) -> Vec<KeyLine> {
        [
            "CLIENT_HANDSHAKE_TRAFFIC_SECRET",
            "CLIENT_TRAFFIC_SECRET_0",
            "SERVER_HANDSHAKE_TRAFFIC_SECRET",
            "SERVER_TRAFFIC_SECRET_0",
        ]
        .into_iter()
        .map(|label| KeyLine {
            label: label.into(),
            client_random: vec![random; 32],
            secret: vec![
                if label.contains("HANDSHAKE") {
                    handshake
                } else {
                    traffic
                };
                32
            ],
        })
        .collect()
    }

    /// A registry with the built-ins and "tiny", chosen for a stream that
    /// starts with a five-byte "hello" message.
    fn with_tiny(mut registry: Registry) -> Registry {
        registry.register(
            "tiny",
            |s| {
                if s.first.starts_with(b"\x05hello") {
                    Match::Yes
                } else if b"\x05hello".starts_with(s.first) {
                    Match::More
                } else {
                    Match::No
                }
            },
            |_| [Tiny, Tiny],
        );
        registry
    }

    /// A conversation fed one record at a time, each its own packet.
    struct Records {
        conversation: Conversation,
        offsets: [u64; 2],
    }

    impl Records {
        fn new(registry: Registry, keys: KeyLog) -> Records {
            Records {
                conversation: Conversation::new(40000, 443, registry, keys),
                offsets: [0; 2],
            }
        }

        /// What the packet carrying `record` decoded to.
        fn feed(&mut self, reverse: bool, record: &[u8]) -> Decoded {
            let i = usize::from(reverse);
            let mut packet = Decoded::default();
            let place = Place {
                stream_start: self.offsets[i],
                offset: Some(0),
                len: record.len(),
                ..Place::default()
            };
            self.conversation.data(reverse, record, place, &mut packet);
            self.offsets[i] += record.len() as u64;
            packet
        }
    }

    /// TLS inside TLS: the inner session reads the same capture's keys, so
    /// what it carries is decrypted too.
    #[test]
    fn tls_inside_tls_is_decrypted_with_the_captures_keys() {
        let keys = KeyLog::default();
        keys.extend(key_lines(7, 2, 1).into_iter().chain(key_lines(9, 4, 3)));
        let mut records = Records::new(with_tiny(Registry::default()), keys);
        let [client, server] = hellos(7);
        records.feed(false, &client);
        records.feed(true, &server);
        let [client, server] = hellos(9);
        records.feed(false, &seal(&[1; 32], 0, 23, &client));
        records.feed(true, &seal(&[1; 32], 0, 23, &server));
        let inner = seal(&[3; 32], 0, 23, b"\x05hello");
        let packet = records.feed(false, &seal(&[1; 32], 1, 23, &inner));
        assert_eq!(packet.proto, "Tiny");
        assert_eq!(packet.info, "hello");
    }

    /// Keys that reach the capture's log after a session began are found
    /// at its next encrypted record.
    #[test]
    fn keys_added_after_the_handshake_reach_the_open_session() {
        let keys = KeyLog::default();
        let mut records = Records::new(with_tiny(Registry::default()), keys.clone());
        let [client, server] = hellos(7);
        records.feed(false, &client);
        records.feed(true, &server);
        let early = records.feed(true, &seal(&[1; 32], 0, 23, b"\x05early"));
        assert!(!early.tags.contains(&"decrypted"));
        keys.extend(key_lines(7, 2, 1));
        let packet = records.feed(false, &seal(&[1; 32], 0, 23, b"\x05hello"));
        assert!(packet.tags.contains(&"decrypted"));
        assert_eq!(packet.info, "hello");
    }

    #[test]
    fn keys_added_after_a_failed_search_reach_each_direction() {
        for reverse in [false, true] {
            let keys = KeyLog::default();
            keys.extend(key_lines(7, 1, 2));
            let mut records = Records::new(with_tiny(Registry::default()), keys.clone());
            let [client, server] = hellos(7);
            records.feed(false, &client);
            records.feed(true, &server);
            let record = seal(&[4; 32], 0, 23, b"\x05hello");
            assert!(!records.feed(reverse, &record).tags.contains(&"decrypted"));
            keys.extend(key_lines(7, 3, 4));
            assert!(records.feed(reverse, &record).tags.contains(&"decrypted"));
        }
    }

    #[test]
    fn application_secrets_work_without_the_handshake_secret() {
        let keys = KeyLog::default();
        keys.extend([KeyLine {
            label: SECRET_LABELS[0][1].into(),
            client_random: vec![7; 32],
            secret: vec![2; 32],
        }]);
        let mut session = open_session(keys, 7);
        session_record(
            &mut session,
            false,
            &seal(&[1; 32], 0, 22, &handshake_message(20, &[0; 32])),
        );
        assert!(session.tls.keys[0].is_none());
        session_record(
            &mut session,
            false,
            &seal(&[2; 32], 0, 23, b"GET / HTTP/1.1\r\n\r\n"),
        );
        assert!(session.tls.inner.is_some());
    }

    #[test]
    fn partial_handshakes_append_without_reallocating_the_held_prefix() {
        for decrypted in [false, true] {
            let mut tls = Tls::new((0, 0), Registry::new(), KeyLog::default());
            let held = if decrypted {
                &mut tls.hs_sealed[0]
            } else {
                &mut tls.hs_plain[0]
            };
            let buffer = Vec::with_capacity(MAX_HANDSHAKE);
            let allocation = buffer.as_ptr();
            *held = HandshakeState::Holding(buffer);
            let mut certificate = vec![0; 4096];
            certificate[..6].copy_from_slice(&[0, 15, 253, 0, 15, 250]);
            let message = handshake_message(11, &certificate);
            for (i, byte) in message.iter().enumerate() {
                let mut packet = Decoded::default();
                let mut layer = Layer::new("TLS", 0, (0, 1));
                let names =
                    tls.handshake_records(0, &[*byte], 0, 0, &mut packet, &mut layer, decrypted);
                let held = if decrypted {
                    &tls.hs_sealed[0]
                } else {
                    &tls.hs_plain[0]
                };
                if i + 1 < message.len() {
                    let HandshakeState::Holding(held) = held else {
                        panic!("incomplete message was not held");
                    };
                    assert_eq!(held.as_ptr(), allocation);
                    assert_eq!(held.len(), i + 1);
                } else {
                    assert!(matches!(held, HandshakeState::Idle));
                    assert_eq!(names, ["Certificate"]);
                    assert_eq!(packet.extra[0].1, message);
                }
            }
        }
    }

    fn next_secret(secret: &[u8]) -> Vec<u8> {
        expand_label(secret, "traffic upd", 32)
    }

    /// After a KeyUpdate, the next records use the new key from sequence
    /// number 0, and the old key opens nothing more. The decoder holds one
    /// application key, however many KeyUpdates come.
    #[test]
    fn a_key_update_replaces_the_key() {
        let (hs, app) = ([2u8; 32], [1u8; 32]);
        let keys = KeyLog::default();
        keys.extend(key_lines(7, hs[0], app[0]));
        let mut tls = Tls {
            tls13: true,
            cipher: Some(0x1301),
            client_random: Some(vec![7; 32]),
            client: Some(0),
            ..Tls::new((0, 0), Registry::new(), keys)
        };
        let mut at = 0u64;
        let mut feed = |tls: &mut Tls, record: &[u8]| {
            let mut d = Decoded::default();
            let mut dir = Observed::new(protocols::TlsRecords::default());
            let place = Place {
                stream_start: at,
                buf: 0,
                offset: Some(0),
                len: record.len(),
            };
            at += record.len() as u64;
            dir.data_with(record, place, &mut d, |item, raw, start, place, d| {
                tls.present_record(0, item, raw, start, place, d)
            });
            d.tags.contains(&"decrypted")
        };
        const KEY_UPDATE: [u8; 5] = [24, 0, 0, 1, 0];
        assert!(
            feed(&mut tls, &seal(&hs, 0, 22, &[20, 0, 0, 0])),
            "the handshake key opens"
        );
        assert!(
            feed(&mut tls, &seal(&app, 0, 22, &KEY_UPDATE)),
            "then the application key"
        );
        // The old key, at the next sequence number, opens nothing more.
        for seq in 1..1000 {
            assert!(!feed(&mut tls, &seal(&app, seq, 22, &KEY_UPDATE)));
        }
        let mut secret = next_secret(&app);
        for _ in 0..100 {
            assert!(feed(&mut tls, &seal(&secret, 0, 22, &KEY_UPDATE)));
            secret = next_secret(&secret);
        }
        assert!(feed(&mut tls, &seal(&secret, 0, 23, b"hello")));
        assert_eq!(
            tls.keys[0].as_ref().unwrap().phase,
            TrafficPhase::Application
        );
    }

    /// A record opens only under its own direction's key in use and at its
    /// own sequence number: a copy of an earlier record, a record ahead of
    /// its number, or one of the other direction opens nothing and leaves
    /// the number as it was. A KeyUpdate moves only its own direction to
    /// the next key; the other goes on under its key.
    #[test]
    fn records_open_only_at_their_own_number_and_key() {
        let secrets = [([2u8; 32], [1u8; 32]), ([4u8; 32], [3u8; 32])];
        let keys = KeyLog::default();
        keys.extend(
            SECRET_LABELS
                .into_iter()
                .zip(secrets)
                .flat_map(|(labels, (hs, app))| {
                    labels
                        .into_iter()
                        .zip([hs, app])
                        .map(|(label, secret)| KeyLine {
                            label: label.into(),
                            client_random: vec![7; 32],
                            secret: secret.to_vec(),
                        })
                }),
        );
        let mut tls = Tls {
            tls13: true,
            cipher: Some(0x1301),
            client_random: Some(vec![7; 32]),
            client: Some(0),
            ..Tls::new((0, 0), Registry::new(), keys)
        };
        let mut at = [0u64; 2];
        let mut feed = |tls: &mut Tls, i: usize, record: &[u8]| {
            let mut d = Decoded::default();
            let mut dir = Observed::new(protocols::TlsRecords::default());
            let place = Place {
                stream_start: at[i],
                buf: 0,
                offset: Some(0),
                len: record.len(),
            };
            at[i] += record.len() as u64;
            dir.data_with(record, place, &mut d, |item, raw, start, place, d| {
                tls.present_record(i, item, raw, start, place, d)
            });
            d.tags.contains(&"decrypted")
        };
        const FINISHED: [u8; 4] = [20, 0, 0, 0];
        const KEY_UPDATE: [u8; 5] = [24, 0, 0, 1, 0];
        for (i, (hs, app)) in secrets.iter().enumerate() {
            let hello = seal(hs, 0, 22, &FINISHED);
            assert!(feed(&mut tls, i, &hello));
            assert!(!feed(&mut tls, i, &hello), "a copy of the record before");
            assert!(!feed(&mut tls, i, &seal(hs, 2, 22, &FINISHED)), "ahead");
            assert!(feed(&mut tls, i, &seal(hs, 1, 22, &FINISHED)));
            assert!(!feed(&mut tls, i, &seal(app, 1, 23, b"x")), "ahead");
            assert!(feed(&mut tls, i, &seal(app, 0, 23, b"x")));
            assert!(!feed(&mut tls, i, &seal(app, 0, 23, b"x")), "a copy");
            let (theirs, _) = secrets[1 - i];
            assert!(!feed(&mut tls, i, &seal(&theirs, 1, 22, &FINISHED)));
        }
        // The client updates its key; the server's stays as it was.
        let (_, client) = secrets[0];
        let (_, server) = secrets[1];
        assert!(feed(&mut tls, 0, &seal(&client, 1, 22, &KEY_UPDATE)));
        assert!(!feed(&mut tls, 0, &seal(&client, 2, 23, b"x")), "old key");
        assert!(feed(&mut tls, 0, &seal(&next_secret(&client), 0, 23, b"x")));
        assert!(feed(&mut tls, 1, &seal(&server, 1, 23, b"x")));
        assert!(feed(&mut tls, 1, &seal(&server, 2, 22, &KEY_UPDATE)));
        assert!(feed(&mut tls, 1, &seal(&next_secret(&server), 0, 23, b"x")));
        assert!(feed(&mut tls, 0, &seal(&next_secret(&client), 1, 23, b"x")));
    }

    /// The decrypted stream carries only what an endpoint takes as
    /// application data: records of that content type under an application
    /// key. Application data under the handshake key, and a protected
    /// record of another content type, open but are refused by an
    /// endpoint, so the protocol inside never reads them.
    #[test]
    fn only_application_data_reaches_the_decrypted_stream() {
        let (hs, app) = ([2u8; 32], [1u8; 32]);
        let keys = KeyLog::default();
        keys.extend(key_lines(7, hs[0], app[0]));
        let mut registry = Registry::new();
        registry.register("tiny", |_| Match::Yes, |_| [Tiny, Tiny]);
        let mut tls = Tls {
            tls13: true,
            cipher: Some(0x1301),
            client_random: Some(vec![7; 32]),
            client: Some(0),
            ..Tls::new((40000, 443), registry, keys)
        };
        let mut at = 0u64;
        // What the protocol inside showed for the record, and the packet.
        let mut feed = |tls: &mut Tls, record: &[u8]| {
            let mut d = Decoded::default();
            let mut dir = Observed::new(protocols::TlsRecords::default());
            let place = Place {
                stream_start: at,
                buf: 0,
                offset: Some(0),
                len: record.len(),
            };
            at += record.len() as u64;
            dir.data_with(record, place, &mut d, |item, raw, start, place, d| {
                tls.present_record(0, item, raw, start, place, d)
            });
            assert!(d.tags.contains(&"decrypted"), "{d:?}");
            let inside: Vec<String> = d
                .layers
                .iter()
                .filter(|l| l.name == "Tiny")
                .map(|l| l.summary.clone())
                .collect();
            (inside, d)
        };
        let (inside, refused) = feed(&mut tls, &seal(&hs, 0, 23, b"\x01h"));
        assert!(inside.is_empty(), "{inside:?}");
        assert!(refused.tags.contains(&"malformed"));
        feed(&mut tls, &seal(&hs, 1, 22, &[20, 0, 0, 0]));
        let (inside, refused) = feed(&mut tls, &seal(&app, 0, 24, b"\x01c"));
        assert!(inside.is_empty(), "{inside:?}");
        assert!(refused.tags.contains(&"malformed"));
        let (inside, _) = feed(&mut tls, &seal(&app, 1, 23, b"\x01a"));
        assert_eq!(inside, ["a"]);
    }

    #[test]
    fn tls_and_selection_driver_use_the_public_registry() {
        use fictionet::stdlib::dissect::{Decoded, Place, Registry};
        let mut registry = Registry::default();
        super::TlsSession::register(&mut registry);
        let mut conversation =
            fictionet::stdlib::dissect::Conversation::new(40000, 443, registry, KeyLog::default());
        let mut packet = Decoded::default();
        let record = [22, 3, 3, 0, 4, 20, 0, 0, 0];
        conversation.data(false, &record[..3], Place::default(), &mut packet);
        assert!(conversation.waiting(false));
        conversation.data(
            false,
            &record[3..],
            Place {
                stream_start: 3,
                ..Place::default()
            },
            &mut packet,
        );
        assert_eq!(packet.proto, "TLS");
        assert_eq!(packet.info, "Finished");
        assert_eq!(packet.layers[0].range, (0, record.len()));
        assert_eq!(packet.extra[0].1, record);
        assert!(!conversation.waiting(false));
        conversation.lost(false);
        assert!(format!("{packet:?}").contains("Finished"));
    }
}
