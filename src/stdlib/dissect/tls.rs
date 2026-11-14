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


/// One TLS connection: what its hellos said, and its keys.
struct Tls {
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
    /// Copies the session state without opening records or consuming output.
    #[doc(hidden)]
    pub fn snapshot(&self) -> TlsSnapshot {
        let tls = &self.tls;
        TlsSnapshot {
            ports: tls.ports,
            client_random: tls.client_random.clone(),
            client: tls.client,
            sni: tls.sni.clone(),
            cipher: tls.cipher,
            tls13: tls.tls13,
            alpn: tls.alpn.clone(),
            keys: std::array::from_fn(|i| {
                tls.keys[i].as_ref().map(|key| TrafficSnapshot {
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
        self.seq = 0;
    }

    fn open(&mut self, body: &[u8]) -> Option<(u8, Vec<u8>, bool)> {
        let opened = open_with(&mut self.key, self.seq, body);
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
                            TrafficPhase::Application
                        } else {
                            return None;
                        };
                        let mut key = DirKeys::new(suite, &entry.line.secret, phase)?;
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
                        match inner {
                            22 => {
                                let mut hl =
                                    Layer::new("TLS handshake (decrypted)", pb, (0, plain.len()));
                                let names =
                                    self.handshake_records(i, &plain, pb, 0, d, &mut hl, true);
                                // A KeyUpdate counts only under the application key.
                                let update_dir = i;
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

