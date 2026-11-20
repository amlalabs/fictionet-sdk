//! The client handshake a TLS 1.3 dispatcher would run, written from
//! RFC 8446 for this harness, on the same engine record path as the
//! server. Every alert in the log says whether the engine or this
//! harness decided it.

use super::der::{self, PublicKey, Refusal};
use super::keys::{HashKind, Offered, Signer, Suite, offer, random, suite};
use super::link::{Fed, Key, Link, Message};
use super::parse;
use super::server::{App, Outcome};
use super::wire::{
    CLIENT_CONTEXT, RETRY_RANDOM, SERVER_CONTEXT, VERIFY_SCHEMES, algorithms, certificate,
    certificate_verify, entries, entry_extensions, extension, find, leaf, message, vector,
};
use fictionet_engine_tls::control::Side;
use fictionet_engine_tls::handshake::Epoch;
use fictionet_proto_tls::body::{Body, Certificate, ServerHello};
use fictionet_proto_tls::tls::{Cookie, KeyShare, RetryKeyShare, SelectedPsk, SelectedVersion};
use std::net::TcpStream;
use std::sync::Mutex;
use std::time::Instant;

/// A ticket the client received (RFC 8446 section 4.6.1).
pub struct Ticket {
    identity: Vec<u8>,
    psk: Vec<u8>,
    hash: HashKind,
    age_add: u32,
    received: Instant,
}

/// The client's configuration, shared by its connections.
pub struct Config {
    /// Cipher suites in preference order.
    pub suites: Vec<u16>,
    /// Named groups in preference order; the first gets a key share.
    pub groups: Vec<u16>,
    /// The server name to send, if any.
    pub server_name: Option<String>,
    /// A certificate chain and key for client authentication.
    pub credential: Option<(Vec<Vec<u8>>, Signer)>,
    /// Offer the newest ticket.
    pub resume: bool,
    /// What happens to application data.
    pub app: App,
    /// Send "hello" once connected.
    pub writes_first: bool,
    /// Send `close_notify` once connected and the first write is done.
    pub shuts_down: bool,
    /// Send GREASE values (RFC 8701 section 3).
    pub grease: Grease,
    /// Received tickets, oldest first.
    pub tickets: Mutex<Vec<Ticket>>,
}

impl Config {
    /// A configuration with the default suites and groups.
    pub fn new() -> Self {
        Self {
            suites: vec![0x1301, 0x1302, 0x1303],
            groups: vec![0x001d, 0x0017, 0x0018],
            server_name: None,
            credential: None,
            resume: false,
            app: App::Echo,
            writes_first: false,
            shuts_down: false,
            grease: Grease::Off,
            tickets: Mutex::new(Vec::new()),
        }
    }
}

/// Whether the client's `ClientHello` carries GREASE values.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Grease {
    /// No GREASE.
    Off,
    /// One GREASE value in each list RFC 8701 section 2 names, an empty and
    /// a one-byte GREASE extension, and a GREASE key share; the same values
    /// in a second `ClientHello` (section 3).
    On,
}

/// RFC 8701 section 2: GREASE cipher suite, group, extension, version and
/// signature algorithm values, and a PSK mode.
const GREASE_SUITE: u16 = 0x0a0a;
const GREASE_GROUP: u16 = 0x1a1a;
const GREASE_EXTENSIONS: [u16; 2] = [0x2a2a, 0x3a3a];
const GREASE_VERSION: u16 = 0x4a4a;
const GREASE_SCHEME: u16 = 0x5a5a;
const GREASE_MODE: u8 = 0x0b;

/// `ids` as a byte list, with `grease` in front when GREASE is on.
fn listed(ids: &[u16], grease: Grease, value: u16) -> Vec<u8> {
    let mut bytes = Vec::new();
    if grease == Grease::On {
        bytes.extend_from_slice(&value.to_be_bytes());
    }
    bytes.extend(ids.iter().flat_map(|id| id.to_be_bytes()));
    bytes
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Phase {
    ServerHello,
    EncryptedExtensions,
    CertificateOrRequest,
    Certificate,
    CertificateVerify,
    Finished,
    Connected,
}

/// One offered key share: group, secret and public value.
struct Share {
    group: u16,
    secret: Offered,
    public: Vec<u8>,
}

/// The ticket a hello offers.
struct Offer {
    identity: Vec<u8>,
    age: u32,
    psk: Vec<u8>,
    hash: HashKind,
}

struct Client<'c> {
    config: &'c Config,
    link: Link,
    phase: Phase,
    random: [u8; 32],
    session: [u8; 32],
    shares: Vec<Share>,
    offer: Option<Offer>,
    cookie: Option<Vec<u8>>,
    retry: Option<(u16, u16)>,
    transcript: Vec<u8>,
    suite: Option<Suite>,
    psk: Option<Vec<u8>>,
    shared: Vec<u8>,
    read_handshake: Vec<u8>,
    write_handshake: Vec<u8>,
    write_application: Vec<u8>,
    read_application: Vec<u8>,
    resumption: Vec<u8>,
    read_tag: bool,
    ccs_sent: bool,
    requested: Option<(Vec<u8>, Vec<u16>)>,
    server_key: Option<PublicKey>,
    key_update_owed: bool,
    outcome: Outcome,
}

/// Run one client connection.
pub fn connect(stream: TcpStream, config: &Config) -> Outcome {
    let mut client_random = [0; 32];
    random(&mut client_random);
    let mut session = [0; 32];
    random(&mut session);
    let mut client = Client {
        config,
        link: Link::new(stream, Side::Client),
        phase: Phase::ServerHello,
        random: client_random,
        session,
        shares: Vec::new(),
        offer: None,
        cookie: None,
        retry: None,
        transcript: Vec::new(),
        suite: None,
        psk: None,
        shared: Vec::new(),
        read_handshake: Vec::new(),
        write_handshake: Vec::new(),
        write_application: Vec::new(),
        read_application: Vec::new(),
        resumption: Vec::new(),
        read_tag: false,
        ccs_sent: false,
        requested: None,
        server_key: None,
        key_update_owed: false,
        outcome: Outcome::default(),
    };
    client.first_hello();
    while !client.link.ended {
        let Some(wire) = client.link.read_record() else {
            client.link.transport_end();
            break;
        };
        match client.link.feed(wire) {
            Fed::Taken => client.application(),
            Fed::Messages(messages) => {
                for message in messages {
                    if let Err(alert) = client.message(&message) {
                        client.link.fail(alert, "harness");
                    }
                    if client.link.ended {
                        break;
                    }
                }
            }
            Fed::Ended => break,
        }
    }
    let phase = client.phase;
    // protocol_version before any ServerHello: the peer speaks only TLS
    // 1.2 or older (RFC 8446 appendix D).
    if phase == Phase::ServerHello && client.retry.is_none() && client.link.peer_alert == Some(70) {
        client.outcome.legacy = true;
    }
    let mut outcome = client.outcome;
    outcome.peer_closed = client.link.peer_closed;
    outcome.failed = client.link.failed;
    outcome.log.append(&mut client.link.finish());
    outcome.log.push(format!("phase {phase:?}"));
    outcome
}

/// The extension types this client's `ClientHello` can carry.
const OFFERED: [u16; 8] = [0, 10, 13, 41, 43, 44, 45, 51];

/// Extension types RFC 8446 section 4.2 places, among those this client
/// offers, in `ServerHello` and in `HelloRetryRequest`.
const IN_SERVER_HELLO: [u16; 3] = [41, 43, 51];
const IN_RETRY: [u16; 3] = [43, 44, 51];
/// Those allowed in `EncryptedExtensions` (section 4.2 table).
const IN_ENCRYPTED_EXTENSIONS: [u16; 2] = [0, 10];

impl Client<'_> {
    /// Section 4.2: an extension the client did not offer is
    /// `unsupported_extension`; one it offered but not allowed here is
    /// `illegal_parameter`. Unknown types the client never sends are never
    /// expected in a server's response, so they are unsupported too.
    fn allowed(&mut self, entries: &[(u16, Vec<u8>)], here: &[u16], name: &str) -> Result<(), u8> {
        for (kind, _) in entries {
            let alert = if !OFFERED.contains(kind) {
                110
            } else if !here.contains(kind) {
                47
            } else {
                continue;
            };
            self.outcome
                .log
                .push(format!("extension {kind} refused in {name}"));
            return Err(alert);
        }
        Ok(())
    }

    fn message(&mut self, message: &Message) -> Result<(), u8> {
        let wire = &message.wire;
        let body = &wire[4..];
        match (self.phase, message.body) {
            (Phase::ServerHello, Body::ServerHello(hello)) => self.server_hello(wire, &hello),
            (Phase::EncryptedExtensions, Body::EncryptedExtensions(block)) => {
                let found = entries(body, block)?;
                self.encrypted_extensions(wire, &found)
            }
            (Phase::CertificateOrRequest, Body::CertificateRequest(request)) => {
                let context = request.context.of(body).unwrap().to_vec();
                let found = entries(body, request.extensions)?;
                self.certificate_request(wire, context, &found)
            }
            (Phase::CertificateOrRequest | Phase::Certificate, Body::Certificate(found)) => {
                self.certificate(wire, &found)
            }
            (Phase::CertificateVerify, Body::CertificateVerify(verify)) => {
                let signature = verify.signature.of(body).unwrap().to_vec();
                self.certificate_verify(wire, verify.algorithm, &signature)
            }
            (Phase::Finished, Body::Finished(span)) => {
                let verify_data = span.of(body).unwrap().to_vec();
                self.finished(wire, &verify_data)
            }
            (Phase::Connected, Body::NewSessionTicket(ticket)) => {
                // Section 4.6.1: unknown ticket extensions are ignored, but
                // the block may not repeat a type (section 4.2).
                entries(body, ticket.extensions)?;
                let nonce = ticket.nonce.of(body).unwrap().to_vec();
                let identity = ticket.ticket.of(body).unwrap().to_vec();
                self.new_session_ticket(ticket.age_add, &nonce, identity);
                Ok(())
            }
            (Phase::Connected, Body::KeyUpdate(request)) => self.key_update(request),
            // Section 4: any other message here is unexpected.
            _ => Err(10),
        }
    }

    const fn suite(&self) -> Suite {
        self.suite.unwrap()
    }

    fn digest(&self) -> Vec<u8> {
        self.suite().hash.digest(&self.transcript)
    }

    fn first_hello(&mut self) {
        let group = self.config.groups[0];
        let (secret, public) = offer(group).expect("a group the client can offer");
        self.shares = vec![Share {
            group,
            secret,
            public,
        }];
        if self.config.resume {
            let tickets = self.config.tickets.lock().unwrap();
            if let Some(ticket) = tickets.last() {
                let age = u32::try_from(ticket.received.elapsed().as_millis()).unwrap_or(u32::MAX);
                self.offer = Some(Offer {
                    identity: ticket.identity.clone(),
                    age: age.wrapping_add(ticket.age_add),
                    psk: ticket.psk.clone(),
                    hash: ticket.hash,
                });
            }
        }
        let hello = self.hello(&[]);
        self.transcript.clone_from(&hello);
        let first = hello.clone();
        self.link.update(|snap| snap.first_hello = Some(first));
        self.link.send_handshake(&hello);
    }

    /// The `ClientHello`, its PSK binder over `prefix` (section 4.2.11.2).
    fn hello(&self, prefix: &[u8]) -> Vec<u8> {
        let grease = self.config.grease;
        let mut extensions = Vec::new();
        if grease == Grease::On {
            extensions.extend_from_slice(&extension(GREASE_EXTENSIONS[0], &[]));
        }
        if let Some(name) = &self.config.server_name {
            let mut entry = vec![0];
            entry.extend_from_slice(&vector(2, name.as_bytes()));
            extensions.extend_from_slice(&extension(0, &vector(2, &entry)));
        }
        let groups = listed(&self.config.groups, grease, GREASE_GROUP);
        extensions.extend_from_slice(&extension(10, &vector(2, &groups)));
        let schemes = listed(&VERIFY_SCHEMES, grease, GREASE_SCHEME);
        extensions.extend_from_slice(&extension(13, &vector(2, &schemes)));
        let versions = listed(&[0x0304], grease, GREASE_VERSION);
        extensions.extend_from_slice(&extension(43, &vector(1, &versions)));
        if let Some(cookie) = &self.cookie {
            extensions.extend_from_slice(&extension(44, &vector(2, cookie)));
        }
        let modes = if grease == Grease::On {
            vec![GREASE_MODE, 1]
        } else {
            vec![1]
        };
        extensions.extend_from_slice(&extension(45, &vector(1, &modes)));
        let mut shares = Vec::new();
        // RFC 8701 section 3: a GREASE share has a single-byte key_exchange;
        // a second ClientHello holds only the requested share (RFC 8446
        // section 4.1.2).
        if grease == Grease::On && self.retry.is_none() {
            shares.extend_from_slice(&GREASE_GROUP.to_be_bytes());
            shares.extend_from_slice(&vector(2, &[0]));
        }
        for share in &self.shares {
            shares.extend_from_slice(&share.group.to_be_bytes());
            shares.extend_from_slice(&vector(2, &share.public));
        }
        extensions.extend_from_slice(&extension(51, &vector(2, &shares)));
        if grease == Grease::On {
            extensions.extend_from_slice(&extension(GREASE_EXTENSIONS[1], &[0]));
        }
        // Section 4.2.11: pre_shared_key is the last extension.
        if let Some(offer) = &self.offer {
            let mut identities = vector(2, &offer.identity);
            identities.extend_from_slice(&offer.age.to_be_bytes());
            let mut data = vector(2, &identities);
            data.extend_from_slice(&vector(2, &vector(1, &vec![0; offer.hash.len()])));
            extensions.extend_from_slice(&extension(41, &data));
        }
        let mut body = vec![3, 3];
        body.extend_from_slice(&self.random);
        body.extend_from_slice(&vector(1, &self.session));
        let suites = listed(&self.config.suites, grease, GREASE_SUITE);
        body.extend_from_slice(&vector(2, &suites));
        body.extend_from_slice(&vector(1, &[0]));
        body.extend_from_slice(&vector(2, &extensions));
        let mut hello = message(1, &body);
        if let Some(offer) = &self.offer {
            let length = offer.hash.len();
            let truncated = hello.len() - (2 + 1 + length);
            let mut transcript = prefix.to_vec();
            transcript.extend_from_slice(&hello[..truncated]);
            let binder = offer
                .hash
                .binder(&offer.psk, false, &offer.hash.digest(&transcript));
            let end = hello.len();
            hello[end - length..].copy_from_slice(&binder);
        }
        hello
    }

    /// The version checks of a `ServerHello` or `HelloRetryRequest`; gives its
    /// extensions.
    fn hello_version(
        &mut self,
        body: &[u8],
        hello: &ServerHello,
    ) -> Result<Vec<(u16, Vec<u8>)>, u8> {
        // Appendix D.5: a hello with legacy_version 0x0300 is refused;
        // otherwise the field is ignored (section 4.2.1).
        if hello.legacy_version == 0x0300 {
            return Err(70);
        }
        // Section 4.1.3: the echoed session and the null compression.
        if hello.session.of(body) != Some(&self.session[..]) || hello.compression != 0 {
            return Err(47);
        }
        // Section 4.1.3: without supported_versions it is TLS 1.2 or
        // older, which this client does not offer.
        let Some(block) = hello.extensions else {
            self.outcome.legacy = true;
            return Err(70);
        };
        let found = entries(body, block)?;
        let Some(version) = find(&found, 43) else {
            self.outcome.legacy = true;
            return Err(70);
        };
        parse::<SelectedVersion>(version).map_err(|_| 47u8)?;
        Ok(found)
    }

    fn server_hello(&mut self, wire: &[u8], hello: &ServerHello) -> Result<(), u8> {
        let body = &wire[4..];
        let found = self.hello_version(body, hello)?;
        // Section 4.1.3: a suite the client offered; after a retry, the same.
        let Some(selected) =
            suite(hello.suite).filter(|_| self.config.suites.contains(&hello.suite))
        else {
            return Err(47);
        };
        if hello.random.of(body) == Some(&RETRY_RANDOM[..]) {
            return self.retry(wire, selected, &found);
        }
        if let Some((retry_suite, _)) = self.retry
            && retry_suite != selected.id
        {
            return Err(47);
        }
        self.allowed(&found, &IN_SERVER_HELLO, "ServerHello")?;
        self.suite = Some(selected);
        if let Some(data) = find(&found, 41) {
            // Section 4.2: an answer to an offer the client did not make.
            let Some(offer) = self.offer.as_ref() else {
                return Err(110);
            };
            let chosen = parse::<SelectedPsk>(data).map_err(|_| 50u8)?;
            // Section 4.2.11: an index the client offered, for the PSK's hash.
            if chosen.identity.get() != 0 || offer.hash != selected.hash {
                return Err(47);
            }
            self.psk = Some(offer.psk.clone());
        }
        // This client offers only psk_dhe_ke, so a key share is required.
        let data = find(&found, 51).ok_or(109u8)?;
        let share = parse::<KeyShare>(data).map_err(|_| 50u8)?;
        let Some(offered) = self
            .shares
            .iter()
            .find(|offered| offered.group == share.group)
        else {
            // Section 4.2.8: a group the client offered a share for.
            return Err(47);
        };
        let shared = offered
            .secret
            .finish(share.key_exchange.of(data).unwrap())
            .ok_or(47u8)?;
        self.shared = shared;
        self.outcome.group = Some(share.group);
        self.outcome.suite = Some(selected.id);
        self.outcome.resumed = self.psk.is_some();
        self.transcript.extend_from_slice(wire);
        let (client_handshake, server_handshake) =
            selected
                .hash
                .handshake_traffic(self.psk.as_deref(), &self.shared, &self.digest());
        self.write_handshake.clone_from(&client_handshake);
        self.read_handshake.clone_from(&server_handshake);
        self.link.update(|snap| {
            snap.read = Some((Key::new(selected, server_handshake), Epoch::Handshake));
            snap.write = Some(Key::new(selected, client_handshake));
        });
        // Appendix D.4: the change_cipher_spec goes before the first
        // encrypted record, flight or alert.
        self.ccs();
        self.phase = Phase::EncryptedExtensions;
        Ok(())
    }

    fn retry(&mut self, wire: &[u8], selected: Suite, found: &[(u16, Vec<u8>)]) -> Result<(), u8> {
        // Section 4.1.4: one HelloRetryRequest at most.
        if self.retry.is_some() {
            return Err(10);
        }
        self.allowed(found, &IN_RETRY, "HelloRetryRequest")?;
        // Section 4.1.4: the retry asks for a new share, a cookie, or both,
        // and must change the ClientHello.
        let group = match find(found, 51) {
            Some(data) => Some(
                parse::<RetryKeyShare>(data)
                    .map_err(|_| 50u8)?
                    .selected_group
                    .get(),
            ),
            None => None,
        };
        let cookie = match find(found, 44) {
            Some(data) => {
                let cookie = parse::<Cookie>(data).map_err(|_| 50u8)?;
                Some(cookie.cookie.of(data).unwrap().to_vec())
            }
            None => None,
        };
        if group.is_none() && cookie.is_none() {
            return Err(47);
        }
        if let Some(group) = group {
            // Section 4.2.8: a supported group, not the one already shared.
            if !self.config.groups.contains(&group)
                || self.shares.iter().any(|share| share.group == group)
            {
                return Err(47);
            }
            let (secret, public) = offer(group).ok_or(47u8)?;
            self.shares = vec![Share {
                group,
                secret,
                public,
            }];
            self.outcome
                .log
                .push(format!("retry for group {group:#06x}"));
        }
        if cookie.is_some() {
            self.outcome.log.push("retry with a cookie".into());
        }
        self.cookie = cookie;
        self.retry = Some((selected.id, group.unwrap_or(self.shares[0].group)));
        // Section 4.4.1: the first hello becomes a message_hash.
        let mut transcript = vec![254, 0, 0, u8::try_from(selected.hash.len()).unwrap()];
        transcript.extend_from_slice(&selected.hash.digest(&self.transcript));
        transcript.extend_from_slice(wire);
        // Section 4.2.11: an offered PSK must suit the retry's hash.
        if self
            .offer
            .as_ref()
            .is_some_and(|offer| offer.hash != selected.hash)
        {
            self.offer = None;
        }
        let hello = self.hello(&transcript);
        transcript.extend_from_slice(&hello);
        self.transcript = transcript;
        // Appendix D.4: change_cipher_spec before the second flight.
        self.ccs();
        self.link.send_handshake(&hello);
        Ok(())
    }

    fn ccs(&mut self) {
        if !self.ccs_sent {
            self.ccs_sent = true;
            self.link.send_ccs();
        }
    }

    fn encrypted_extensions(&mut self, wire: &[u8], found: &[(u16, Vec<u8>)]) -> Result<(), u8> {
        self.allowed(found, &IN_ENCRYPTED_EXTENSIONS, "EncryptedExtensions")?;
        if let Some(data) = find(found, 0) {
            // Section 4.2: only an answer to the client's server_name.
            if self.config.server_name.is_none() {
                return Err(110);
            }
            // RFC 6066 section 3: the server's server_name is empty.
            if !data.is_empty() {
                return Err(50);
            }
        }
        self.transcript.extend_from_slice(wire);
        self.phase = if self.psk.is_some() {
            Phase::Finished
        } else {
            Phase::CertificateOrRequest
        };
        Ok(())
    }

    fn certificate_request(
        &mut self,
        wire: &[u8],
        context: Vec<u8>,
        found: &[(u16, Vec<u8>)],
    ) -> Result<(), u8> {
        // Section 4.3.2: the context is empty unless the request is a
        // post-handshake one.
        if !context.is_empty() {
            return Err(47);
        }
        // Section 4.3.2: the extensions are the server's requests; unknown
        // ones are ignored, and signature_algorithms is required.
        let schemes = algorithms(find(found, 13).ok_or(109u8)?)?;
        self.requested = Some((context, schemes));
        self.transcript.extend_from_slice(wire);
        self.phase = Phase::Certificate;
        Ok(())
    }

    fn certificate(&mut self, wire: &[u8], found: &Certificate) -> Result<(), u8> {
        let body = &wire[4..];
        // Section 4.4.2: a server's context is empty.
        if found.context.of(body) != Some(&[][..]) {
            return Err(47);
        }
        // Section 4.4.2.4: an empty server Certificate is a decode_error.
        if found.count == 0 {
            return Err(50);
        }
        let entries = found.entries.of(body).ok_or(50u8)?;
        // Section 4.4.2: entry extensions answer the ClientHello's; this
        // client asks for none (no status_request, no SCTs), so any one is
        // unsolicited (section 4.2).
        if let Some(kind) = entry_extensions(entries)?.first() {
            self.outcome
                .log
                .push(format!("extension {kind} refused in Certificate"));
            return Err(110);
        }
        let leaf = leaf(entries).ok_or(50u8)?;
        self.server_key = Some(der::public_key(&leaf).ok_or(42u8)?);
        self.transcript.extend_from_slice(wire);
        self.phase = Phase::CertificateVerify;
        Ok(())
    }

    fn certificate_verify(&mut self, wire: &[u8], scheme: u16, signature: &[u8]) -> Result<(), u8> {
        // Section 4.4.3: one of the schemes the client offered.
        if !VERIFY_SCHEMES.contains(&scheme) {
            return Err(47);
        }
        let content = super::wire::signed(SERVER_CONTEXT, &self.digest());
        match der::verify(
            self.server_key.as_ref().unwrap(),
            scheme,
            &content,
            signature,
        ) {
            Ok(()) => (),
            Err(Refusal::Mismatch) => return Err(47),
            Err(Refusal::Invalid) => return Err(51),
        }
        self.transcript.extend_from_slice(wire);
        self.phase = Phase::Finished;
        Ok(())
    }

    fn finished(&mut self, wire: &[u8], verify_data: &[u8]) -> Result<(), u8> {
        let suite = self.suite();
        let hash = suite.hash;
        // Section 4.4.4: verify_data is Hash.length long; another length is
        // a malformed message (section 6.2, decode_error).
        if verify_data.len() != hash.len() {
            return Err(50);
        }
        // Section 4.4.4: a wrong Finished aborts with decrypt_error.
        if verify_data
            != hash
                .finished(&self.read_handshake, &self.digest())
                .as_slice()
        {
            return Err(51);
        }
        self.transcript.extend_from_slice(wire);
        let [client_application, server_application, _] =
            hash.application_traffic(self.psk.as_deref(), &self.shared, &self.digest());
        self.write_application.clone_from(&client_application);
        self.read_application.clone_from(&server_application);
        self.link.update(|snap| {
            snap.read = Some((
                Key::new(suite, server_application),
                Epoch::Application(false),
            ));
            snap.server_finished = true;
        });
        // Appendix D.4: change_cipher_spec before the encrypted flight.
        self.ccs();
        let mut flight = Vec::new();
        if let Some((context, schemes)) = self.requested.take() {
            // Section 4.4.2.3: a certificate only with a scheme the server
            // accepts; otherwise an empty Certificate.
            let credential = self.config.credential.as_ref().and_then(|(chain, signer)| {
                let scheme = signer
                    .schemes()
                    .into_iter()
                    .find(|scheme| schemes.contains(scheme))?;
                Some((chain, signer, scheme))
            });
            let mut answer = match credential {
                Some((chain, _, _)) => certificate(chain),
                None => certificate(&[]),
            };
            // The context of the request, echoed (section 4.4.2).
            answer.splice(4..5, vector(1, &context));
            let length = u32::try_from(answer.len() - 4).unwrap().to_be_bytes();
            answer[1..4].copy_from_slice(&length[1..]);
            self.transcript.extend_from_slice(&answer);
            flight.extend_from_slice(&answer);
            if let Some((_, signer, scheme)) = credential {
                let content = super::wire::signed(CLIENT_CONTEXT, &self.digest());
                let verify = certificate_verify(scheme, &signer.sign(scheme, &content));
                self.transcript.extend_from_slice(&verify);
                flight.extend_from_slice(&verify);
            }
        }
        let finished = message(20, &hash.finished(&self.write_handshake, &self.digest()));
        self.transcript.extend_from_slice(&finished);
        flight.extend_from_slice(&finished);
        self.link.send_handshake(&flight);
        self.resumption = hash.resumption(self.psk.as_deref(), &self.shared, &self.digest());
        self.link.update(|snap| {
            snap.write = Some(Key::new(suite, client_application));
            snap.client_finished = true;
        });
        self.phase = Phase::Connected;
        self.outcome.connected = true;
        self.outcome.log.push("connected".into());
        if self.config.writes_first {
            self.send(b"hello");
        }
        if self.config.shuts_down {
            self.link.close();
        }
        Ok(())
    }

    fn new_session_ticket(&self, age_add: u32, nonce: &[u8], identity: Vec<u8>) {
        let hash = self.suite().hash;
        self.config.tickets.lock().unwrap().push(Ticket {
            identity,
            psk: hash.ticket_psk(&self.resumption, nonce),
            hash,
            age_add,
            received: Instant::now(),
        });
    }

    fn key_update(&mut self, request: u8) -> Result<(), u8> {
        // Section 4.6.3: request_update is 0 or 1.
        if request > 1 {
            return Err(47);
        }
        let suite = self.suite();
        self.read_application = suite.hash.next_secret(&self.read_application);
        self.read_tag = !self.read_tag;
        let (secret, tag) = (self.read_application.clone(), self.read_tag);
        self.link.update(|snap| {
            snap.read = Some((Key::new(suite, secret), Epoch::Application(tag)));
        });
        if request == 1 {
            self.key_update_owed = true;
            self.link.update(|snap| snap.key_update_pending = true);
        }
        Ok(())
    }

    fn answer_key_update(&mut self) {
        if !self.key_update_owed {
            return;
        }
        self.key_update_owed = false;
        self.link.update(|snap| snap.key_update_pending = false);
        self.link.send_handshake(&message(24, &[0]));
        let suite = self.suite();
        self.write_application = suite.hash.next_secret(&self.write_application);
        let secret = self.write_application.clone();
        self.link
            .update(|snap| snap.write = Some(Key::new(suite, secret)));
    }

    fn send(&mut self, bytes: &[u8]) {
        self.answer_key_update();
        self.link.send_application(bytes);
    }

    fn application(&mut self) {
        if self.link.received.is_empty() {
            return;
        }
        let reply: Vec<u8> = match self.config.app {
            App::Echo => self
                .link
                .received
                .drain(..)
                .map(|byte| byte ^ 0xff)
                .collect(),
            App::Mirror | App::Http => std::mem::take(&mut self.link.received),
        };
        self.send(&reply);
    }
}
