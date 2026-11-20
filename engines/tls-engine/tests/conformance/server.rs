//! The server handshake a TLS 1.3 dispatcher would run, written from
//! RFC 8446 for this harness. The engine has no dispatcher yet: record
//! intake, handshake framing and decoding, the CCS window, alerts on the
//! record path, closure and the application write path are the engine's;
//! negotiation and flights are here. Every alert in the log says which of
//! the two decided it, so a failure is classified against the right code.

use super::der::{self, PublicKey, Refusal};
use super::keys::{GROUPS, HashKind, Signer, Suite, answer, random, suite};
use super::link::{Fed, Key, Link, Message};
use super::parse;
use super::wire::{
    CLIENT_CONTEXT, RETRY_RANDOM, SERVER_CONTEXT, VERIFY_SCHEMES, algorithms, certificate,
    certificate_verify, entries, entry_extensions, extension, find, leaf, message, pairs, signed,
    vector,
};
use fictionet_engine_tls::control::Side;
use fictionet_engine_tls::handshake::Epoch;
use fictionet_engine_tls::read::EarlyReception;
use fictionet_proto_tls::body::{Body, Certificate, ClientHello};
use fictionet_proto_tls::tls::{KeyShares, OfferedPsks, PskModes, SupportedVersions};
use std::net::TcpStream;
use std::sync::Mutex;

/// Whether and how the server asks for a client certificate.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ClientAuth {
    /// No `CertificateRequest`.
    Off,
    /// A `CertificateRequest`; an empty Certificate is accepted.
    Request,
    /// A `CertificateRequest`; an empty Certificate is refused.
    Require,
}

/// What the server does with application data.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum App {
    /// Answer each HTTP request with a short response, as the servers
    /// tlsfuzzer is run against do.
    Http,
    /// Send every byte back inverted, as the `BoGo` shim does.
    Echo,
    /// Send every byte back unchanged, as tlslite-ng's `--echo` server
    /// does for tlsfuzzer's length tests.
    Mirror,
}

/// An external PSK (RFC 8446 section 4.2.11).
pub struct External {
    /// The identity the client names.
    pub identity: Vec<u8>,
    /// The key.
    pub key: Vec<u8>,
    /// The hash the key is used with.
    pub hash: HashKind,
}

/// A ticket the server issued.
pub struct Stored {
    ticket: Vec<u8>,
    hash: HashKind,
    psk: Vec<u8>,
}

/// The server's configuration, shared by its connections.
pub struct Config {
    /// The certificate chain, leaf first, DER.
    pub chain: Vec<Vec<u8>>,
    /// The leaf's key.
    pub signer: Signer,
    /// Cipher suites in preference order.
    pub suites: Vec<u16>,
    /// Named groups in preference order.
    pub groups: Vec<u16>,
    /// Client authentication.
    pub client_auth: ClientAuth,
    /// Tickets sent after the client Finished.
    pub tickets: usize,
    /// Whether offered tickets are accepted.
    pub resumption: bool,
    /// An external PSK, if any.
    pub external: Option<External>,
    /// How many bytes of rejected early data are skipped.
    pub early_skip_limit: u64,
    /// What happens to application data.
    pub app: App,
    /// Send "hello" once connected.
    pub writes_first: bool,
    /// Send `close_notify` once connected and the first write is done.
    pub shuts_down: bool,
    /// Issued tickets.
    pub store: Mutex<Vec<Stored>>,
}

impl Config {
    /// A configuration with the default suites and groups.
    pub fn new(chain: Vec<Vec<u8>>, signer: Signer) -> Self {
        Self {
            chain,
            signer,
            suites: vec![0x1301, 0x1302, 0x1303],
            groups: GROUPS.to_vec(),
            client_auth: ClientAuth::Off,
            tickets: 2,
            resumption: true,
            external: None,
            early_skip_limit: 16_384,
            app: App::Http,
            writes_first: false,
            shuts_down: false,
            store: Mutex::new(Vec::new()),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Phase {
    Hello,
    RetriedHello,
    ClientCertificate,
    ClientVerify,
    ClientFinished,
    Connected,
}

struct Retry {
    group: u16,
    suite: Suite,
    /// The first `ClientHello`, with its header.
    first: Vec<u8>,
}

/// Extension types a second `ClientHello` may add, drop or change freely
/// (RFC 8446 section 4.1.2): padding and cookie.
const RETRY_FREE: [u16; 2] = [21, 44];

/// RFC 8446 section 4.1.2: the second `ClientHello` is the first "without
/// modification, except as follows": the same legacy fields; extensions
/// other than `key_share`, `early_data`, cookie, `pre_shared_key` and padding
/// keep their bytes and order; `key_share` holds one share of the requested
/// group; `pre_shared_key` keeps a subsequence of the identities. The
/// protocol spec's `RetryHelloOk` (`ClientHelloFault.badRetry`).
fn retry_ok(first: &[u8], second: &[u8], group: u16) -> Result<(), u8> {
    let (Ok(Body::ClientHello(one)), Ok(Body::ClientHello(two))) = (
        fictionet_proto_tls::body::decode(1, &first[4..]),
        fictionet_proto_tls::body::decode(1, &second[4..]),
    ) else {
        return Err(47);
    };
    let (a, b) = (&first[4..], &second[4..]);
    let fields = |hello: &ClientHello, body: &[u8]| {
        (
            hello.legacy_version,
            hello.random.of(body).map(<[u8]>::to_vec),
            hello.session.of(body).map(<[u8]>::to_vec),
            hello.suites.of(body).map(<[u8]>::to_vec),
            hello.compression.of(body).map(<[u8]>::to_vec),
        )
    };
    let same = fields(&one, a) == fields(&two, b);

    let (Some(block_one), Some(block_two)) = (one.extensions, two.extensions) else {
        return Err(47);
    };
    let ones = entries(a, block_one)?;
    let twos = entries(b, block_two)?;
    let dropped_psk = find(&twos, 41).is_none();
    let kept_one: Vec<&(u16, Vec<u8>)> = ones
        .iter()
        .filter(|(kind, _)| {
            !RETRY_FREE.contains(kind) && *kind != 42 && !(dropped_psk && *kind == 41)
        })
        .collect();
    let kept_two: Vec<&(u16, Vec<u8>)> = twos
        .iter()
        .filter(|(kind, _)| !RETRY_FREE.contains(kind))
        .collect();
    if !same || kept_one.len() != kept_two.len() {
        return Err(47);
    }
    for ((kind, data), (other, changed)) in kept_one.into_iter().zip(kept_two) {
        // A second hello that does not decode is a decode_error (RFC 8446
        // section 6.2) before it is compared with the first.
        if *other == 41 && psk_identities(changed).is_none() {
            return Err(50);
        }
        let ok = kind == other
            && match kind {
                51 => parse::<KeyShares>(changed).is_ok_and(|list| {
                    list.shares.count == 1
                        && list.shares.items(changed).all(|share| share.group == group)
                }),
                41 => psk_identities(changed).is_some_and(|kept| {
                    let mut offered = psk_identities(data).unwrap_or_default().into_iter();
                    kept.iter()
                        .all(|identity| offered.any(|first| &first == identity))
                }),
                _ => data == changed,
            };
        if !ok {
            return Err(47);
        }
    }
    Ok(())
}

/// The identities of a `pre_shared_key` extension, in order.
fn psk_identities(data: &[u8]) -> Option<Vec<Vec<u8>>> {
    let offered = parse::<OfferedPsks>(data).ok()?;
    Some(
        offered
            .identities
            .items(data)
            .map(|identity| identity.identity.of(data).unwrap().to_vec())
            .collect(),
    )
}

/// A selected PSK: its index in the offer, its key, and whether it is
/// external.
struct Psk {
    index: u16,
    key: Vec<u8>,
}

/// A selected key share: the group, the server's share and the shared secret.
type Share = (u16, Vec<u8>, Vec<u8>);

/// What a `ClientHello` negotiated.
struct Choice {
    suite: Suite,
    psk: Option<Psk>,
    share: Option<Share>,
    dhe: bool,
    scheme: Option<u16>,
    early: bool,
}

/// What one connection did, for the callers that judge it.
#[expect(
    clippy::struct_excessive_bools,
    reason = "a record of independent observations about one connection"
)]
#[derive(Debug, Default)]
pub struct Outcome {
    /// The events in order.
    pub log: Vec<String>,
    /// The handshake completed: both Finished messages sent or accepted.
    pub connected: bool,
    /// The handshake used a PSK.
    pub resumed: bool,
    /// The group of the key exchange, if any.
    pub group: Option<u16>,
    /// The cipher suite.
    pub suite: Option<u16>,
    /// The peer sent `close_notify`.
    pub peer_closed: bool,
    /// A fatal alert was sent or received.
    pub failed: bool,
    /// The peer offered or chose only TLS 1.2 or older, which the engine
    /// does not implement.
    pub legacy: bool,
}

/// One connection's handshake.
#[expect(
    clippy::struct_excessive_bools,
    reason = "the flags mirror independent RFC 8446 state: the key update tag, the compatibility CCS, an owed KeyUpdate and the client's PSK modes"
)]
struct Server<'c> {
    config: &'c Config,
    link: Link,
    phase: Phase,
    transcript: Vec<u8>,
    retry: Option<Retry>,
    suite: Option<Suite>,
    psk: Option<Vec<u8>>,
    shared: Vec<u8>,
    read_handshake: Vec<u8>,
    read_application: Vec<u8>,
    write_application: Vec<u8>,
    read_tag: bool,
    ccs_sent: bool,
    client_key: Option<PublicKey>,
    request: Vec<u8>,
    key_update_owed: bool,
    ticket_modes: bool,
    outcome: Outcome,
}

/// Serve one connection.
pub fn serve(stream: TcpStream, config: &Config) -> Outcome {
    let mut server = Server {
        config,
        link: Link::new(stream, Side::Server),
        phase: Phase::Hello,
        transcript: Vec::new(),
        retry: None,
        suite: None,
        psk: None,
        shared: Vec::new(),
        read_handshake: Vec::new(),
        read_application: Vec::new(),
        write_application: Vec::new(),
        read_tag: false,
        ccs_sent: false,
        client_key: None,
        request: Vec::new(),
        key_update_owed: false,
        ticket_modes: false,
        outcome: Outcome::default(),
    };
    while !server.link.ended {
        let Some(wire) = server.link.read_record() else {
            server.link.transport_end();
            break;
        };
        match server.link.feed(wire) {
            Fed::Taken => server.application(),
            Fed::Messages(messages) => {
                for message in messages {
                    if let Err(alert) = server.message(&message) {
                        server.link.fail(alert, "harness");
                    }
                    if server.link.ended {
                        break;
                    }
                }
            }
            Fed::Ended => break,
        }
    }
    let phase = server.phase;
    let mut outcome = server.outcome;
    outcome.peer_closed = server.link.peer_closed;
    outcome.failed = server.link.failed;
    outcome.log.append(&mut server.link.finish());
    outcome.log.push(format!("phase {phase:?}"));
    outcome
}

fn modes(entries: &[(u16, Vec<u8>)]) -> Result<Option<Vec<u8>>, u8> {
    let Some(data) = find(entries, 45) else {
        return Ok(None);
    };
    let list = parse::<PskModes>(data).map_err(|_| 50u8)?;
    Ok(Some(list.modes.span.of(data).unwrap().to_vec()))
}

fn versions(entries: &[(u16, Vec<u8>)]) -> Result<(), u8> {
    // Section 4.2.1: only supported_versions negotiates TLS 1.3.
    let data = find(entries, 43).ok_or(70u8)?;
    let versions = parse::<SupportedVersions>(data).map_err(|_| 50u8)?;
    if pairs(versions.versions.span.of(data).unwrap()).contains(&0x0304) {
        Ok(())
    } else {
        Err(70)
    }
}

fn server_hello(random: &[u8], session: &[u8], suite: u16, extensions: &[u8]) -> Vec<u8> {
    let mut body = vec![3, 3];
    body.extend_from_slice(random);
    body.extend_from_slice(&vector(1, session));
    body.extend_from_slice(&suite.to_be_bytes());
    body.push(0);
    body.extend_from_slice(&vector(2, extensions));
    message(2, &body)
}

impl Server<'_> {
    fn message(&mut self, message: &Message) -> Result<(), u8> {
        let wire = &message.wire;
        match (self.phase, message.body) {
            (Phase::Hello | Phase::RetriedHello, Body::ClientHello(hello)) => {
                self.client_hello(wire, &hello)
            }
            (Phase::ClientCertificate, Body::Certificate(certificate)) => {
                self.client_certificate(wire, &certificate)
            }
            (Phase::ClientVerify, Body::CertificateVerify(verify)) => {
                let body = &wire[4..];
                let signature = verify.signature.of(body).unwrap().to_vec();
                self.client_verify(wire, verify.algorithm, &signature)
            }
            (Phase::ClientFinished, Body::Finished(span)) => {
                self.client_finished(wire, span.of(&wire[4..]).unwrap())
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

    fn client_hello(&mut self, wire: &[u8], hello: &ClientHello) -> Result<(), u8> {
        let body = &wire[4..];
        // Appendix D.5: a hello with legacy_version 0x0300 is refused.
        if hello.legacy_version == 0x0300 {
            return Err(70);
        }
        // No extensions: a TLS 1.2 or older hello (section 4.2.1).
        let Some(block) = hello.extensions else {
            self.outcome.legacy = true;
            return Err(70);
        };
        let entries = entries(body, block)?;
        if let Err(alert) = versions(&entries) {
            self.outcome.legacy = alert == 70;
            return Err(alert);
        }
        // Section 4.1.2: exactly the null compression method.
        if hello.compression.of(body) != Some(&[0][..]) {
            return Err(47);
        }
        if let Some(retry) = &self.retry {
            retry_ok(&retry.first, wire, retry.group)?;
        }
        let choice = self.negotiate(wire, hello, &entries)?;
        if choice.early && self.retry.is_some() {
            // Section 4.1.2: the second hello drops early_data.
            return Err(47);
        }
        if choice.dhe && choice.share.is_none() {
            return self.retry_hello(wire, hello, &entries, &choice);
        }
        self.server_flight(wire, hello, &choice);
        Ok(())
    }

    fn negotiate(
        &mut self,
        wire: &[u8],
        hello: &ClientHello,
        entries: &[(u16, Vec<u8>)],
    ) -> Result<Choice, u8> {
        let body = &wire[4..];
        let offered = pairs(hello.suites.of(body).unwrap());
        let Some(suite) = self
            .config
            .suites
            .iter()
            .find(|id| offered.contains(id))
            .and_then(|id| suite(*id))
        else {
            return Err(40);
        };
        if let Some(retry) = &self.retry
            && retry.suite != suite
        {
            // Section 4.1.4: the suite of the HelloRetryRequest is kept.
            return Err(47);
        }
        self.suite = Some(suite);
        let modes = modes(entries)?;
        // Section 4.2.9: tickets only for a mode this server can resume with.
        self.ticket_modes = modes
            .as_ref()
            .is_some_and(|modes| modes.contains(&0) || modes.contains(&1));
        let psk = self.pre_shared_key(wire, entries, modes.as_deref())?;
        // Section 9.2: without a PSK, certificate authentication needs
        // signature_algorithms and a key exchange needs supported_groups.
        if psk.is_none() && (find(entries, 13).is_none() || find(entries, 10).is_none()) {
            return Err(109);
        }
        // Section 9.2: supported_groups and key_share come together.
        if find(entries, 10).is_some() != find(entries, 51).is_some() {
            return Err(109);
        }
        let scheme = if psk.is_some() {
            None
        } else {
            Some(self.scheme(entries)?)
        };
        // Section 4.2.9: psk_dhe_ke when offered and possible, else psk_ke.
        let dhe = psk.is_none()
            || (modes.as_ref().is_some_and(|modes| modes.contains(&1))
                && find(entries, 51).is_some());
        let share = if dhe { self.key_share(entries)? } else { None };
        Ok(Choice {
            suite,
            psk,
            share,
            dhe,
            scheme,
            early: find(entries, 42).is_some(),
        })
    }

    fn scheme(&self, entries: &[(u16, Vec<u8>)]) -> Result<u16, u8> {
        let offered = algorithms(find(entries, 13).ok_or(109u8)?)?;
        self.config
            .signer
            .schemes()
            .into_iter()
            .find(|scheme| offered.contains(scheme))
            .ok_or(40)
    }

    /// The selected group, the server share and the shared secret, or
    /// `None` when a retry is needed.
    fn key_share(&self, entries: &[(u16, Vec<u8>)]) -> Result<Option<Share>, u8> {
        let (Some(groups), Some(shares)) = (find(entries, 10), find(entries, 51)) else {
            return Err(109);
        };
        let groups = algorithms(groups)?;
        let list = parse::<KeyShares>(shares).map_err(|_| 50u8)?;
        let offered: Vec<(u16, Vec<u8>)> = list
            .shares
            .items(shares)
            .map(|share| (share.group, share.key_exchange.of(shares).unwrap().to_vec()))
            .collect();
        for (index, (group, _)) in offered.iter().enumerate() {
            // Section 4.2.8: one share per group, each in supported_groups.
            if !groups.contains(group) || offered[..index].iter().any(|(seen, _)| seen == group) {
                return Err(47);
            }
        }
        if let Some(retry) = &self.retry
            && (offered.len() != 1 || offered[0].0 != retry.group)
        {
            // Section 4.1.4: the second hello holds the requested share only.
            return Err(47);
        }
        for group in &self.config.groups {
            if let Some((_, key)) = offered.iter().find(|(found, _)| found == group) {
                // Sections 4.2.8.1, 4.2.8.2 and 7.4.2: an invalid share aborts.
                let (public, secret) = answer(*group, key).ok_or(47u8)?;
                return Ok(Some((*group, public, secret)));
            }
        }
        if self
            .config
            .groups
            .iter()
            .any(|group| groups.contains(group))
        {
            return Ok(None);
        }
        // Section 4.1.1: no common group.
        Err(40)
    }

    fn pre_shared_key(
        &self,
        wire: &[u8],
        entries: &[(u16, Vec<u8>)],
        modes: Option<&[u8]>,
    ) -> Result<Option<Psk>, u8> {
        let Some(data) = find(entries, 41) else {
            return Ok(None);
        };
        // Section 4.2.11: pre_shared_key is the last extension.
        if entries.last().map(|(kind, _)| *kind) != Some(41) {
            return Err(47);
        }
        // Section 4.2.9: psk_key_exchange_modes must accompany it.
        let modes = modes.ok_or(109u8)?;
        let offered = parse::<OfferedPsks>(data).map_err(|_| 50u8)?;
        // Section 4.2.9: a PSK is usable only in a mode the server knows.
        let dhe_possible = modes.contains(&1) && find(entries, 51).is_some();
        if !modes.contains(&0) && !dhe_possible {
            return Ok(None);
        }
        let suite = self.suite();
        let binders_bytes = 2 + offered.binders.span.len();
        let truncated = &wire[..wire.len() - binders_bytes];
        let mut prefix = self.transcript.clone();
        prefix.extend_from_slice(truncated);
        let binders: Vec<&[u8]> = offered
            .binders
            .items(data)
            .map(|binder| binder.binder.of(data).unwrap())
            .collect();
        let store = self.config.store.lock().unwrap();
        for (index, identity) in offered.identities.items(data).enumerate() {
            let identity = identity.identity.of(data).unwrap();
            let found = if let Some(external) = &self.config.external
                && external.identity == identity
            {
                Some((external.hash, external.key.clone(), true))
            } else if self.config.resumption {
                store
                    .iter()
                    .find(|stored| stored.ticket == identity)
                    .map(|stored| (stored.hash, stored.psk.clone(), false))
            } else {
                None
            };
            let Some((hash, key, external)) = found else {
                continue;
            };
            // Section 4.2.11: the PSK's hash must be the suite's.
            if hash != suite.hash {
                continue;
            }
            let expected = suite
                .hash
                .binder(&key, external, &suite.hash.digest(&prefix));
            // Section 4.2.11: a binder that does not validate aborts.
            if binders[index] != expected.as_slice() {
                return Err(51);
            }
            return Ok(Some(Psk {
                index: u16::try_from(index).unwrap(),
                key,
            }));
        }
        Ok(None)
    }

    fn retry_hello(
        &mut self,
        wire: &[u8],
        hello: &ClientHello,
        entries: &[(u16, Vec<u8>)],
        choice: &Choice,
    ) -> Result<(), u8> {
        if self.retry.is_some() {
            // Section 4.1.4: a second retry is not allowed.
            return Err(47);
        }
        let groups = algorithms(find(entries, 10).ok_or(109u8)?)?;
        let group = *self
            .config
            .groups
            .iter()
            .find(|group| groups.contains(group))
            .ok_or(40u8)?;
        let suite = choice.suite;
        // Section 4.4.1: the first hello becomes a message_hash.
        let mut transcript = vec![254, 0, 0, u8::try_from(suite.hash.len()).unwrap()];
        transcript.extend_from_slice(&suite.hash.digest(wire));
        let body = &wire[4..];
        let session = hello.session.of(body).unwrap();
        let mut extensions = extension(43, &[3, 4]);
        extensions.extend_from_slice(&extension(51, &group.to_be_bytes()));
        let retry = server_hello(&RETRY_RANDOM, session, suite.id, &extensions);
        transcript.extend_from_slice(&retry);
        self.transcript = transcript;
        self.retry = Some(Retry {
            group,
            suite,
            first: wire.to_vec(),
        });
        self.phase = Phase::RetriedHello;
        self.outcome
            .log
            .push(format!("retry for group {group:#06x}"));
        let first = wire.to_vec();
        let early = choice.early;
        let limit = self.config.early_skip_limit;
        self.link.update(|snap| {
            snap.first_hello = Some(first);
            if early {
                // Section 4.2.10: after a retry, skip records by type.
                snap.early = EarlyReception::SkipBeforeServerHello;
                snap.skip_limit = limit;
            }
        });
        self.link.send_handshake(&retry);
        self.compatibility(session);
        Ok(())
    }

    fn compatibility(&mut self, session: &[u8]) {
        // Appendix D.4: one change_cipher_spec after the first server
        // message, in middlebox compatibility mode.
        if !session.is_empty() && !self.ccs_sent {
            self.ccs_sent = true;
            self.link.send_ccs();
        }
    }

    /// The `ServerHello` and the keys it installs; returns the server
    /// handshake traffic secret.
    fn send_server_hello(&mut self, wire: &[u8], hello: &ClientHello, choice: &Choice) -> Vec<u8> {
        let body = &wire[4..];
        let session = hello.session.of(body).unwrap();
        let suite = choice.suite;
        let hash = suite.hash;
        self.transcript.extend_from_slice(wire);
        let mut server_random = [0; 32];
        random(&mut server_random);
        let mut extensions = extension(43, &[3, 4]);
        if let Some((group, public, _)) = &choice.share {
            let mut data = group.to_be_bytes().to_vec();
            data.extend_from_slice(&vector(2, public));
            extensions.extend_from_slice(&extension(51, &data));
        }
        if let Some(psk) = &choice.psk {
            extensions.extend_from_slice(&extension(41, &psk.index.to_be_bytes()));
        }
        let reply = server_hello(&server_random, session, suite.id, &extensions);
        self.transcript.extend_from_slice(&reply);
        self.psk = choice.psk.as_ref().map(|psk| psk.key.clone());
        self.shared = choice
            .share
            .as_ref()
            .map_or_else(|| vec![0; hash.len()], |(_, _, shared)| shared.clone());
        let (client_handshake, server_handshake) =
            hash.handshake_traffic(self.psk.as_deref(), &self.shared, &self.digest());
        self.read_handshake.clone_from(&client_handshake);
        self.outcome.resumed = choice.psk.is_some();
        self.outcome.group = choice.share.as_ref().map(|(group, _, _)| *group);
        self.outcome.suite = Some(suite.id);
        let first = wire.to_vec();
        self.link.update(|snap| {
            if snap.first_hello.is_none() {
                snap.first_hello = Some(first);
            }
        });
        self.link.send_handshake(&reply);
        self.compatibility(session);
        let early = choice.early;
        let limit = self.config.early_skip_limit;
        let write = server_handshake.clone();
        self.link.update(|snap| {
            snap.write = Some(Key::new(suite, write));
            snap.read = Some((Key::new(suite, client_handshake), Epoch::Handshake));
            // Section 4.2.10: rejected early data is skipped by trial
            // decryption; after a retry the second hello ends the skip.
            snap.early = if early {
                EarlyReception::TrialAfterServerHello
            } else {
                EarlyReception::Regular
            };
            snap.skip_limit = limit;
        });
        server_handshake
    }

    /// `EncryptedExtensions`, the optional `CertificateRequest`, Certificate
    /// and `CertificateVerify`, and Finished (section 4.3 to 4.4).
    fn server_flight(&mut self, wire: &[u8], hello: &ClientHello, choice: &Choice) {
        let suite = choice.suite;
        let hash = suite.hash;
        let server_handshake = self.send_server_hello(wire, hello, choice);
        let mut flight = Vec::new();
        self.add(&mut flight, &message(8, &vector(2, &[])));
        let authenticate = choice.scheme.is_some() && self.config.client_auth != ClientAuth::Off;
        if let Some(scheme) = choice.scheme {
            if authenticate {
                let list: Vec<u8> = VERIFY_SCHEMES
                    .iter()
                    .flat_map(|scheme| scheme.to_be_bytes())
                    .collect();
                let mut request = vector(1, &[]);
                request.extend_from_slice(&vector(2, &extension(13, &vector(2, &list))));
                self.add(&mut flight, &message(13, &request));
            }
            self.add(&mut flight, &certificate(&self.config.chain));
            let signature = self
                .config
                .signer
                .sign(scheme, &signed(SERVER_CONTEXT, &self.digest()));
            self.add(&mut flight, &certificate_verify(scheme, &signature));
        }
        let finished = hash.finished(&server_handshake, &self.digest());
        self.add(&mut flight, &message(20, &finished));
        self.link.send_handshake(&flight);
        let [client_application, server_application, _] =
            hash.application_traffic(self.psk.as_deref(), &self.shared, &self.digest());
        self.read_application = client_application;
        self.write_application.clone_from(&server_application);
        self.link.update(|snap| {
            snap.write = Some(Key::new(suite, server_application));
            snap.server_finished = true;
        });
        self.phase = if authenticate {
            Phase::ClientCertificate
        } else {
            Phase::ClientFinished
        };
    }

    fn add(&mut self, flight: &mut Vec<u8>, message: &[u8]) {
        self.transcript.extend_from_slice(message);
        flight.extend_from_slice(message);
    }

    fn client_certificate(&mut self, wire: &[u8], certificate: &Certificate) -> Result<(), u8> {
        let body = &wire[4..];
        // Section 4.4.2: the context is the CertificateRequest's, empty here.
        if certificate.context.of(body) != Some(&[][..]) {
            return Err(47);
        }
        self.transcript.extend_from_slice(wire);
        if certificate.count == 0 {
            // Section 4.4.2.4: a server that requires a certificate aborts.
            if self.config.client_auth == ClientAuth::Require {
                return Err(116);
            }
            self.phase = Phase::ClientFinished;
            return Ok(());
        }
        let entries = certificate.entries.of(body).ok_or(50u8)?;
        // Section 4.4.2: entry extensions answer the CertificateRequest's,
        // which asks for none; any one is unsolicited (section 4.2).
        if let Some(kind) = entry_extensions(entries)?.first() {
            self.outcome
                .log
                .push(format!("extension {kind} refused in Certificate"));
            return Err(110);
        }
        let leaf = leaf(entries).ok_or(50u8)?;
        // Section 4.4.2.4: a certificate that does not decode is bad.
        let key = der::public_key(&leaf).ok_or(42u8)?;
        self.client_key = Some(key);
        self.phase = Phase::ClientVerify;
        Ok(())
    }

    fn client_verify(&mut self, wire: &[u8], scheme: u16, signature: &[u8]) -> Result<(), u8> {
        // Section 4.4.3: the scheme is one the CertificateRequest listed.
        if !VERIFY_SCHEMES.contains(&scheme) {
            return Err(47);
        }
        let content = signed(CLIENT_CONTEXT, &self.digest());
        match der::verify(
            self.client_key.as_ref().unwrap(),
            scheme,
            &content,
            signature,
        ) {
            Ok(()) => (),
            Err(Refusal::Mismatch) => return Err(47),
            // Section 4.4.3: a signature that does not verify.
            Err(Refusal::Invalid) => return Err(51),
        }
        self.transcript.extend_from_slice(wire);
        self.phase = Phase::ClientFinished;
        Ok(())
    }

    fn client_finished(&mut self, wire: &[u8], verify_data: &[u8]) -> Result<(), u8> {
        let hash = self.suite().hash;
        let expected = hash.finished(&self.read_handshake, &self.digest());
        // Section 4.4.4: verify_data is Hash.length long; another length is
        // a malformed message (section 6.2, decode_error).
        if verify_data.len() != hash.len() {
            return Err(50);
        }
        // Section 4.4.4: a wrong Finished aborts with decrypt_error.
        if verify_data != expected.as_slice() {
            return Err(51);
        }
        self.transcript.extend_from_slice(wire);
        let suite = self.suite();
        let client_application = self.read_application.clone();
        self.link.update(|snap| {
            snap.read = Some((
                Key::new(suite, client_application),
                Epoch::Application(false),
            ));
            snap.client_finished = true;
        });
        self.phase = Phase::Connected;
        self.outcome.connected = true;
        self.outcome.log.push("connected".into());
        self.tickets();
        if self.config.writes_first {
            self.send(b"hello");
        }
        if self.config.shuts_down {
            self.link.close();
        }
        Ok(())
    }

    /// Section 4.6.1: tickets after the client Finished.
    fn tickets(&mut self) {
        if self.config.tickets == 0 || !self.ticket_modes {
            return;
        }
        let hash = self.suite().hash;
        let resumption = hash.resumption(self.psk.as_deref(), &self.shared, &self.digest());
        let mut messages = Vec::new();
        for index in 0..self.config.tickets {
            let nonce = [u8::try_from(index).unwrap()];
            let mut ticket = vec![0; 32];
            random(&mut ticket);
            let mut age_add = [0; 4];
            random(&mut age_add);
            let mut body = 7200u32.to_be_bytes().to_vec();
            body.extend_from_slice(&age_add);
            body.extend_from_slice(&vector(1, &nonce));
            body.extend_from_slice(&vector(2, &ticket));
            body.extend_from_slice(&vector(2, &[]));
            messages.extend_from_slice(&message(4, &body));
            self.config.store.lock().unwrap().push(Stored {
                ticket,
                hash,
                psk: hash.ticket_psk(&resumption, &nonce),
            });
        }
        self.link.send_handshake(&messages);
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
            // Section 4.6.3: answer before the next application data, once
            // for any number of requests.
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
        match self.config.app {
            App::Echo => {
                let reply: Vec<u8> = self
                    .link
                    .received
                    .drain(..)
                    .map(|byte| byte ^ 0xff)
                    .collect();
                self.send(&reply);
            }
            App::Mirror => {
                let reply = std::mem::take(&mut self.link.received);
                self.send(&reply);
            }
            App::Http => {
                self.request.append(&mut self.link.received);
                while let Some(end) = self
                    .request
                    .windows(4)
                    .position(|window| window == b"\r\n\r\n")
                {
                    self.request.drain(..end + 4);
                    let body = b"fictionet TLS engine conformance server\n";
                    let mut response = format!(
                        "HTTP/1.0 200 OK\r\nContent-Type: text/plain\r\nContent-Length: {}\r\n\r\n",
                        body.len()
                    )
                    .into_bytes();
                    response.extend_from_slice(body);
                    self.send(&response);
                }
            }
        }
    }
}
