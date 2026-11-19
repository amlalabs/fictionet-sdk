//! In-memory rustls peers and public-component record observers.

use super::{aead, drive};
use fictionet_codec::{Fed, layout::Layout};
use fictionet_core::{Piece, SM, Source, Time, byte_stream::octets::Octets};
use fictionet_crypto::{Hash as _, Sha256, Sha384, tls13};
use fictionet_engine_tls::control::{Connection, HelloReply, Output, Progress, Side};
use fictionet_engine_tls::delivery::{ContentStep, Receive, Received};
use fictionet_engine_tls::exporter::{Digest, Exporters};
use fictionet_engine_tls::handshake::{Epoch, MessageFragment, Receiver};
use fictionet_engine_tls::read::{EarlyReception, OpenedWith, Read, ReadKey, ReadyRecord};
use fictionet_engine_tls::record::{AlertRecord, HEADER, Traffic, UsageLimit, WriteKey};
use fictionet_engine_tls::send::SendState;
use fictionet_engine_tls::tickets::{Lifetime, Tickets};
use fictionet_engine_tls::transport::{Effect, ReadState, Session, Transport};
use fictionet_engine_tls::write::{EarlyWrite, Write};
use fictionet_proto_tls::body::{Body, ExtensionBlock};
use fictionet_proto_tls::tls::{
    EarlyDataLimit, Extension, OfferedPsks, SelectedPsk, ServerHello13,
};
use rustls::crypto::ring::{cipher_suite, kx_group};
use rustls::pki_types::{PrivatePkcs8KeyDer, ServerName};
use rustls::{
    ClientConfig, ClientConnection, KeyLog, RootCertStore, ServerConfig, ServerConnection,
};
use std::fmt::Debug;
use std::io::{self, Read as _, Write as _};
use std::sync::{Arc, Mutex};

pub const CLIENT: usize = 0;
pub const SERVER: usize = 1;
pub const EARLY_LIMIT: u32 = 4096;

#[derive(Clone, Copy, Debug)]
pub struct Suite(pub rustls::SupportedCipherSuite);

pub const SUITES: [Suite; 3] = [
    Suite(cipher_suite::TLS13_AES_128_GCM_SHA256),
    Suite(cipher_suite::TLS13_AES_256_GCM_SHA384),
    Suite(cipher_suite::TLS13_CHACHA20_POLY1305_SHA256),
];

impl Suite {
    pub fn hash_len(self) -> usize {
        if self.0 == cipher_suite::TLS13_AES_256_GCM_SHA384 {
            48
        } else {
            32
        }
    }

    fn hash(self, bytes: &[u8]) -> Vec<u8> {
        if self.hash_len() == 48 {
            let mut hash = Sha384::new();
            hash.update(bytes);
            hash.finish().to_vec()
        } else {
            let mut hash = Sha256::new();
            hash.update(bytes);
            hash.finish().to_vec()
        }
    }

    pub fn next_secret(self, secret: &[u8]) -> Vec<u8> {
        if self.hash_len() == 48 {
            tls13::next_traffic_secret::<Sha384>(secret.try_into().unwrap())
                .unwrap()
                .to_vec()
        } else {
            tls13::next_traffic_secret::<Sha256>(secret.try_into().unwrap())
                .unwrap()
                .to_vec()
        }
    }

    fn finished(self, secret: &[u8], transcript: &[u8]) -> Vec<u8> {
        // The shared verify_data service derives finished_key internally.
        if self.hash_len() == 48 {
            tls13::verify_data::<Sha384>(
                secret.try_into().unwrap(),
                self.hash(transcript).as_slice().try_into().unwrap(),
            )
            .unwrap()
            .to_vec()
        } else {
            tls13::verify_data::<Sha256>(
                secret.try_into().unwrap(),
                self.hash(transcript).as_slice().try_into().unwrap(),
            )
            .unwrap()
            .to_vec()
        }
    }

    fn traffic(self, secret: &[u8]) -> Traffic<aead::Ring> {
        let (algorithm, key, iv) = if self.hash_len() == 48 {
            let (key, iv) = tls13::traffic_keys::<Sha384, 32>(secret.try_into().unwrap()).unwrap();
            (&ring::aead::AES_256_GCM, key.to_vec(), iv)
        } else if self.0 == cipher_suite::TLS13_CHACHA20_POLY1305_SHA256 {
            let (key, iv) = tls13::traffic_keys::<Sha256, 32>(secret.try_into().unwrap()).unwrap();
            (&ring::aead::CHACHA20_POLY1305, key.to_vec(), iv)
        } else {
            let (key, iv) = tls13::traffic_keys::<Sha256, 16>(secret.try_into().unwrap()).unwrap();
            (&ring::aead::AES_128_GCM, key.to_vec(), iv)
        };
        Traffic::new(
            aead::Ring::with_algorithm(algorithm, &key),
            iv,
            UsageLimit::SequenceSpace,
        )
        .unwrap()
    }
}

#[derive(Debug, Default)]
pub struct Secrets(Mutex<Vec<(String, Vec<u8>)>>);

impl KeyLog for Secrets {
    fn log(&self, label: &str, _: &[u8], secret: &[u8]) {
        let mut secrets = self.0.lock().unwrap();
        if let Some((_, prior)) = secrets.iter().find(|(name, _)| name == label) {
            assert_eq!(prior, secret, "both peers must log the same secret");
        } else {
            secrets.push((label.to_owned(), secret.to_vec()));
        }
    }
}

impl Secrets {
    pub fn get(&self, label: &str) -> Vec<u8> {
        self.0
            .lock()
            .unwrap()
            .iter()
            .find(|(name, _)| name == label)
            .unwrap_or_else(|| panic!("missing {label}"))
            .1
            .clone()
    }

    pub fn secret(&self, from: usize, handshake: bool) -> Vec<u8> {
        self.get(match (from, handshake) {
            (CLIENT, true) => "CLIENT_HANDSHAKE_TRAFFIC_SECRET",
            (SERVER, true) => "SERVER_HANDSHAKE_TRAFFIC_SECRET",
            (CLIENT, false) => "CLIENT_TRAFFIC_SECRET_0",
            (SERVER, false) => "SERVER_TRAFFIC_SECRET_0",
            _ => unreachable!(),
        })
    }
}

pub struct Configs {
    pub client: Arc<ClientConfig>,
    pub server: Arc<ServerConfig>,
    suite: Suite,
}

impl Configs {
    pub fn new(suite: Suite, client_auth: bool, retry: bool, early: u32) -> Self {
        let rcgen::CertifiedKey { cert, signing_key } =
            rcgen::generate_simple_self_signed(vec!["localhost".to_owned()]).unwrap();
        let mut roots = RootCertStore::empty();
        roots.add(cert.der().clone()).unwrap();
        let mut client_provider = rustls::crypto::ring::default_provider();
        client_provider.cipher_suites = vec![suite.0];
        client_provider.kx_groups = vec![kx_group::X25519, kx_group::SECP256R1];
        let mut server_provider = client_provider.clone();
        if retry {
            server_provider.kx_groups = vec![kx_group::SECP256R1];
        }
        let client = ClientConfig::builder_with_provider(Arc::new(client_provider))
            .with_protocol_versions(&[&rustls::version::TLS13])
            .unwrap()
            .with_root_certificates(roots.clone());
        let mut client = if client_auth {
            client
                .with_client_auth_cert(
                    vec![cert.der().clone()],
                    PrivatePkcs8KeyDer::from(signing_key.serialize_der()).into(),
                )
                .unwrap()
        } else {
            client.with_no_client_auth()
        };
        client.enable_early_data = early != 0;
        let provider = Arc::new(server_provider);
        let server = ServerConfig::builder_with_provider(provider.clone())
            .with_protocol_versions(&[&rustls::version::TLS13])
            .unwrap();
        let server = if client_auth {
            server.with_client_cert_verifier(
                rustls::server::WebPkiClientVerifier::builder_with_provider(
                    Arc::new(roots),
                    provider,
                )
                .build()
                .unwrap(),
            )
        } else {
            server.with_no_client_auth()
        };
        let mut server = server
            .with_single_cert(
                vec![cert.der().clone()],
                PrivatePkcs8KeyDer::from(signing_key.serialize_der()).into(),
            )
            .unwrap();
        server.max_early_data_size = early;
        Self {
            client: Arc::new(client),
            server: Arc::new(server),
            suite,
        }
    }

    pub fn connect(&self, server: &Arc<ServerConfig>) -> Pair {
        let log = Arc::new(Secrets::default());
        let mut client = (*self.client).clone();
        let mut server = (**server).clone();
        client.key_log = log.clone();
        server.key_log = log.clone();
        Pair {
            client: ClientConnection::new(
                Arc::new(client),
                ServerName::try_from("localhost").unwrap(),
            )
            .unwrap(),
            server: ServerConnection::new(Arc::new(server)).unwrap(),
            log,
            records: Vec::new(),
            suite: self.suite,
        }
    }
}

pub struct Pair {
    pub client: ClientConnection,
    pub server: ServerConnection,
    pub log: Arc<Secrets>,
    pub records: Vec<(usize, Vec<u8>)>,
    pub suite: Suite,
}

impl Pair {
    pub fn drain(&mut self, from: usize) -> Vec<Vec<u8>> {
        let mut bytes = Vec::new();
        if from == CLIENT {
            self.client.write_tls(&mut bytes).unwrap();
        } else {
            self.server.write_tls(&mut bytes).unwrap();
        }
        let mut records = Vec::new();
        let mut at = 0;
        while at < bytes.len() {
            assert!(bytes.len() - at >= HEADER);
            let end = at + HEADER + usize::from(u16::from_be_bytes([bytes[at + 3], bytes[at + 4]]));
            let wire = bytes[at..end].to_vec();
            self.records.push((from, wire.clone()));
            records.push(wire);
            at = end;
        }
        records
    }

    pub fn deliver(&mut self, to: usize, mut wire: &[u8]) -> rustls::IoState {
        loop {
            let read = if to == CLIENT {
                self.client.read_tls(&mut wire)
            } else {
                self.server.read_tls(&mut wire)
            }
            .unwrap();
            assert!(read > 0);
            let state = if to == CLIENT {
                self.client.process_new_packets()
            } else {
                self.server.process_new_packets()
            }
            .unwrap();
            if wire.is_empty() {
                return state;
            }
        }
    }

    pub fn pump(&mut self) {
        for _ in 0..64 {
            let mut progressed = false;
            for from in [CLIENT, SERVER] {
                for record in self.drain(from) {
                    progressed = true;
                    self.deliver(1 - from, &record);
                }
            }
            if !progressed {
                assert!(!self.client.is_handshaking() && !self.server.is_handshaking());
                return;
            }
        }
        panic!("in-memory peers did not quiesce");
    }

    pub fn write(&mut self, from: usize, bytes: &[u8]) {
        if from == CLIENT {
            self.client.writer().write_all(bytes)
        } else {
            self.server.writer().write_all(bytes)
        }
        .unwrap();
    }

    pub fn refresh(&mut self, from: usize) {
        if from == CLIENT {
            self.client.refresh_traffic_keys()
        } else {
            self.server.refresh_traffic_keys()
        }
        .unwrap();
    }

    pub fn read_application(&mut self, to: usize) -> Vec<u8> {
        let mut bytes = Vec::new();
        let result = if to == CLIENT {
            self.client.reader().read_to_end(&mut bytes)
        } else {
            self.server.reader().read_to_end(&mut bytes)
        };
        match result {
            Ok(_) => (),
            Err(error) if error.kind() == io::ErrorKind::WouldBlock => (),
            Err(error) => panic!("application read failed: {error}"),
        }
        bytes
    }

    pub fn read_one(&mut self, to: usize) -> io::Result<usize> {
        if to == CLIENT {
            self.client.reader().read(&mut [0; 1])
        } else {
            self.server.reader().read(&mut [0; 1])
        }
    }

    pub fn observe(&self, early: Early) -> Observed {
        let mut observers = [
            Observer::new(self.suite, CLIENT),
            Observer::new(self.suite, SERVER),
        ];
        let mut result = Observed::default();
        let mut transcript = Vec::new();
        let mut deferred = Vec::new();
        let mut installed = false;
        for (index, (from, wire)) in self.records.iter().enumerate() {
            if matches!(early, Early::Rejected { before: false, .. })
                && *from == CLIENT
                && wire[0] == 23
                && !installed
            {
                deferred.push(wire.clone());
                continue;
            }
            let event = observers[*from].record(wire.clone());
            result.ccs[*from] |= wire[0] == 20;
            result.application[*from].extend(event.application);
            result.early.extend(event.early);
            result.skipped += event.skipped;
            result.reassembled |= event.reassembled;
            for mut message in event.messages {
                message.record = index;
                if self.handshake_message(
                    &message,
                    &mut observers,
                    &mut transcript,
                    early,
                    result.messages.is_empty(),
                ) {
                    installed = true;
                    for record in std::mem::take(&mut deferred) {
                        let event = observers[CLIENT].record(record);
                        assert!(
                            event.messages.is_empty()
                                && event.application.is_empty()
                                && event.early.is_empty()
                        );
                        result.skipped += event.skipped;
                    }
                }
                result.messages.push(message);
            }
        }
        assert_eq!(deferred, Vec::<Vec<u8>>::new());
        assert!(observers.iter().all(|observer| observer.pending.is_empty()));
        assert!(
            observers
                .iter()
                .all(|observer| observer.finished == [true, true])
        );
        result
    }

    fn handshake_message(
        &self,
        message: &Message,
        observers: &mut [Observer; 2],
        transcript: &mut Vec<u8>,
        early: Early,
        first: bool,
    ) -> bool {
        let mut installed = false;
        match message.body {
            Body::ClientHello(_) => {
                for observer in &mut *observers {
                    if observer.first_hello.is_none() {
                        observer.first_hello = Some(message.wire.clone());
                    }
                }
                if first {
                    observers[CLIENT].offer_early(&self.log, early);
                }
            }
            Body::ServerHello(_) => {
                let hello = parse::<ServerHello13>(&message.wire[4..]);
                if hello.is_retry() {
                    let hash = self.suite.hash(transcript);
                    *transcript = vec![254, 0, 0, u8::try_from(hash.len()).unwrap()];
                    transcript.extend(hash);
                } else {
                    for (direction, observer) in observers.iter_mut().enumerate() {
                        observer.install(self.log.secret(direction, true), Epoch::Handshake);
                    }
                    installed = true;
                    if matches!(early, Early::Rejected { .. }) {
                        observers[CLIENT].early = EarlyReception::TrialAfterServerHello;
                    }
                }
            }
            Body::Finished(span) => {
                assert!(matches!(message.epoch, Epoch::Handshake));
                assert_eq!(
                    span.of(&message.wire[4..]).unwrap(),
                    self.suite
                        .finished(&self.log.secret(message.from, true), transcript),
                    "Finished authenticates engine-reassembled transcript bytes"
                );
                for observer in &mut *observers {
                    observer.finished[message.from] = true;
                }
                observers[message.from].install(
                    self.log.secret(message.from, false),
                    Epoch::Application(false),
                );
            }
            Body::EndOfEarlyData => {
                assert!(matches!(message.epoch, Epoch::Early));
                observers[CLIENT].early = EarlyReception::Regular;
                observers[CLIENT].early_secret = None;
            }
            _ => (),
        }
        if !matches!(message.epoch, Epoch::Application(_)) {
            transcript.extend_from_slice(&message.wire);
        }
        installed
    }
}

#[derive(Clone, Copy)]
pub enum Early {
    None,
    Accepted(u64),
    Rejected { limit: u64, before: bool },
}

pub type Endpoint = Transport<
    Session<
        Connection<Vec<u8>, Write<aead::Ring, Read<aead::Ring, Receive<SendState<()>>>>>,
        (),
        0,
    >,
    Output<Received<Vec<u8>>>,
    8,
>;

pub struct Observer {
    suite: Suite,
    from: usize,
    pub first_hello: Option<Vec<u8>>,
    pub finished: [bool; 2],
    secret: Option<Vec<u8>>,
    pub epoch: Epoch,
    pub sequence: u64,
    pub early: EarlyReception,
    pub early_secret: Option<Vec<u8>>,
    early_sequence: u64,
    pub early_limit: u64,
    early_received: u64,
    pub skip_limit: u64,
    skipped: u64,
    pending: Vec<u8>,
}

impl Observer {
    pub const fn new(suite: Suite, from: usize) -> Self {
        Self {
            suite,
            from,
            first_hello: None,
            finished: [false; 2],
            secret: None,
            epoch: Epoch::Plaintext,
            sequence: 0,
            early: EarlyReception::Regular,
            early_secret: None,
            early_sequence: 0,
            early_limit: 0,
            early_received: 0,
            skip_limit: 0,
            skipped: 0,
            pending: Vec::new(),
        }
    }

    pub fn install(&mut self, secret: Vec<u8>, epoch: Epoch) {
        assert!(
            self.pending.is_empty(),
            "a key change cannot straddle a message"
        );
        self.secret = Some(secret);
        self.epoch = epoch;
        self.sequence = 0;
    }

    fn offer_early(&mut self, log: &Secrets, early: Early) {
        match early {
            Early::None => (),
            Early::Accepted(limit) => {
                self.early = EarlyReception::Accepted;
                self.early_limit = limit;
                self.early_secret = Some(log.get("CLIENT_EARLY_TRAFFIC_SECRET"));
            }
            Early::Rejected { limit, before } => {
                self.early = if before {
                    EarlyReception::SkipBeforeServerHello
                } else {
                    EarlyReception::TrialAfterServerHello
                };
                self.skip_limit = limit;
            }
        }
    }

    pub fn endpoint(&self) -> Endpoint {
        let mut progress = Progress::new(if self.from == CLIENT {
            Side::Server
        } else {
            Side::Client
        });
        progress.first_hello = self.first_hello.clone().map(Octets::new);
        progress.client_finished = self.finished[CLIENT];
        progress.server_finished = self.finished[SERVER];
        let receiver = self.receiver();
        Transport::new(
            Session {
                state: Connection {
                    progress,
                    exporters: Exporters::new(),
                    state: Write {
                        key: WriteKey::Plaintext,
                        canceled: false,
                        early: EarlyWrite::Unavailable,
                        state: Read {
                            key: self.secret.as_ref().map_or(ReadKey::Plaintext, |secret| {
                                ReadKey::Protected {
                                    epoch: self.epoch,
                                    traffic: positioned_traffic(self.suite, secret, self.sequence),
                                }
                            }),
                            early_key: self.early_secret.as_ref().map(|secret| {
                                positioned_traffic(self.suite, secret, self.early_sequence)
                            }),
                            early: self.early,
                            early_skipped_bytes: self.skipped,
                            early_skip_limit_bytes: self.skip_limit,
                            state: Receive {
                                receiver,
                                read_canceled: false,
                                auth_response_pending: false,
                                early_skip_ended: false,
                                early_received_bytes: self.early_received,
                                early_limit_bytes: self.early_limit,
                                handshake: SendState {
                                    key_update_pending: false,
                                    early_sent_bytes: 0,
                                    handshake: (),
                                },
                            },
                        },
                    },
                },
                tickets: Tickets::new(),
            },
            0,
        )
        .unwrap()
    }

    fn receiver(&self) -> Receiver {
        let mut receiver = Receiver::new(Vec::new());
        if !self.pending.is_empty() {
            let epoch = if self.early_secret.is_some() {
                Epoch::Early
            } else {
                self.epoch
            };
            assert!(matches!(
                receiver.next_message(&self.pending, 0, epoch).unwrap(),
                MessageFragment::Pending
            ));
        }
        receiver
    }

    pub fn record(&mut self, wire: Vec<u8>) -> Event {
        let mut endpoint = self.endpoint();
        let mut event = Event::default();
        match endpoint.receive_content(Piece::new(wire)) {
            ContentStep::Blocked(_) => panic!("record blocked by incorrect driver progress"),
            ContentStep::Taken => (),
            ContentStep::Handshake(ready) => {
                self.handshake(&ready, &mut event);
            }
        }
        while let Some(effect) = endpoint.next() {
            match effect {
                Effect::Protocol(Output::Protocol(Received::Application(bytes))) => {
                    event.application.extend_from_slice(bytes.as_ref());
                }
                Effect::Protocol(Output::Protocol(Received::EarlyApplication(bytes))) => {
                    event.early.extend_from_slice(bytes.as_ref());
                }
                Effect::Failed(alert) => panic!("live record rejected with fatal alert {alert}"),
                Effect::Protocol(Output::Alert(_)) => panic!("live record elicited an alert"),
                _ => panic!("unexpected live record effect"),
            }
        }
        let ReadState::Open(session) = endpoint.read_state() else {
            panic!("record closed endpoint")
        };
        let read = &session.state.state.state;
        if event.messages.is_empty() {
            if let ReadKey::Protected { traffic, .. } = &read.key {
                self.sequence = traffic.next_sequence().unwrap();
            }
            if let Some(traffic) = &read.early_key {
                self.early_sequence = traffic.next_sequence().unwrap();
            }
            self.pending = read.state.receiver.pending().to_vec();
        }
        self.early = read.early;
        self.early_received = read.state.early_received_bytes;
        event.skipped = read.early_skipped_bytes - self.skipped;
        self.skipped = read.early_skipped_bytes;
        for message in &event.messages {
            if let Body::KeyUpdate(request) = message.body {
                assert!(request <= 1);
                let Epoch::Application(generation) = self.epoch else {
                    panic!("key update outside application epoch")
                };
                self.install(
                    self.suite.next_secret(self.secret.as_ref().unwrap()),
                    Epoch::Application(!generation),
                );
            }
        }
        event
    }

    fn handshake(&mut self, ready: &ReadyRecord<Vec<u8>>, event: &mut Event) {
        assert_eq!(ready.content().kind, 22);
        let epoch = ready.content().epoch;
        match ready.content().opened_with {
            OpenedWith::Early => self.early_sequence += 1,
            OpenedWith::Regular => self.sequence += 1,
            OpenedWith::Plaintext => (),
        }
        let mut receiver = self.receiver();
        let mut offset = 0;
        while offset < ready.payload().len() {
            let (end, body, bytes) = match receiver
                .next_message(ready.payload(), offset, epoch)
                .unwrap()
            {
                MessageFragment::Direct { end, body } => {
                    (end, body, ready.payload()[offset..end].to_vec())
                }
                MessageFragment::Assembled { end, body } => {
                    event.reassembled = true;
                    (end, body, receiver.pending().to_vec())
                }
                MessageFragment::Pending => break,
                MessageFragment::Alert(alert) => {
                    panic!("handshake decoder rejected live message: {alert}")
                }
            };
            event.messages.push(Message {
                from: self.from,
                wire: bytes,
                body,
                epoch,
                record: 0,
            });
            receiver.clear();
            offset = end;
        }
        self.pending = receiver.pending().to_vec();
    }
}

pub fn positioned_traffic(suite: Suite, secret: &[u8], sequence: u64) -> Traffic<aead::Ring> {
    let mut traffic = suite.traffic(secret);
    // Transport currently exposes neither key replacement nor handshake commitment.
    // Advance the public record object when reconstructing a dispatcher snapshot.
    for _ in 0..sequence {
        seal(&mut traffic, 23, &[]);
    }
    assert_eq!(traffic.next_sequence(), Some(sequence));
    traffic
}

pub fn seal(traffic: &mut Traffic<aead::Ring>, kind: u8, payload: &[u8]) -> Vec<u8> {
    let mut wire = vec![0; HEADER + payload.len() + 17];
    wire[HEADER..HEADER + payload.len()].copy_from_slice(payload);
    assert_eq!(
        traffic.seal(kind, &mut wire, payload.len(), 0).unwrap(),
        wire.len()
    );
    wire
}

pub fn application_endpoint(suite: Suite, from: usize, secret: &[u8], sequence: u64) -> Endpoint {
    let progress = Progress {
        side: if from == CLIENT {
            Side::Client
        } else {
            Side::Server
        },
        first_hello: None,
        client_finished: true,
        server_finished: true,
        write_closed: false,
        hello_reply: HelloReply::Settled,
    };
    Transport::new(
        Session {
            state: Connection {
                progress,
                exporters: Exporters::new(),
                state: Write {
                    key: WriteKey::Protected(positioned_traffic(suite, secret, sequence)),
                    canceled: false,
                    early: EarlyWrite::Unavailable,
                    state: Read {
                        key: ReadKey::Plaintext,
                        early_key: None,
                        early: EarlyReception::Regular,
                        early_skipped_bytes: 0,
                        early_skip_limit_bytes: 0,
                        state: Receive {
                            receiver: Receiver::new(Vec::new()),
                            read_canceled: false,
                            auth_response_pending: false,
                            early_skip_ended: true,
                            early_received_bytes: 0,
                            early_limit_bytes: 0,
                            handshake: SendState {
                                key_update_pending: false,
                                early_sent_bytes: 0,
                                handshake: (),
                            },
                        },
                    },
                },
            },
            tickets: Tickets::new(),
        },
        0,
    )
    .unwrap()
}

/// An endpoint between the `ServerHello` and its own `Finished`, with the
/// handshake keys the `ServerHello` installs (RFC 8446 section 7.1) in both
/// directions.
pub fn handshake_endpoint(
    suite: Suite,
    from: usize,
    first_hello: Vec<u8>,
    write_secret: &[u8],
    read_secret: &[u8],
) -> Endpoint {
    let mut progress = Progress::new(if from == CLIENT {
        Side::Client
    } else {
        Side::Server
    });
    progress.first_hello = Some(Octets::new(first_hello));
    Transport::new(
        Session {
            state: Connection {
                progress,
                exporters: Exporters::new(),
                state: Write {
                    key: WriteKey::Protected(positioned_traffic(suite, write_secret, 0)),
                    canceled: false,
                    early: EarlyWrite::Unavailable,
                    state: Read {
                        key: ReadKey::Protected {
                            epoch: Epoch::Handshake,
                            traffic: positioned_traffic(suite, read_secret, 0),
                        },
                        early_key: None,
                        early: EarlyReception::Regular,
                        early_skipped_bytes: 0,
                        early_skip_limit_bytes: 0,
                        state: Receive {
                            receiver: Receiver::new(Vec::new()),
                            read_canceled: false,
                            auth_response_pending: false,
                            early_skip_ended: true,
                            early_received_bytes: 0,
                            early_limit_bytes: 0,
                            handshake: SendState {
                                key_update_pending: false,
                                early_sent_bytes: 0,
                                handshake: (),
                            },
                        },
                    },
                },
            },
            tickets: Tickets::new(),
        },
        0,
    )
    .unwrap()
}

type ExportEndpoint = Transport<Session<Connection<Vec<u8>, ()>, (), 0>, Output<()>, 8>;

pub fn exporter_endpoint(suite: Suite, secret: &[u8]) -> ExportEndpoint {
    let mut progress = Progress::new(Side::Client);
    progress.client_finished = true;
    progress.server_finished = true;
    let mut exporters = Exporters::new();
    exporters.normal = Some(if suite.hash_len() == 48 {
        Digest::Sha384(secret.try_into().unwrap())
    } else {
        Digest::Sha256(secret.try_into().unwrap())
    });
    Transport::new(
        Session {
            state: Connection {
                progress,
                exporters,
                state: (),
            },
            tickets: Tickets::new(),
        },
        0,
    )
    .unwrap()
}

pub fn assert_fatal(endpoint: &mut Endpoint, expected: u8) {
    assert!(
        matches!(endpoint.next(), Some(Effect::Protocol(Output::Alert(AlertRecord::Plaintext([21, 3, 3, 0, 2, 2, description])))) if description == expected)
    );
    assert!(
        matches!(endpoint.next(), Some(Effect::Protocol(Output::Log(description))) if description == expected)
    );
    assert!(
        matches!(endpoint.next(), Some(Effect::Failed(description)) if description == expected)
    );
    assert!(matches!(endpoint.next(), Some(Effect::CloseWrite)));
    assert!(endpoint.next().is_none());
    assert!(matches!(endpoint.read_state(), ReadState::Failed));
}

#[derive(Default)]
pub struct Event {
    pub reassembled: bool,
    pub messages: Vec<Message>,
    pub application: Vec<u8>,
    pub early: Vec<u8>,
    pub skipped: u64,
}

pub struct Message {
    pub from: usize,
    pub wire: Vec<u8>,
    pub body: Body,
    pub epoch: Epoch,
    pub record: usize,
}

#[derive(Default)]
pub struct Observed {
    pub reassembled: bool,
    pub messages: Vec<Message>,
    pub application: [Vec<u8>; 2],
    pub early: Vec<u8>,
    pub skipped: u64,
    pub ccs: [bool; 2],
}

impl Observed {
    pub fn check_order(&self, auth: bool, resumed: bool, retry: bool) {
        let mut expected = vec![(CLIENT, 1), (SERVER, 2)];
        if retry {
            expected.extend([(CLIENT, 1), (SERVER, 2)]);
        }
        expected.push((SERVER, 8));
        if auth {
            expected.push((SERVER, 13));
        }
        if !resumed {
            expected.extend([(SERVER, 11), (SERVER, 15)]);
        }
        expected.push((SERVER, 20));
        if self
            .messages
            .iter()
            .any(|message| matches!(message.body, Body::EndOfEarlyData))
        {
            expected.push((CLIENT, 5));
        }
        if auth {
            expected.extend([(CLIENT, 11), (CLIENT, 15)]);
        }
        expected.push((CLIENT, 20));
        let handshake: Vec<_> = self
            .messages
            .iter()
            .filter(|message| !matches!(message.epoch, Epoch::Application(_)))
            .map(|message| (message.from, message.wire[0]))
            .collect();
        assert_eq!(handshake, expected);
        assert!(
            self.messages
                .iter()
                .filter(|message| matches!(message.epoch, Epoch::Application(_)))
                .all(|message| message.from == SERVER
                    && matches!(message.body, Body::NewSessionTicket(_)))
        );
    }

    pub fn check_tickets(&self) {
        let mut tickets = Tickets::<Vec<u8>, 16>::new();
        let mut deadline = 0;
        let mut retained = Vec::new();
        for message in &self.messages {
            if let Body::NewSessionTicket(ticket) = message.body {
                assert!(ticket.lifetime <= 604_800);
                let lifetime = Lifetime {
                    issued_at_ms: 0,
                    ticket_lifetime_s: ticket.lifetime,
                    authenticated_at_ms: 0,
                    material_lifetime_ms: u64::MAX,
                };
                let opaque = ticket.ticket.of(&message.wire[4..]).unwrap().to_vec();
                assert_ne!(opaque, []);
                assert_eq!(tickets.insert(opaque.clone(), &lifetime), Ok(true));
                retained.push(opaque);
                for (index, stored) in retained.iter().enumerate() {
                    assert_eq!(tickets.get(index), Some(stored));
                }
                deadline = deadline.max(u64::from(ticket.lifetime) * 1000);
            }
        }
        assert!(deadline > 0, "rustls issued a usable ticket");
        tickets.expire(Time(deadline + 1));
        assert!(tickets.get(0).is_none());
    }

    pub fn early_ticket_limit(&self) -> u32 {
        self.messages
            .iter()
            .find_map(|message| {
                let Body::NewSessionTicket(ticket) = message.body else {
                    return None;
                };
                extensions(ticket.extensions, &message.wire[4..])
                    .into_iter()
                    .find_map(|(kind, data)| {
                        (kind == 42).then(|| parse::<EarlyDataLimit>(&data).max_early_data_size)
                    })
            })
            .expect("ticket early data allowance")
    }

    pub fn check_psk(&self) {
        let client = self
            .messages
            .iter()
            .find(|message| message.from == CLIENT)
            .unwrap();
        let Body::ClientHello(hello) = client.body else {
            panic!("client hello")
        };
        let entries = extensions(hello.extensions.unwrap(), &client.wire[4..]);
        assert_eq!(entries.last().map(|(kind, _)| *kind), Some(41));
        let offered = parse::<OfferedPsks>(&entries.last().unwrap().1);
        let server = self
            .messages
            .iter()
            .find(|message| message.from == SERVER)
            .unwrap();
        let Body::ServerHello(hello) = server.body else {
            panic!("server hello")
        };
        let entries = extensions(hello.extensions.unwrap(), &server.wire[4..]);
        let selected =
            parse::<SelectedPsk>(&entries.iter().find(|(kind, _)| *kind == 41).unwrap().1);
        assert!(usize::from(selected.identity) < offered.identities.count);
        assert_eq!(selected.identity, 0);
    }
}

pub fn parse<L: Layout<'static>>(bytes: &[u8]) -> L::Value
where
    L::Error: Debug,
{
    let parts = drive::run(L::parser(), &[bytes])
        .map_err(Into::<L::Error>::into)
        .unwrap();
    let mut values = parts.into_iter().filter_map(|part| {
        if let Fed::Last(value) = part {
            Some(value)
        } else {
            None
        }
    });
    let value = values.next().expect("decoded structure");
    assert!(values.next().is_none());
    value
}

pub fn extensions(block: ExtensionBlock, bytes: &[u8]) -> Vec<(u16, Vec<u8>)> {
    let mut remaining = block.entries.span.of(bytes).unwrap();
    let mut result = Vec::new();
    for _ in 0..block.entries.count {
        // The public codec determines the extent; no test-side extension decoder.
        let mut parser = Extension::parser();
        let mut input = Piece::new(remaining);
        loop {
            parser.step(Time(0), &mut input);
            if let Some(part) = parser.next()
                && let Fed::Last(entry) = part.unwrap()
            {
                result.push((entry.kind, entry.data.of(remaining).unwrap().to_vec()));
                remaining = &remaining[remaining.len() - input.len()..];
                break;
            }
        }
    }
    assert_eq!(remaining, []);
    result
}
