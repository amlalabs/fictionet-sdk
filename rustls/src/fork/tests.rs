//! A client and a server forked at any step of a conversation, before the
//! handshake, in the middle of it and after it, go on as the straight run
//! does: the original and the fork each send the same records, and read the
//! same plaintext, as a run that was never forked. The same holds across a
//! second connection that resumes the first one's session, and for a QUIC
//! server forked while it waits for its ClientHello and after.
//!
//! Every run draws its randomness from a seeded source, reads a fixed clock
//! and signs with Ed25519, which is deterministic, so two runs of the same
//! steps are the same run.
//!
//! A fork of the world forks the run state once, beside the connections
//! that use it: its random stream, its clock, and the session stores and
//! ticketer that a resumption reads and changes.

use alloc::boxed::Box;
use alloc::collections::VecDeque;
use alloc::vec::Vec;
use core::time::Duration;
use std::io::{ErrorKind, Read, Write};

use fictionet_buf::Fork;
use pki_types::{CertificateDer, PrivateKeyDer, ServerName, UnixTime};

use crate::budget::tests::TrustAnything;
use crate::client::ClientSessionMemoryCache;
use crate::crypto::ring::{default_provider, Ticketer};
use crate::crypto::{GetRandomFailed, SecureRandom};
use crate::server::ServerSessionMemoryCache;
use crate::sync::Arc;
use crate::version::{TLS12, TLS13};
use crate::{
    ClientConfig, ClientConnection, HandshakeKind, RunState, ServerConfig, ServerConnection,
    SupportedProtocolVersion,
};

/// The same bytes from the same seed: a counter run through splitmix64.
#[derive(Debug, Clone)]
struct Seeded(u64);

impl SecureRandom for Seeded {
    fn fork(&self) -> Box<dyn SecureRandom> {
        Box::new(self.clone())
    }

    fn fill(&mut self, buf: &mut [u8]) -> Result<(), GetRandomFailed> {
        const GAMMA: u64 = 0x9E37_79B9_7F4A_7C15;
        for chunk in buf.chunks_mut(8) {
            self.0 = self.0.wrapping_add(GAMMA);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^= z >> 31;
            chunk.copy_from_slice(&z.to_le_bytes()[..chunk.len()]);
        }
        Ok(())
    }
}

/// How the server keeps the sessions it lets clients resume.
#[derive(Clone, Copy, Debug)]
enum Sessions {
    /// In the run's server session store. A TLS 1.3 resumption takes the
    /// session out of it.
    Stored,
    /// Sealed into tickets by the run's ticketer, which the client holds.
    Sealed,
}

/// A run with a seeded random stream, a fixed clock and a session store on
/// each side, and a ticketer if the server seals its sessions.
fn run_state(sessions: Sessions) -> RunState {
    let mut shared = RunState {
        server_sessions: Box::new(ServerSessionMemoryCache::new(256)),
        client_sessions: Box::new(ClientSessionMemoryCache::new(256)),
        ..RunState::new(
            Box::new(Seeded(1)),
            UnixTime::since_unix_epoch(Duration::from_secs(1_700_000_000)),
        )
    };
    if let Sessions::Sealed = sessions {
        shared.ticketer = Ticketer::new(shared.random.as_mut(), shared.now).unwrap();
    }
    shared
}

#[path = "unbuffered_tests.rs"]
mod unbuffered;

/// A client and a server config for `version`.
fn configs(version: &'static SupportedProtocolVersion) -> (Arc<ClientConfig>, Arc<ServerConfig>) {
    shaped_configs(version, Shape::Ordinary)
}

/// The kind of handshake a pair of configs makes.
#[derive(Clone, Copy, Debug)]
enum Shape {
    Ordinary,
    /// The server supports only a group the client has no share for, so
    /// it asks for a second hello.
    Retry,
    /// The server asks for the client's certificate.
    ClientAuth,
}

#[derive(Debug)]
struct ClientVerifier;

impl crate::server::danger::ClientCertVerifier for ClientVerifier {
    fn root_hint_subjects(&self) -> &[crate::DistinguishedName] {
        &[]
    }

    fn verify_client_cert(
        &self,
        end_entity: &CertificateDer<'_>,
        _: &[CertificateDer<'_>],
        _: UnixTime,
    ) -> Result<crate::server::danger::ClientCertVerified, crate::Error> {
        assert_eq!(
            end_entity.as_ref(),
            include_bytes!("../../../tests/it/fixtures/tls/ed25519.cert.der")
        );
        Ok(crate::server::danger::ClientCertVerified::assertion())
    }

    fn verify_tls12_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        signature: &crate::DigitallySignedStruct,
    ) -> Result<crate::client::danger::HandshakeSignatureValid, crate::Error> {
        crate::crypto::verify_tls12_signature(
            message,
            cert,
            signature,
            &default_provider().signature_verification_algorithms,
        )
    }

    fn verify_tls13_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        signature: &crate::DigitallySignedStruct,
    ) -> Result<crate::client::danger::HandshakeSignatureValid, crate::Error> {
        crate::crypto::verify_tls13_signature(
            message,
            cert,
            signature,
            &default_provider().signature_verification_algorithms,
        )
    }

    fn supported_verify_schemes(&self) -> &[crate::SignatureScheme] {
        &[crate::SignatureScheme::ED25519]
    }
}

/// A client and a server config for `version` that make a `shape`
/// handshake.
fn shaped_configs(
    version: &'static SupportedProtocolVersion,
    shape: Shape,
) -> (Arc<ClientConfig>, Arc<ServerConfig>) {
    let chain = alloc::vec![CertificateDer::from(
        &include_bytes!("../../../tests/it/fixtures/tls/ed25519.cert.der")[..]
    )];
    let key = PrivateKeyDer::try_from(
        &include_bytes!("../../../tests/it/fixtures/tls/ed25519.key.der")[..],
    )
    .unwrap()
    .clone_key();
    let mut server_provider = default_provider();
    if matches!(shape, Shape::Retry) {
        server_provider.kx_groups =
            alloc::vec![Arc::new(*crate::crypto::ring::kx_group::SECP384R1)];
    }
    let server = ServerConfig::builder_with_provider(Arc::new(server_provider))
        .with_protocol_versions(&[version])
        .unwrap();
    let server = match shape {
        Shape::ClientAuth => server.with_client_cert_verifier(Arc::new(ClientVerifier)),
        _ => server.with_no_client_auth(),
    };
    let mut server = server
        .with_single_cert(chain.clone(), key.clone_key())
        .unwrap();
    if matches!(shape, Shape::ClientAuth) && version.version == crate::ProtocolVersion::TLSv1_3 {
        server.max_fragment_size = Some(64);
    }
    let mut client_provider = default_provider();
    if matches!(shape, Shape::Retry) {
        client_provider.kx_groups = alloc::vec![
            Arc::new(*crate::crypto::ring::kx_group::X25519),
            Arc::new(*crate::crypto::ring::kx_group::SECP384R1),
        ];
    }
    let client = ClientConfig::builder_with_provider(Arc::new(client_provider))
        .with_protocol_versions(&[version])
        .unwrap()
        .dangerous()
        .with_custom_certificate_verifier(Arc::new(TrustAnything::default()));
    let client = match shape {
        Shape::ClientAuth => client.with_client_auth_cert(chain, key).unwrap(),
        _ => client.with_no_client_auth(),
    };
    (Arc::new(client), Arc::new(server))
}

fn client(config: Arc<ClientConfig>, shared: &mut RunState) -> ClientConnection {
    ClientConnection::new(
        config,
        ServerName::try_from("testserver.com").unwrap(),
        shared,
    )
    .unwrap()
}

/// One thing the two ends do.
#[derive(Clone, Copy, Debug)]
enum Step {
    /// The client's queued records go to the server, which reads them.
    ToServer,
    /// The server's queued records go to the client, which reads them.
    ToClient,
    /// One server record reaches the client, so the client stops in each
    /// state between the handshake messages.
    ToClientRecord,
    ClientWrites(&'static [u8]),
    ServerWrites(&'static [u8]),
    /// The client asks for new traffic keys, in TLS 1.3.
    ClientUpdatesKeys,
    ClientCloses,
    /// The client connects again, to a new server connection, as a second
    /// visit to the same site does.
    Reconnect,
}

/// What a step showed: the records that crossed and the plaintext the
/// receiver read, or what a write took.
#[derive(Debug, PartialEq)]
enum Seen {
    Crossed {
        records: Vec<u8>,
        read: Vec<u8>,
    },
    Took(usize),
    KeyUpdate(bool),
    /// Whether the close_notify was queued.
    Closed(bool),
    Reconnected,
}

fn read_all(reader: &mut dyn Read) -> Vec<u8> {
    let mut read = Vec::new();
    let mut buf = [0; 1024];
    loop {
        match reader.read(&mut buf) {
            Ok(0) => return read,
            Ok(n) => read.extend_from_slice(&buf[..n]),
            Err(err) if err.kind() == ErrorKind::WouldBlock => return read,
            Err(err) => panic!("reading plaintext: {err}"),
        }
    }
}

/// Two configs, the connection between them now, and the run state they
/// share.
struct World {
    client_config: Arc<ClientConfig>,
    server_config: Arc<ServerConfig>,
    client: ClientConnection,
    server: ServerConnection,
    shared: RunState,
    /// Server records written but not yet given to the client, for
    /// [`Step::ToClientRecord`].
    pending: VecDeque<Vec<u8>>,
}

impl World {
    /// A client and a server that have not spoken yet.
    fn new(version: &'static SupportedProtocolVersion, sessions: Sessions) -> Self {
        Self::shaped(version, Shape::Ordinary, sessions)
    }

    /// A client and a server that will make a `shape` handshake.
    fn shaped(
        version: &'static SupportedProtocolVersion,
        shape: Shape,
        sessions: Sessions,
    ) -> Self {
        let (client_config, server_config) = shaped_configs(version, shape);
        let mut shared = run_state(sessions);
        Self {
            client: client(client_config.clone(), &mut shared),
            server: ServerConnection::new(server_config.clone(), &mut shared).unwrap(),
            client_config,
            server_config,
            shared,
            pending: VecDeque::new(),
        }
    }

    /// Writes the server's next record, splitting a TLS 1.2 plaintext
    /// flight into a record for each message.
    fn queue_server_record(&mut self) {
        let mut header = [0; 5];
        let mut output = &mut header[..];
        while !output.is_empty() {
            assert!(self.server.write_tls(&mut output).unwrap() > 0);
        }
        let size = usize::from(u16::from_be_bytes([header[3], header[4]]));
        let mut records = header.to_vec();
        records.resize(5 + size, 0);
        let mut output = &mut records[5..];
        while !output.is_empty() {
            assert!(self.server.write_tls(&mut output).unwrap() > 0);
        }
        if self.server.protocol_version() == Some(crate::ProtocolVersion::TLSv1_2)
            && !self.client.core.common_state.record_layer.is_decrypting()
            && header[0] == u8::from(crate::ContentType::Handshake)
        {
            // Plaintext handshake messages can occupy separate records
            // without changing the transcript. Keep the certificate request
            // apart from the server's hello done, so that the client holds
            // its signer between them.
            let mut messages = &records[5..];
            while !messages.is_empty() {
                assert!(messages.len() >= 4);
                let size = 4
                    + ((usize::from(messages[1]) << 16)
                        | (usize::from(messages[2]) << 8)
                        | usize::from(messages[3]));
                assert!(size <= messages.len());
                let mut record = header.to_vec();
                record[3..5].copy_from_slice(&u16::try_from(size).unwrap().to_be_bytes());
                record.extend_from_slice(&messages[..size]);
                self.pending.push_back(record);
                messages = &messages[size..];
            }
        } else {
            self.pending.push_back(records);
        }
    }

    fn run(&mut self, steps: &[Step]) -> Vec<Seen> {
        steps.iter().map(|step| self.step(*step)).collect()
    }

    fn step(&mut self, step: Step) -> Seen {
        match step {
            Step::ToServer => {
                let mut records = Vec::new();
                while self.client.wants_write() {
                    self.client.write_tls(&mut records).unwrap();
                }
                let mut rest = &records[..];
                while !rest.is_empty() {
                    self.server.read_tls(&mut rest).unwrap();
                    self.server.process_new_packets(&mut self.shared).unwrap();
                }
                let read = read_all(&mut self.server.reader());
                Seen::Crossed { records, read }
            }
            Step::ToClient => {
                let mut records = Vec::new();
                while self.server.wants_write() {
                    self.server.write_tls(&mut records).unwrap();
                }
                let mut rest = &records[..];
                while !rest.is_empty() {
                    self.client.read_tls(&mut rest).unwrap();
                    self.client.process_new_packets(&mut self.shared).unwrap();
                }
                let read = read_all(&mut self.client.reader());
                Seen::Crossed { records, read }
            }
            Step::ToClientRecord => {
                if self.pending.is_empty() {
                    self.queue_server_record();
                }
                let records = self.pending.pop_front().unwrap();
                self.client.read_tls(&mut &records[..]).unwrap();
                self.client.process_new_packets(&mut self.shared).unwrap();
                let read = read_all(&mut self.client.reader());
                Seen::Crossed { records, read }
            }
            Step::ClientWrites(data) => Seen::Took(self.client.writer().write(data).unwrap()),
            Step::ServerWrites(data) => Seen::Took(self.server.writer().write(data).unwrap()),
            Step::ClientUpdatesKeys => Seen::KeyUpdate(self.client.refresh_traffic_keys().is_ok()),
            Step::ClientCloses => Seen::Closed(self.client.send_close_notify()),
            Step::Reconnect => {
                self.client = client(self.client_config.clone(), &mut self.shared);
                self.server =
                    ServerConnection::new(self.server_config.clone(), &mut self.shared).unwrap();
                Seen::Reconnected
            }
        }
    }
}

impl Fork for World {
    /// Both ends, and the run state once for both.
    fn fork(&self) -> Self {
        Self {
            client_config: self.client_config.clone(),
            server_config: self.server_config.clone(),
            client: self.client.fork(),
            server: self.server.fork(),
            shared: self.shared.fork(),
            pending: self.pending.clone(),
        }
    }
}

/// A handshake, then traffic both ways, a key update and a close. Data the
/// client writes during the handshake waits for it.
const STEPS: &[Step] = &[
    Step::ClientWrites(b"early words"),
    Step::ToServer,
    Step::ToClient,
    Step::ToServer,
    Step::ToClient,
    Step::ToServer,
    Step::ServerWrites(b"hello client"),
    Step::ToClient,
    Step::ClientWrites(b"hello server"),
    Step::ToServer,
    Step::ClientUpdatesKeys,
    Step::ClientWrites(b"under new keys"),
    Step::ToServer,
    Step::ServerWrites(b"answered under new keys"),
    Step::ToClient,
    Step::ToServer,
    Step::ClientCloses,
    Step::ToServer,
];

/// Two visits: the conversation of [`STEPS`], then the same again on a new
/// connection, which resumes the first one's session.
fn visits() -> Vec<Step> {
    let mut steps = STEPS.to_vec();
    steps.push(Step::Reconnect);
    steps.extend_from_slice(STEPS);
    steps
}

/// A fork of the world at any step of two visits, the second resuming the
/// first, goes on as the straight run does, in TLS 1.2 and 1.3, with the
/// sessions stored by the server or sealed in tickets. A fork between the
/// two visits resumes in both branches: each has its own copy of the
/// session the straight run resumes.
#[test]
fn a_fork_at_any_step_goes_on_as_the_straight_run_does() {
    let steps = visits();
    for version in [&TLS12, &TLS13] {
        for sessions in [Sessions::Stored, Sessions::Sealed] {
            let mut world = World::new(version, sessions);
            let straight = world.run(&steps);
            assert!(!world.client.is_handshaking() && !world.server.is_handshaking());
            assert!(
                straight.iter().any(
                    |seen| matches!(seen, Seen::Crossed { read, .. } if read == b"under new keys")
                ),
                "{version:?}, {sessions:?}: the run reached its traffic"
            );
            assert_eq!(
                world.client.handshake_kind(),
                Some(HandshakeKind::Resumed),
                "{version:?}, {sessions:?}: the second visit resumed"
            );

            for at in 0..=steps.len() {
                let mut original = World::new(version, sessions);
                let before = original.run(&steps[..at]);
                assert_eq!(
                    before[..],
                    straight[..at],
                    "{version:?}, {sessions:?}, before step {at}"
                );
                let mut fork = original.fork();
                let mut after = [Vec::new(), Vec::new()];
                for step in &steps[at..] {
                    after[0].push(original.step(*step));
                    after[1].push(fork.step(*step));
                }
                for (world, after, which) in [
                    (&original, &after[0], "original"),
                    (&fork, &after[1], "fork"),
                ] {
                    assert_eq!(
                        after[..],
                        straight[at..],
                        "{version:?}, {sessions:?}, {which} from step {at}"
                    );
                    assert_eq!(
                        world.client.handshake_kind(),
                        Some(HandshakeKind::Resumed),
                        "{version:?}, {sessions:?}, {which} from step {at}"
                    );
                }
            }
        }
    }
}

/// Each branch reads its own clock: a branch whose world has run on past
/// the session's lifetime makes a full handshake on its second visit,
/// while a fork that has not run on resumes.
///
/// A TLS 1.2 session kept under its session id has no lifetime, so only
/// sessions with one are taken here: TLS 1.2 tickets and both TLS 1.3 kinds.
#[test]
fn advancing_one_branch_expires_only_its_sessions() {
    for (version, sessions) in [
        (&TLS12, Sessions::Sealed),
        (&TLS13, Sessions::Stored),
        (&TLS13, Sessions::Sealed),
    ] {
        let mut late = World::new(version, sessions);
        late.run(STEPS);
        let mut early = late.fork();
        let eight_days = Duration::from_secs(8 * 24 * 60 * 60);
        late.shared.now =
            UnixTime::since_unix_epoch(Duration::from_secs(late.shared.now.as_secs()) + eight_days);
        for (world, expected) in [
            (&mut late, HandshakeKind::Full),
            (&mut early, HandshakeKind::Resumed),
        ] {
            world.step(Step::Reconnect);
            world.run(STEPS);
            assert_eq!(
                world.client.handshake_kind(),
                Some(expected),
                "{version:?}, {sessions:?}"
            );
            assert_eq!(
                world.server.handshake_kind(),
                Some(expected),
                "{version:?}, {sessions:?}"
            );
        }
    }
}

/// A `shape` handshake taken a record at a time, then the traffic of
/// [`STEPS`]; a fork of the world at every step goes on as the straight run
/// does, the original and the fork taking turns at each step.
fn check_interleaved_handshake(version: &'static SupportedProtocolVersion, shape: Shape) {
    let mut world = World::shaped(version, shape, Sessions::Stored);
    let mut steps = Vec::new();
    let mut straight = Vec::new();
    let mut retained_client_auth = false;
    while world.client.is_handshaking()
        || world.server.is_handshaking()
        || world.client.wants_write()
        || world.server.wants_write()
        || !world.pending.is_empty()
    {
        let step = if world.client.wants_write() {
            Step::ToServer
        } else {
            assert!(
                world.server.wants_write() || !world.pending.is_empty(),
                "the handshake must make progress"
            );
            Step::ToClientRecord
        };
        straight.push(world.step(step));
        retained_client_auth |= match version.version {
            crate::ProtocolVersion::TLSv1_2 => matches!(
                &**world.client.core.state.as_ref().unwrap(),
                crate::client::state::NextState::Tls12ServerDone(_)
            ),
            crate::ProtocolVersion::TLSv1_3 => matches!(
                &**world.client.core.state.as_ref().unwrap(),
                crate::client::state::NextState::Tls13Finished(_)
            ),
            _ => unreachable!(),
        };
        steps.push(step);
    }
    match shape {
        Shape::Retry => {
            assert_eq!(
                world.client.negotiated_key_exchange_group().unwrap().name(),
                crate::NamedGroup::secp384r1
            );
            assert_eq!(
                world.client.handshake_kind(),
                Some(HandshakeKind::FullWithHelloRetryRequest)
            );
            assert_eq!(
                world.server.handshake_kind(),
                Some(HandshakeKind::FullWithHelloRetryRequest)
            );
        }
        Shape::ClientAuth => {
            assert!(
                retained_client_auth,
                "a fork point retains the client's authentication details"
            );
            assert!(world
                .server
                .peer_certificates()
                .is_some_and(|chain| !chain.is_empty()));
        }
        Shape::Ordinary => unreachable!(),
    }
    let traffic = &STEPS[6..];
    straight.extend(world.run(traffic));
    steps.extend_from_slice(traffic);
    assert!(straight
        .iter()
        .any(|seen| matches!(seen, Seen::Crossed { read, .. } if read == b"under new keys")));

    for at in 0..=steps.len() {
        let mut original = World::shaped(version, shape, Sessions::Stored);
        assert_eq!(original.run(&steps[..at]), straight[..at]);
        let mut fork = original.fork();
        for (index, step) in steps.iter().enumerate().skip(at) {
            assert_eq!(
                original.step(*step),
                straight[index],
                "{version:?}, {shape:?}, original at {index}, forked at {at}"
            );
            assert_eq!(
                fork.step(*step),
                straight[index],
                "{version:?}, {shape:?}, fork at {index}, forked at {at}"
            );
        }
        for world in [&original, &fork] {
            assert!(!world.client.is_handshaking() && !world.server.is_handshaking());
            assert_eq!(world.client.protocol_version(), Some(version.version));
            assert_eq!(world.server.protocol_version(), Some(version.version));
            if matches!(shape, Shape::ClientAuth) {
                assert!(world
                    .server
                    .peer_certificates()
                    .is_some_and(|chain| !chain.is_empty()));
            }
        }
    }
}

#[test]
fn retry_handshake_forks_interleave_at_each_record() {
    check_interleaved_handshake(&TLS13, Shape::Retry);
}

#[test]
fn authenticated_handshake_forks_interleave_at_each_record() {
    for version in [&TLS12, &TLS13] {
        check_interleaved_handshake(version, Shape::ClientAuth);
    }
}

mod quic {
    use super::*;
    use crate::quic::{ClientConnection, KeyChange, ServerAnswer, ServerConnection, Version};

    /// What one flight showed: each piece of handshake data its sender
    /// wrote and the keys it moved to after it, then what the receiver
    /// holds once it has read them all.
    #[derive(Debug, PartialEq)]
    struct Flight {
        written: Vec<(Vec<u8>, Option<&'static str>)>,
        handshaking: bool,
        peer_parameters: Option<Vec<u8>>,
        version: Version,
    }

    fn kind(change: &KeyChange) -> &'static str {
        match change {
            KeyChange::Handshake { .. } => "handshake",
            KeyChange::OneRtt { .. } => "one-rtt",
        }
    }

    /// A QUIC client and server that have not spoken yet. The server
    /// answers the client's transport parameters with its own, in the
    /// version the client began in.
    fn pair() -> (ClientConnection, ServerConnection, RunState) {
        let (client_config, server_config) = configs(&TLS13);
        let mut shared = run_state(Sessions::Stored);
        let mut server_config = (*server_config).clone();
        server_config.max_early_data_size = 0;
        let client = ClientConnection::new(
            client_config,
            Version::V1,
            ServerName::try_from("testserver.com").unwrap(),
            b"client parameters".to_vec(),
            &mut shared,
        )
        .unwrap();
        let server = ServerConnection::new(
            Arc::new(server_config),
            Version::V1,
            Arc::new(|client: &[u8]| ServerAnswer {
                version: Version::V1,
                params: [b"answering ", client].concat(),
            }),
            &mut shared,
        )
        .unwrap();
        (client, server, shared)
    }

    /// Moves `from`'s handshake data to `to`, a piece at a time, as QUIC
    /// carries each encryption level's data apart.
    fn flight(
        from: &mut crate::quic::Connection,
        to: &mut crate::quic::Connection,
        shared: &mut RunState,
    ) -> Flight {
        let mut written = Vec::new();
        loop {
            let mut data = Vec::new();
            let change = from.write_hs(&mut data);
            if data.is_empty() && change.is_none() {
                break;
            }
            if !data.is_empty() {
                to.read_hs(&data, shared).unwrap();
            }
            written.push((data, change.as_ref().map(kind)));
        }
        Flight {
            written,
            handshaking: to.is_handshaking(),
            peer_parameters: to.quic_transport_parameters().map(<[u8]>::to_vec),
            version: match to {
                crate::quic::Connection::Server(server) => server.negotiated_version(),
                crate::quic::Connection::Client(_) => Version::V1,
            },
        }
    }

    /// Flights in turn, the client's first, `steps` of them.
    fn run(
        client: &mut crate::quic::Connection,
        server: &mut crate::quic::Connection,
        shared: &mut RunState,
        steps: core::ops::Range<usize>,
    ) -> Vec<Flight> {
        steps
            .map(|step| match step % 2 {
                0 => flight(client, server, shared),
                _ => flight(server, client, shared),
            })
            .collect()
    }

    const FLIGHTS: usize = 4;

    #[test]
    fn a_server_forked_waiting_for_its_hello_and_after_goes_on_as_the_straight_run_does() {
        let (client, server, mut shared) = pair();
        let (mut client, mut server) = (client.into(), server.into());
        let straight = run(&mut client, &mut server, &mut shared, 0..FLIGHTS);
        assert!(!client.is_handshaking() && !server.is_handshaking());
        assert_eq!(
            client.quic_transport_parameters(),
            Some(&b"answering client parameters"[..]),
            "the server's answer reached the client"
        );

        for at in 0..=FLIGHTS {
            let (client, server, mut shared) = pair();
            let (mut client, mut server) = (client.into(), server.into());
            let before = run(&mut client, &mut server, &mut shared, 0..at);
            assert_eq!(before[..], straight[..at], "before flight {at}");
            let (mut forked_client, mut forked_server) = (client.fork(), server.fork());
            let mut forked_shared = shared.fork();
            let original = run(&mut client, &mut server, &mut shared, at..FLIGHTS);
            let forked = run(
                &mut forked_client,
                &mut forked_server,
                &mut forked_shared,
                at..FLIGHTS,
            );
            assert_eq!(original[..], straight[at..], "original from flight {at}");
            assert_eq!(forked[..], straight[at..], "fork from flight {at}");
        }
    }
}

/// The fork of a connection with a budget charges none: it pays for nothing,
/// and the original's charges are its own.
#[test]
fn a_fork_charges_nothing_and_leaves_the_original_charged() {
    let room = crate::budget::testing::Limit::new(1 << 20);
    let mut world = World::new(&TLS13, Sessions::Stored);
    world.server = ServerConnection::with_budget(
        world.server_config.clone(),
        crate::budget::BudgetHandle::from_shared(room.clone()),
        &mut world.shared,
    )
    .unwrap();
    world.run(&STEPS[..3]);
    let charged = room.used();
    assert!(charged > 0);

    let mut fork = world.fork();
    assert!(fork.server.core.common_state.account.is_none());
    assert_eq!(
        room.used(),
        charged,
        "forking charged the original's budget"
    );
    fork.run(&STEPS[3..]);
    drop(fork);
    assert_eq!(
        room.used(),
        charged,
        "the fork gave back what it never took"
    );
}
