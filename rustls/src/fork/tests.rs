//! A client and a server forked at any step of a conversation, before the
//! handshake, in the middle of it and after it, go on as the straight run
//! does: the original and the fork each send the same records, and read the
//! same plaintext, as a run that was never forked. The same holds for a
//! QUIC server forked while it waits for its ClientHello and after.
//!
//! Every run draws its randomness from a seeded source and signs with
//! Ed25519, which is deterministic, so two runs of the same steps are the
//! same run.
//!
//! The random source lives in each side's config, which a fork of a
//! connection shares with its original (see the module above): it is the
//! world's, and a fork of the world forks it once for all its connections.
//! The test stands in for that by restoring each branch's random sources
//! before it runs, including when the branches take turns at each record.

use alloc::{collections::VecDeque, vec::Vec};
use core::sync::atomic::{AtomicU64, Ordering};
use std::io::{ErrorKind, Read, Write};

use fictionet_buf::Fork;
use pki_types::{CertificateDer, PrivateKeyDer, ServerName};

use crate::budget::tests::TrustAnything;
use crate::crypto::ring::default_provider;
use crate::crypto::{CryptoProvider, GetRandomFailed, SecureRandom};
use crate::sync::Arc;
use crate::version::{TLS12, TLS13};
use crate::{
    ClientConfig, ClientConnection, ServerConfig, ServerConnection, SupportedProtocolVersion,
};

#[path = "unbuffered_tests.rs"]
mod unbuffered;

/// The same bytes from the same seed: a counter run through splitmix64.
#[derive(Debug)]
struct Seeded(AtomicU64);

impl SecureRandom for Seeded {
    fn fill(&self, buf: &mut [u8]) -> Result<(), GetRandomFailed> {
        const GAMMA: u64 = 0x9E37_79B9_7F4A_7C15;
        for chunk in buf.chunks_mut(8) {
            let mut z = self
                .0
                .fetch_add(GAMMA, Ordering::Relaxed)
                .wrapping_add(GAMMA);
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^= z >> 31;
            chunk.copy_from_slice(&z.to_le_bytes()[..chunk.len()]);
        }
        Ok(())
    }
}

/// The random sources of a client's and a server's configs.
struct Randoms([Arc<Seeded>; 2]);

impl Randoms {
    fn new() -> Self {
        Self([1, 2].map(|seed| Arc::new(Seeded(AtomicU64::new(seed)))))
    }

    /// Where both sources stand.
    fn mark(&self) -> [u64; 2] {
        let [client, server] = &self.0;
        [client, server].map(|random| random.0.load(Ordering::Relaxed))
    }

    /// Puts both sources back to `mark`, as a fork of the world would have
    /// them.
    fn rewind(&self, mark: [u64; 2]) {
        for (random, at) in self.0.iter().zip(mark) {
            random.0.store(at, Ordering::Relaxed);
        }
    }
}

fn provider(random: &Arc<Seeded>) -> Arc<CryptoProvider> {
    Arc::new(CryptoProvider {
        secure_random: random.clone(),
        ..default_provider()
    })
}

/// A client and a server config of their own, each with a random source
/// seeded the same way every time.
fn configs(
    version: &'static SupportedProtocolVersion,
) -> (Arc<ClientConfig>, Arc<ServerConfig>, Randoms) {
    shaped_configs(version, Shape::Ordinary)
}

#[derive(Clone, Copy, Debug)]
enum Shape {
    Ordinary,
    Retry,
    ClientAuth,
}

#[derive(Debug)]
struct ClientVerifier;

#[derive(Debug)]
struct FixedTime;

impl crate::time_provider::TimeProvider for FixedTime {
    fn current_time(&self) -> Option<pki_types::UnixTime> {
        Some(pki_types::UnixTime::since_unix_epoch(
            core::time::Duration::from_secs(1_700_000_000),
        ))
    }
}

impl crate::server::danger::ClientCertVerifier for ClientVerifier {
    fn root_hint_subjects(&self) -> &[crate::DistinguishedName] {
        &[]
    }

    fn verify_client_cert(
        &self,
        end_entity: &CertificateDer<'_>,
        _: &[CertificateDer<'_>],
        _: pki_types::UnixTime,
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

fn shaped_configs(
    version: &'static SupportedProtocolVersion,
    shape: Shape,
) -> (Arc<ClientConfig>, Arc<ServerConfig>, Randoms) {
    let randoms = Randoms::new();
    let chain = alloc::vec![CertificateDer::from(
        &include_bytes!("../../../tests/it/fixtures/tls/ed25519.cert.der")[..]
    )];
    let key = PrivateKeyDer::try_from(
        &include_bytes!("../../../tests/it/fixtures/tls/ed25519.key.der")[..],
    )
    .unwrap()
    .clone_key();
    let mut server_provider = provider(&randoms.0[0]);
    if matches!(shape, Shape::Retry) {
        Arc::make_mut(&mut server_provider).kx_groups =
            alloc::vec![Arc::new(*crate::crypto::ring::kx_group::SECP384R1)];
    }
    let server = ServerConfig::builder_with_provider(server_provider)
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
    let mut client_provider = provider(&randoms.0[1]);
    if matches!(shape, Shape::Retry) {
        Arc::make_mut(&mut client_provider).kx_groups = alloc::vec![
            Arc::new(*crate::crypto::ring::kx_group::X25519),
            Arc::new(*crate::crypto::ring::kx_group::SECP384R1),
        ];
    }
    let client = ClientConfig::builder_with_provider(client_provider)
        .with_protocol_versions(&[version])
        .unwrap()
        .dangerous()
        .with_custom_certificate_verifier(Arc::new(TrustAnything::default()));
    let mut client = match shape {
        Shape::ClientAuth => client.with_client_auth_cert(chain, key).unwrap(),
        _ => client.with_no_client_auth(),
    };
    client.time_provider = Arc::new(FixedTime);
    server.time_provider = Arc::new(FixedTime);
    (Arc::new(client), Arc::new(server), randoms)
}

fn client(config: Arc<ClientConfig>) -> ClientConnection {
    ClientConnection::new(config, ServerName::try_from("testserver.com").unwrap()).unwrap()
}

/// A client and a server that have not spoken yet.
fn pair(
    version: &'static SupportedProtocolVersion,
) -> (ClientConnection, ServerConnection, Randoms) {
    shaped_pair(version, Shape::Ordinary)
}

/// One thing the two ends do.
#[derive(Clone, Copy, Debug)]
enum Step {
    /// The client's queued records go to the server, which reads them.
    ToServer,
    /// The server's queued records go to the client, which reads them.
    ToClient,
    /// One server record reaches the client, preserving intermediate handshake states.
    ToClientRecord,
    ClientWrites(&'static [u8]),
    ServerWrites(&'static [u8]),
    /// The client asks for new traffic keys, in TLS 1.3.
    ClientUpdatesKeys,
    ClientCloses,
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

fn run(client: &mut ClientConnection, server: &mut ServerConnection, steps: &[Step]) -> Vec<Seen> {
    run_with_records(client, server, steps, &mut VecDeque::new())
}

fn run_with_records(
    client: &mut ClientConnection,
    server: &mut ServerConnection,
    steps: &[Step],
    pending: &mut VecDeque<Vec<u8>>,
) -> Vec<Seen> {
    steps
        .iter()
        .map(|step| match *step {
            Step::ToServer => {
                let mut records = Vec::new();
                while client.wants_write() {
                    client.write_tls(&mut records).unwrap();
                }
                let mut rest = &records[..];
                while !rest.is_empty() {
                    server.read_tls(&mut rest).unwrap();
                    server.process_new_packets().unwrap();
                }
                let read = read_all(&mut server.reader());
                Seen::Crossed { records, read }
            }
            Step::ToClient => {
                let mut records = Vec::new();
                while server.wants_write() {
                    server.write_tls(&mut records).unwrap();
                }
                let mut rest = &records[..];
                while !rest.is_empty() {
                    client.read_tls(&mut rest).unwrap();
                    client.process_new_packets().unwrap();
                }
                let read = read_all(&mut client.reader());
                Seen::Crossed { records, read }
            }
            Step::ToClientRecord => {
                if pending.is_empty() {
                    let mut header = [0; 5];
                    let mut output = &mut header[..];
                    while !output.is_empty() {
                        assert!(server.write_tls(&mut output).unwrap() > 0);
                    }
                    let size = usize::from(u16::from_be_bytes([header[3], header[4]]));
                    let mut records = header.to_vec();
                    records.resize(5 + size, 0);
                    let mut output = &mut records[5..];
                    while !output.is_empty() {
                        assert!(server.write_tls(&mut output).unwrap() > 0);
                    }
                    if server.protocol_version() == Some(crate::ProtocolVersion::TLSv1_2)
                        && !client.core.common_state.record_layer.is_decrypting()
                        && header[0] == u8::from(crate::ContentType::Handshake)
                    {
                        // Plaintext handshake messages can occupy separate records without
                        // changing the transcript. Keep the certificate request separate
                        // from the server's hello done so the client retains its signer.
                        let mut messages = &records[5..];
                        while !messages.is_empty() {
                            assert!(messages.len() >= 4);
                            let size = 4
                                + ((usize::from(messages[1]) << 16)
                                    | (usize::from(messages[2]) << 8)
                                    | usize::from(messages[3]));
                            assert!(size <= messages.len());
                            let mut record = header.to_vec();
                            record[3..5]
                                .copy_from_slice(&u16::try_from(size).unwrap().to_be_bytes());
                            record.extend_from_slice(&messages[..size]);
                            pending.push_back(record);
                            messages = &messages[size..];
                        }
                    } else {
                        pending.push_back(records);
                    }
                }
                let records = pending.pop_front().unwrap();
                client.read_tls(&mut &records[..]).unwrap();
                client.process_new_packets().unwrap();
                let read = read_all(&mut client.reader());
                Seen::Crossed { records, read }
            }
            Step::ClientWrites(data) => Seen::Took(client.writer().write(data).unwrap()),
            Step::ServerWrites(data) => Seen::Took(server.writer().write(data).unwrap()),
            Step::ClientUpdatesKeys => Seen::KeyUpdate(client.refresh_traffic_keys().is_ok()),
            Step::ClientCloses => Seen::Closed(client.send_close_notify()),
        })
        .collect()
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

#[test]
fn a_fork_at_any_step_goes_on_as_the_straight_run_does() {
    for version in [&TLS12, &TLS13] {
        let (mut client, mut server, _) = pair(version);
        let straight = run(&mut client, &mut server, STEPS);
        assert!(!client.is_handshaking() && !server.is_handshaking());
        assert!(
            straight.iter().any(
                |seen| matches!(seen, Seen::Crossed { read, .. } if read == b"under new keys")
            ),
            "{version:?}: the run reached its traffic"
        );

        for at in 0..=STEPS.len() {
            let (mut client, mut server, randoms) = pair(version);
            let before = run(&mut client, &mut server, &STEPS[..at]);
            assert_eq!(before[..], straight[..at], "{version:?}, before step {at}");
            let (mut forked_client, mut forked_server) = (client.fork(), server.fork());
            let mark = randoms.mark();
            let original = run(&mut client, &mut server, &STEPS[at..]);
            randoms.rewind(mark);
            let forked = run(&mut forked_client, &mut forked_server, &STEPS[at..]);
            assert_eq!(
                original[..],
                straight[at..],
                "{version:?}, original from step {at}"
            );
            assert_eq!(
                forked[..],
                straight[at..],
                "{version:?}, fork from step {at}"
            );
        }
    }
}

fn shaped_pair(
    version: &'static SupportedProtocolVersion,
    shape: Shape,
) -> (ClientConnection, ServerConnection, Randoms) {
    let (client_config, server_config, randoms) = shaped_configs(version, shape);
    (
        client(client_config),
        ServerConnection::new(server_config).unwrap(),
        randoms,
    )
}

fn check_interleaved_handshake(version: &'static SupportedProtocolVersion, shape: Shape) {
    let (mut client, mut server, _) = shaped_pair(version, shape);
    let mut steps = Vec::new();
    let mut straight = Vec::new();
    let mut pending = VecDeque::new();
    let mut retained_client_auth = false;
    while client.is_handshaking()
        || server.is_handshaking()
        || client.wants_write()
        || server.wants_write()
        || !pending.is_empty()
    {
        let step = if client.wants_write() {
            Step::ToServer
        } else {
            assert!(
                server.wants_write() || !pending.is_empty(),
                "the handshake must make progress"
            );
            Step::ToClientRecord
        };
        straight.extend(run_with_records(
            &mut client,
            &mut server,
            &[step],
            &mut pending,
        ));
        retained_client_auth |= match version.version {
            crate::ProtocolVersion::TLSv1_2 => matches!(
                &**client.core.state.as_ref().unwrap(),
                crate::client::state::NextState::Tls12ServerDone(_)
            ),
            crate::ProtocolVersion::TLSv1_3 => matches!(
                &**client.core.state.as_ref().unwrap(),
                crate::client::state::NextState::Tls13Finished(_)
            ),
            _ => unreachable!(),
        };
        steps.push(step);
    }
    match shape {
        Shape::Retry => {
            assert_eq!(
                client.negotiated_key_exchange_group().unwrap().name(),
                crate::NamedGroup::secp384r1
            );
            assert_eq!(
                client.handshake_kind(),
                Some(crate::HandshakeKind::FullWithHelloRetryRequest)
            );
            assert_eq!(
                server.handshake_kind(),
                Some(crate::HandshakeKind::FullWithHelloRetryRequest)
            );
        }
        Shape::ClientAuth => {
            assert!(
                retained_client_auth,
                "a fork point retains the client's authentication details"
            );
            assert!(server
                .peer_certificates()
                .is_some_and(|chain| !chain.is_empty()));
        }
        Shape::Ordinary => unreachable!(),
    }
    let traffic = &STEPS[6..];
    straight.extend(run(&mut client, &mut server, traffic));
    steps.extend_from_slice(traffic);
    assert!(straight
        .iter()
        .any(|seen| matches!(seen, Seen::Crossed { read, .. } if read == b"under new keys")));

    for at in 0..=steps.len() {
        let (mut client, mut server, randoms) = shaped_pair(version, shape);
        let mut pending = VecDeque::new();
        assert_eq!(
            run_with_records(&mut client, &mut server, &steps[..at], &mut pending),
            straight[..at]
        );
        let (mut forked_client, mut forked_server) = (client.fork(), server.fork());
        let mut forked_pending = pending.clone();
        let mut original_randoms = randoms.mark();
        let mut forked_randoms = original_randoms;
        for (index, step) in steps.iter().enumerate().skip(at) {
            randoms.rewind(original_randoms);
            let original = run_with_records(&mut client, &mut server, &[*step], &mut pending);
            original_randoms = randoms.mark();
            randoms.rewind(forked_randoms);
            let forked = run_with_records(
                &mut forked_client,
                &mut forked_server,
                &[*step],
                &mut forked_pending,
            );
            forked_randoms = randoms.mark();
            assert_eq!(
                original[0], straight[index],
                "{version:?}, {shape:?}, original at {index}, forked at {at}"
            );
            assert_eq!(
                forked[0], straight[index],
                "{version:?}, {shape:?}, fork at {index}, forked at {at}"
            );
        }
        for (client, server) in [(&client, &server), (&forked_client, &forked_server)] {
            assert!(!client.is_handshaking() && !server.is_handshaking());
            assert_eq!(client.protocol_version(), Some(version.version));
            assert_eq!(server.protocol_version(), Some(version.version));
            if matches!(shape, Shape::ClientAuth) {
                assert!(server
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
    fn pair() -> (ClientConnection, ServerConnection, Randoms) {
        let (client_config, server_config, randoms) = configs(&TLS13);
        let mut server_config = (*server_config).clone();
        server_config.max_early_data_size = 0;
        let client = ClientConnection::new(
            client_config,
            Version::V1,
            ServerName::try_from("testserver.com").unwrap(),
            b"client parameters".to_vec(),
        )
        .unwrap();
        let server = ServerConnection::new(
            Arc::new(server_config),
            Version::V1,
            Arc::new(|client: &[u8]| ServerAnswer {
                version: Version::V1,
                params: [b"answering ", client].concat(),
            }),
        )
        .unwrap();
        (client, server, randoms)
    }

    /// Moves `from`'s handshake data to `to`, a piece at a time, as QUIC
    /// carries each encryption level's data apart.
    fn flight(from: &mut crate::quic::Connection, to: &mut crate::quic::Connection) -> Flight {
        let mut written = Vec::new();
        loop {
            let mut data = Vec::new();
            let change = from.write_hs(&mut data);
            if data.is_empty() && change.is_none() {
                break;
            }
            if !data.is_empty() {
                to.read_hs(&data).unwrap();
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
        steps: core::ops::Range<usize>,
    ) -> Vec<Flight> {
        steps
            .map(|step| match step % 2 {
                0 => flight(client, server),
                _ => flight(server, client),
            })
            .collect()
    }

    const FLIGHTS: usize = 4;

    #[test]
    fn a_server_forked_waiting_for_its_hello_and_after_goes_on_as_the_straight_run_does() {
        let (client, server, _) = pair();
        let (mut client, mut server) = (client.into(), server.into());
        let straight = run(&mut client, &mut server, 0..FLIGHTS);
        assert!(!client.is_handshaking() && !server.is_handshaking());
        assert_eq!(
            client.quic_transport_parameters(),
            Some(&b"answering client parameters"[..]),
            "the server's answer reached the client"
        );

        for at in 0..=FLIGHTS {
            let (client, server, randoms) = pair();
            let (mut client, mut server) = (client.into(), server.into());
            let before = run(&mut client, &mut server, 0..at);
            assert_eq!(before[..], straight[..at], "before flight {at}");
            let (mut forked_client, mut forked_server) = (client.fork(), server.fork());
            let mark = randoms.mark();
            let original = run(&mut client, &mut server, at..FLIGHTS);
            randoms.rewind(mark);
            let forked = run(&mut forked_client, &mut forked_server, at..FLIGHTS);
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
    let (client_config, server_config, _randoms) = configs(&TLS13);
    let mut client = client(client_config);
    let mut server = ServerConnection::with_budget(
        server_config,
        crate::budget::BudgetHandle::from_shared(room.clone()),
    )
    .unwrap();
    run(&mut client, &mut server, &STEPS[..3]);
    let charged = room.used();
    assert!(charged > 0);

    let mut fork = server.fork();
    assert!(fork.core.common_state.account.is_none());
    assert_eq!(
        room.used(),
        charged,
        "forking charged the original's budget"
    );
    run(&mut client.fork(), &mut fork, &STEPS[3..]);
    drop(fork);
    assert_eq!(
        room.used(),
        charged,
        "the fork gave back what it never took"
    );
}
