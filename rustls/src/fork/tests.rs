//! A client and a server forked mid-handshake and after it go on as the
//! straight run does: the original and the fork each send the same records,
//! and read the same plaintext, as a run that was never forked.
//!
//! Every run draws its randomness from a seeded source and signs with
//! Ed25519, which is deterministic, so two runs of the same steps are the
//! same run.
//!
//! The random source lives in each side's config, and a fork of a
//! connection shares its config with the original (see the module above).
//! So a fork taken before a draw would draw the bytes after the original's.
//! The forks here are taken at every step after the last draw, which is in
//! the middle of the handshake, and the test checks that neither run draws
//! again. The server sends no TLS 1.3 tickets for the same reason: issuing
//! one draws from the random source and writes the config's session store.

use alloc::vec::Vec;
use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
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

/// The same bytes from the same seed: a counter run through splitmix64. It
/// counts its draws.
#[derive(Debug)]
struct Seeded {
    state: AtomicU64,
    draws: AtomicUsize,
}

impl Seeded {
    fn new(seed: u64) -> Arc<Self> {
        Arc::new(Self {
            state: AtomicU64::new(seed),
            draws: AtomicUsize::new(0),
        })
    }
}

impl SecureRandom for Seeded {
    fn fill(&self, buf: &mut [u8]) -> Result<(), GetRandomFailed> {
        const GAMMA: u64 = 0x9E37_79B9_7F4A_7C15;
        self.draws.fetch_add(1, Ordering::Relaxed);
        for chunk in buf.chunks_mut(8) {
            let mut z = self
                .state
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
    /// How many draws both have made.
    fn draws(&self) -> usize {
        self.0
            .iter()
            .map(|random| random.draws.load(Ordering::Relaxed))
            .sum()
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
    let randoms = Randoms([Seeded::new(1), Seeded::new(2)]);
    let chain = alloc::vec![CertificateDer::from(
        &include_bytes!("../../../tests/it/fixtures/tls/ed25519.cert.der")[..]
    )];
    let key = PrivateKeyDer::try_from(
        &include_bytes!("../../../tests/it/fixtures/tls/ed25519.key.der")[..],
    )
    .unwrap()
    .clone_key();
    let mut server = ServerConfig::builder_with_provider(provider(&randoms.0[0]))
        .with_protocol_versions(&[version])
        .unwrap()
        .with_no_client_auth()
        .with_single_cert(chain, key)
        .unwrap();
    server.send_tls13_tickets = 0;
    let client = ClientConfig::builder_with_provider(provider(&randoms.0[1]))
        .with_protocol_versions(&[version])
        .unwrap()
        .dangerous()
        .with_custom_certificate_verifier(Arc::new(TrustAnything::default()))
        .with_no_client_auth();
    (Arc::new(client), Arc::new(server), randoms)
}

fn client(config: Arc<ClientConfig>) -> ClientConnection {
    ClientConnection::new(config, ServerName::try_from("testserver.com").unwrap()).unwrap()
}

/// A client and a server that have not spoken yet.
fn pair(
    version: &'static SupportedProtocolVersion,
) -> (ClientConnection, ServerConnection, Randoms) {
    let (client_config, server_config, randoms) = configs(version);
    (
        client(client_config),
        ServerConnection::new(server_config).unwrap(),
        randoms,
    )
}

/// One thing the two ends do.
#[derive(Clone, Copy, Debug)]
enum Step {
    /// The client's queued records go to the server, which reads them.
    ToServer,
    /// The server's queued records go to the client, which reads them.
    ToClient,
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
fn a_fork_mid_handshake_and_after_it_goes_on_as_the_straight_run_does() {
    for version in [&TLS12, &TLS13] {
        // The straight run, a step at a time, noting after each step whether
        // either end is still in the handshake and how many draws were made.
        let (mut client, mut server, randoms) = pair(version);
        let mut straight = Vec::new();
        let mut handshaking = Vec::new();
        let mut draws = Vec::new();
        for step in STEPS {
            straight.extend(run(&mut client, &mut server, core::slice::from_ref(step)));
            handshaking.push(client.is_handshaking() || server.is_handshaking());
            draws.push(randoms.draws());
        }
        assert!(
            !handshaking[STEPS.len() - 1],
            "{version:?}: the handshake ended"
        );
        assert!(
            straight.iter().any(
                |seen| matches!(seen, Seen::Crossed { read, .. } if read == b"under new keys")
            ),
            "{version:?}: the run reached its traffic"
        );

        // Fork after step `at - 1`, from the first step after the last draw.
        let quiet = draws
            .iter()
            .rposition(|&made| made != draws[STEPS.len() - 1])
            .map_or(0, |last_different| last_different + 1)
            + 1;
        assert!(
            handshaking[quiet - 1],
            "{version:?}: the first fork is taken mid-handshake"
        );
        for at in quiet..=STEPS.len() {
            let (mut client, mut server, randoms) = pair(version);
            let before = run(&mut client, &mut server, &STEPS[..at]);
            assert_eq!(before[..], straight[..at], "{version:?}, before step {at}");
            let drawn = randoms.draws();

            let (mut forked_client, mut forked_server) = (client.fork(), server.fork());
            let original = run(&mut client, &mut server, &STEPS[at..]);
            let forked = run(&mut forked_client, &mut forked_server, &STEPS[at..]);
            assert_eq!(
                randoms.draws(),
                drawn,
                "{version:?}: a draw after step {at}"
            );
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
