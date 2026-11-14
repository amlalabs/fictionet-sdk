//! Record-level replay and interoperability of the public TLS provider.

use std::io::{Read, Write};
use std::sync::{Arc, Mutex};
use std::time::{Duration, UNIX_EPOCH};

use fictionet::stdlib::services::tls;
use fictionet::{Cx, Seed, block_on};
use rustls::budget::crypto::{CryptoBox, CryptoRoom};
use rustls::client::ClientSessionMemoryCache;
use rustls::crypto::{GetRandomFailed, SecureRandom};
use rustls::pki_types::{CertificateDer, PrivateKeyDer, UnixTime};
use rustls::server::ServerSessionMemoryCache;
use rustls::sign::SigningKey;
use rustls::{
    ClientConfig, ClientConnection, Connection, HandshakeKind, NamedGroup, RootCertStore, RunState,
    ServerConnection, SupportedProtocolVersion,
};

/// Starts an exchange in an unbudgeted room of the size the group declares,
/// drawing its secret from `random`.
fn start(
    group: &dyn rustls::crypto::SupportedKxGroup,
    random: &mut dyn SecureRandom,
) -> rustls::crypto::ActiveExchange {
    let mut room = CryptoRoom::new(None);
    assert!(room.reserve(group.start_room()));
    group.start(&mut room, random).unwrap()
}

/// A random stream from `seed`, as a connection's run state holds one.
fn random(seed: u64) -> Box<dyn SecureRandom> {
    Box::new(fictionet::Stream::new(Seed::from_u64(seed)))
}

/// Picks a signer in an unbudgeted room of the size the key declares.
fn signer(key: &dyn SigningKey, offered: &[rustls::SignatureScheme]) -> Option<Signer> {
    let mut room = CryptoRoom::new(None);
    assert!(room.reserve(key.signing_size().unwrap()));
    let signer = key.choose_scheme(offered, &mut room).unwrap()?;
    Some(Signer { signer, room })
}

/// A chosen signer with the rest of the room its key declared.
struct Signer {
    signer: CryptoBox<dyn rustls::sign::Signer>,
    room: CryptoRoom,
}

impl Signer {
    fn scheme(&self) -> rustls::SignatureScheme {
        self.signer.scheme()
    }

    fn sign(&mut self, message: &[u8], random: &mut dyn SecureRandom) -> Vec<u8> {
        self.signer
            .sign(message, &mut self.room, random)
            .unwrap()
            .to_vec()
    }
}

struct Fixture {
    cert: &'static [u8],
    key: &'static [u8],
}
macro_rules! fixture {
    ($name:literal) => {
        Fixture {
            cert: include_bytes!(concat!("fixtures/tls/", $name, ".cert.der")),
            key: include_bytes!(concat!("fixtures/tls/", $name, ".key.der")),
        }
    };
}
const P256: Fixture = fixture!("p256");
const P384: Fixture = fixture!("p384");
const ED25519: Fixture = fixture!("ed25519");
const RSA: Fixture = fixture!("rsa");
// The fixtures are valid in 2030; wall time never enters replay verification.
const DATE: u64 = 1_893_456_000;

/// The run state both ends of the exchanges share: the run's randomness,
/// the world's date `DATE` plus the run's clock, and both ends' session
/// stores, so a later exchange resumes an earlier one's session.
fn run_state(cx: &Cx) -> RunState {
    RunState {
        server_sessions: Box::new(ServerSessionMemoryCache::new(256)),
        client_sessions: Box::new(ClientSessionMemoryCache::new(256)),
        ..fictionet::run::tls_state(cx, UNIX_EPOCH + Duration::from_secs(DATE))
    }
}

/// Sets `shared`'s time to the world's date now.
fn set_time(shared: &mut RunState, cx: &Cx) {
    shared.now = UnixTime::since_unix_epoch(Duration::from_secs(DATE) + cx.now().since_start());
}

#[derive(Debug, Default, PartialEq, Eq)]
struct Records {
    client: Vec<u8>,
    server: Vec<u8>,
}

fn transfer(
    from: &mut Connection,
    to: &mut Connection,
    log: &mut Vec<u8>,
    shared: &mut RunState,
) -> bool {
    if !from.wants_write() {
        return false;
    }
    let mut bytes = Vec::new();
    from.write_tls(&mut bytes).unwrap();
    assert!(!bytes.is_empty());
    log.extend_from_slice(&bytes);
    let mut input = bytes.as_slice();
    while !input.is_empty() {
        assert!(to.read_tls(&mut input).unwrap() > 0);
        to.process_new_packets(shared).unwrap();
    }
    true
}

fn pump(
    client: &mut Connection,
    server: &mut Connection,
    records: &mut Records,
    shared: &mut RunState,
) {
    for _ in 0..32 {
        let a = transfer(client, server, &mut records.client, shared);
        let b = transfer(server, client, &mut records.server, shared);
        if !a && !b {
            assert!(!client.is_handshaking());
            assert!(!server.is_handshaking());
            return;
        }
    }
    panic!("TLS did not quiesce");
}

fn configs(
    fixture: &Fixture,
    version: &'static SupportedProtocolVersion,
    group: NamedGroup,
    stock_client: bool,
    stock_server: bool,
) -> (Arc<ClientConfig>, Arc<rustls::ServerConfig>) {
    let provider = |stock| {
        let mut p = if stock {
            rustls::crypto::ring::default_provider()
        } else {
            tls::crypto_provider()
        };
        p.kx_groups.retain(|g| g.name() == group);
        assert_eq!(p.kx_groups.len(), 1);
        Arc::new(p)
    };
    let cert = CertificateDer::from(fixture.cert.to_vec());
    let key = PrivateKeyDer::try_from(fixture.key.to_vec()).unwrap();
    let mut roots = RootCertStore::empty();
    roots.add(cert.clone()).unwrap();
    let client = ClientConfig::builder_with_provider(provider(stock_client))
        .with_protocol_versions(&[version])
        .unwrap()
        .with_root_certificates(roots)
        .with_no_client_auth();
    let server = rustls::ServerConfig::builder_with_provider(provider(stock_server))
        .with_protocol_versions(&[version])
        .unwrap()
        .with_no_client_auth()
        .with_single_cert(vec![cert], key)
        .unwrap();
    (Arc::new(client), Arc::new(server))
}

fn exchange(
    client_config: Arc<ClientConfig>,
    server_config: Arc<rustls::ServerConfig>,
    group: NamedGroup,
    version: &'static SupportedProtocolVersion,
    resumed: bool,
    shared: &mut RunState,
) -> Records {
    let mut client = Connection::Client(
        ClientConnection::new(client_config, "localhost".try_into().unwrap(), shared).unwrap(),
    );
    let mut server = Connection::Server(ServerConnection::new(server_config, shared).unwrap());
    let mut records = Records::default();
    pump(&mut client, &mut server, &mut records, shared);
    let expected = if resumed {
        HandshakeKind::Resumed
    } else {
        HandshakeKind::Full
    };
    assert_eq!(client.handshake_kind(), Some(expected));
    assert_eq!(server.handshake_kind(), Some(expected));
    assert_eq!(client.protocol_version(), Some(version.version));
    assert_eq!(server.protocol_version(), Some(version.version));
    // TLS 1.2 abbreviated handshakes reuse the session's secret without ECDHE.
    if !resumed || version.version == rustls::ProtocolVersion::TLSv1_3 {
        assert_eq!(
            client.negotiated_key_exchange_group().unwrap().name(),
            group
        );
        assert_eq!(
            server.negotiated_key_exchange_group().unwrap().name(),
            group
        );
    }
    client
        .writer()
        .write_all(b"client application data")
        .unwrap();
    server
        .writer()
        .write_all(b"server application data")
        .unwrap();
    pump(&mut client, &mut server, &mut records, shared);
    let mut received = [0; 23];
    client.reader().read_exact(&mut received).unwrap();
    assert_eq!(&received, b"server application data");
    server.reader().read_exact(&mut received).unwrap();
    assert_eq!(&received, b"client application data");
    if version.version == rustls::ProtocolVersion::TLSv1_3 {
        client.refresh_traffic_keys().unwrap();
        server.refresh_traffic_keys().unwrap();
        pump(&mut client, &mut server, &mut records, shared);
        client.writer().write_all(b"updated").unwrap();
        server.writer().write_all(b"updated").unwrap();
        pump(&mut client, &mut server, &mut records, shared);
        let mut updated = [0; 7];
        client.reader().read_exact(&mut updated).unwrap();
        assert_eq!(&updated, b"updated");
        server.reader().read_exact(&mut updated).unwrap();
        assert_eq!(&updated, b"updated");
    }
    assert!(client.send_close_notify());
    assert!(server.send_close_notify());
    pump(&mut client, &mut server, &mut records, shared);
    assert_eq!(client.reader().read(&mut received).unwrap(), 0);
    assert_eq!(server.reader().read(&mut received).unwrap(), 0);
    records
}

fn replay(
    seed: u64,
    fixture: &'static Fixture,
    version: &'static SupportedProtocolVersion,
    group: NamedGroup,
) -> Vec<Records> {
    let output = Arc::new(Mutex::new(Vec::new()));
    let result = output.clone();
    block_on(fictionet::lab(Seed::from_u64(seed), move |cx| async move {
        let (client, server) = configs(fixture, version, group, false, false);
        let mut shared = run_state(&cx);
        for resumed in [false, true, true] {
            set_time(&mut shared, &cx);
            let records = exchange(
                client.clone(),
                server.clone(),
                group,
                version,
                resumed,
                &mut shared,
            );
            result.lock().unwrap().push(records);
            cx.sleep(Duration::from_secs(1)).await?;
        }
        Ok(())
    }))
    .unwrap();
    Arc::try_unwrap(output).unwrap().into_inner().unwrap()
}

fn deterministic(
    fixture: &'static Fixture,
    version: &'static SupportedProtocolVersion,
    group: NamedGroup,
) {
    let first = replay(41, fixture, version, group);
    assert_eq!(first, replay(41, fixture, version, group));
    let different = replay(42, fixture, version, group);
    for (a, b) in first.iter().zip(&different) {
        assert_ne!(a.client, b.client);
        assert_ne!(a.server, b.server);
    }
}

macro_rules! matrix {
    ($module:ident, $fixture:ident) => {
        mod $module {
            use super::*;
            #[test]
            fn tls12_x25519() {
                deterministic(&$fixture, &rustls::version::TLS12, NamedGroup::X25519);
            }
            #[test]
            fn tls12_p256() {
                deterministic(&$fixture, &rustls::version::TLS12, NamedGroup::secp256r1);
            }
            #[test]
            fn tls12_p384() {
                deterministic(&$fixture, &rustls::version::TLS12, NamedGroup::secp384r1);
            }
            #[test]
            fn tls13_x25519() {
                deterministic(&$fixture, &rustls::version::TLS13, NamedGroup::X25519);
            }
            #[test]
            fn tls13_p256() {
                deterministic(&$fixture, &rustls::version::TLS13, NamedGroup::secp256r1);
            }
            #[test]
            fn tls13_p384() {
                deterministic(&$fixture, &rustls::version::TLS13, NamedGroup::secp384r1);
            }
        }
    };
}
matrix!(ecdsa_p256, P256);
matrix!(ecdsa_p384, P384);
matrix!(ed25519, ED25519);
matrix!(rsa_cert, RSA);

#[test]
fn real_time_stock_ring_interop() {
    block_on(fictionet::run(Seed::from_u64(87), |cx| async move {
        for fixture in [&P256, &P384, &ED25519, &RSA] {
            for version in [&rustls::version::TLS12, &rustls::version::TLS13] {
                for group in [
                    NamedGroup::X25519,
                    NamedGroup::secp256r1,
                    NamedGroup::secp384r1,
                ] {
                    for stock_client in [false, true] {
                        let (client, server) =
                            configs(fixture, version, group, stock_client, !stock_client);
                        let mut shared = run_state(&cx);
                        set_time(&mut shared, &cx);
                        exchange(
                            client.clone(),
                            server.clone(),
                            group,
                            version,
                            false,
                            &mut shared,
                        );
                        set_time(&mut shared, &cx);
                        exchange(client, server, group, version, true, &mut shared);
                    }
                }
            }
        }
        Ok(())
    }))
    .unwrap();
}

#[test]
fn provider_preserves_ring_preferences() {
    let ours = tls::crypto_provider();
    let ring = rustls::crypto::ring::default_provider();
    assert_eq!(ours.cipher_suites, ring.cipher_suites);
    assert_eq!(
        ours.kx_groups.iter().map(|g| g.name()).collect::<Vec<_>>(),
        ring.kx_groups.iter().map(|g| g.name()).collect::<Vec<_>>()
    );
    assert_eq!(
        ours.signature_verification_algorithms.supported_schemes(),
        ring.signature_verification_algorithms.supported_schemes()
    );
}

#[test]
fn invalid_key_shares() {
    block_on(fictionet::lab(Seed::from_u64(42), |cx| async move {
        let provider = tls::crypto_provider();
        let mut shared = fictionet::run::tls_state(&cx, UNIX_EPOCH);
        let mut begin =
            |group: &dyn rustls::crypto::SupportedKxGroup| start(group, shared.random.as_mut());
        for group in &provider.kx_groups {
            let len = match group.name() {
                NamedGroup::X25519 => 32,
                NamedGroup::secp256r1 => 65,
                NamedGroup::secp384r1 => 97,
                _ => unreachable!(),
            };
            for invalid in [vec![], vec![0; len - 1], vec![0; len], vec![0; len + 1]] {
                assert!(begin(&**group).complete(&invalid).is_err());
            }
            if group.name() == NamedGroup::X25519 {
                let mut low_order = [0; 32];
                low_order[0] = 1;
                assert!(begin(&**group).complete(&low_order).is_err());
            } else {
                let mut off_curve = vec![0; len];
                off_curve[0] = 4;
                assert!(begin(&**group).complete(&off_curve).is_err());
                let public = begin(&**group).pub_key().to_vec();
                let mut compressed = public[..=(len - 1) / 2].to_vec();
                compressed[0] = 2;
                assert!(begin(&**group).complete(&compressed).is_err());
            }
        }
        Ok(())
    }))
    .unwrap();
}

/// A run state reads the world's date when it is made, and a [`tls::RunClock`]
/// moves its time on with the run's clock.
#[test]
fn run_state_uses_run_clock() {
    block_on(fictionet::lab(Seed::from_u64(11), |cx| async move {
        let start = UNIX_EPOCH + Duration::from_secs(DATE);
        let mut shared = fictionet::run::tls_state(&cx, start);
        assert_eq!(shared.now.as_secs(), DATE);
        let mut clock = tls::RunClock::default();
        clock.tick(&mut shared, cx.now());
        assert_eq!(shared.now.as_secs(), DATE);
        cx.sleep(Duration::from_secs(9)).await?;
        assert_eq!(fictionet::run::tls_state(&cx, start).now.as_secs(), DATE + 9);
        clock.tick(&mut shared, cx.now());
        assert_eq!(shared.now.as_secs(), DATE + 9);
        Ok(())
    }))
    .unwrap();
}

#[test]
fn random_streams_keep_their_place_when_interleaved_and_moved_between_threads() {
    fn exercise(random: &mut dyn SecureRandom) -> Vec<Vec<u8>> {
        let provider = tls::crypto_provider();
        let mut bytes = vec![0; 17];
        random.fill(&mut bytes).unwrap();
        let mut output = vec![bytes];
        for group in &provider.kx_groups {
            output.push(start(&**group, random).pub_key().to_vec());
        }
        let key = provider
            .key_provider
            .load_private_key(PrivateKeyDer::try_from(RSA.key.to_vec()).unwrap())
            .unwrap();
        output.push(
            signer(&*key, &[rustls::SignatureScheme::RSA_PSS_SHA256])
                .unwrap()
                .sign(b"provider isolation", random),
        );
        output
    }
    let mut first = random(71);
    let mut second = random(72);
    let mut first_reference = random(71);
    let mut second_reference = random(72);
    assert_eq!(exercise(&mut *first), exercise(&mut *first_reference));
    assert_eq!(exercise(&mut *second), exercise(&mut *second_reference));
    assert_eq!(exercise(&mut *first), exercise(&mut *first_reference));
    let (mut first, mut first_reference) = std::thread::spawn(move || {
        assert_eq!(exercise(&mut *first), exercise(&mut *first_reference));
        (first, first_reference)
    })
    .join()
    .unwrap();
    assert_eq!(exercise(&mut *second), exercise(&mut *second_reference));
    assert_eq!(exercise(&mut *first), exercise(&mut *first_reference));
    assert_ne!(exercise(&mut *random(71)), exercise(&mut *random(72)));
    let mut forked = {
        let original = random(73);
        original.fork()
    };
    assert_eq!(exercise(&mut *forked), exercise(&mut *random(73)));
}

#[test]
fn rsa_signature_schemes_and_key_encodings() {
    use rsa::pkcs1::{EncodeRsaPrivateKey, EncodeRsaPublicKey};
    use rsa::pkcs8::DecodePrivateKey;
    use rustls::SignatureScheme::*;
    let private = rsa::RsaPrivateKey::from_pkcs8_der(RSA.key).unwrap();
    let public = private.to_public_key().to_pkcs1_der().unwrap();
    let pkcs1 = private.to_pkcs1_der().unwrap();
    let schemes = [
        (RSA_PSS_SHA512, &ring::signature::RSA_PSS_2048_8192_SHA512),
        (RSA_PSS_SHA384, &ring::signature::RSA_PSS_2048_8192_SHA384),
        (RSA_PSS_SHA256, &ring::signature::RSA_PSS_2048_8192_SHA256),
        (
            RSA_PKCS1_SHA512,
            &ring::signature::RSA_PKCS1_2048_8192_SHA512,
        ),
        (
            RSA_PKCS1_SHA384,
            &ring::signature::RSA_PKCS1_2048_8192_SHA384,
        ),
        (
            RSA_PKCS1_SHA256,
            &ring::signature::RSA_PKCS1_2048_8192_SHA256,
        ),
    ];
    let sign = |seed, der: PrivateKeyDer<'static>| {
        let public = public.clone();
        let result = Arc::new(Mutex::new(Vec::new()));
        let output = result.clone();
        block_on(fictionet::lab(Seed::from_u64(seed), |cx| async move {
            let key = tls::crypto_provider()
                .key_provider
                .load_private_key(der)
                .unwrap();
            let mut shared = fictionet::run::tls_state(&cx, UNIX_EPOCH);
            let offered = schemes.iter().rev().map(|(s, _)| *s).collect::<Vec<_>>();
            assert_eq!(signer(&*key, &offered).unwrap().scheme(), RSA_PSS_SHA512);
            for (scheme, verifier) in schemes {
                let mut signer = signer(&*key, &[scheme]).unwrap();
                assert_eq!(signer.scheme(), scheme);
                let signature = signer.sign(b"signature test", shared.random.as_mut());
                ring::signature::UnparsedPublicKey::new(verifier, public.as_bytes())
                    .verify(b"signature test", &signature)
                    .unwrap();
                output.lock().unwrap().push(signature);
            }
            Ok(())
        }))
        .unwrap();
        Arc::try_unwrap(result).unwrap().into_inner().unwrap()
    };
    let first = sign(17, PrivateKeyDer::try_from(RSA.key.to_vec()).unwrap());
    assert_eq!(
        first,
        sign(17, PrivateKeyDer::Pkcs1(pkcs1.as_bytes().to_vec().into()))
    );
    let other = sign(18, PrivateKeyDer::try_from(RSA.key.to_vec()).unwrap());
    for i in 0..3 {
        assert_ne!(first[i], other[i]);
    }
    for i in 3..6 {
        assert_eq!(first[i], other[i]);
    }
}

#[test]
fn ecdsa_sec1_keys_match_pkcs8_and_sign_without_entropy() {
    use p256::pkcs8::DecodePrivateKey;
    #[derive(Debug)]
    struct NoEntropy;
    impl SecureRandom for NoEntropy {
        fn fill(&mut self, _: &mut [u8]) -> Result<(), GetRandomFailed> {
            panic!("ECDSA signing must not consume entropy");
        }
        fn fork(&self) -> Box<dyn SecureRandom> {
            Box::new(NoEntropy)
        }
    }
    let p256 = p256::SecretKey::from_pkcs8_der(P256.key)
        .unwrap()
        .to_sec1_der()
        .unwrap();
    let p384 = p384::SecretKey::from_pkcs8_der(P384.key)
        .unwrap()
        .to_sec1_der()
        .unwrap();
    for (fixture, sec1, scheme) in [
        (
            &P256,
            p256.as_slice(),
            rustls::SignatureScheme::ECDSA_NISTP256_SHA256,
        ),
        (
            &P384,
            p384.as_slice(),
            rustls::SignatureScheme::ECDSA_NISTP384_SHA384,
        ),
    ] {
        let provider = tls::crypto_provider();
        let key = provider
            .key_provider
            .load_private_key(PrivateKeyDer::try_from(fixture.key.to_vec()).unwrap())
            .unwrap();
        let converted = provider
            .key_provider
            .load_private_key(PrivateKeyDer::Sec1(sec1.to_vec().into()))
            .unwrap();
        assert_eq!(key.public_key(), converted.public_key());
        let signature = signer(&*key, &[scheme])
            .unwrap()
            .sign(b"RFC 6979", &mut NoEntropy);
        assert_eq!(
            signature,
            signer(&*converted, &[scheme])
                .unwrap()
                .sign(b"RFC 6979", &mut NoEntropy)
        );
        assert!(signer(&*key, &[rustls::SignatureScheme::ED25519]).is_none());
    }
}
