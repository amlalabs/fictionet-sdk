//! A TLS connection on the SDK's crypto provider
//! (`src/stdlib/services/tls/provider.rs`) draws every random byte from the
//! random stream of the run state it is handed (`rustls::RunState`), and
//! from nothing else. Compiled into `tests/it` as a child of `tls.rs`.
//!
//! The randomness reaches rustls in three places: the run state's stream
//! itself (hello randoms, session IDs, tickets, padding), each key exchange
//! group (the ephemeral secret) and the signing key (RSA blinding and PSS
//! salts; ECDSA here is deterministic, RFC 6979), both of which are handed
//! the run state's stream. If any of them drew from the operating system, a
//! thread-local, the provider or any state shared between connections,
//! then:
//!
//! - two runs with the same seeds would not send the same bytes;
//! - two connections stepped in turn on one thread would not send what
//!   each sends alone;
//! - a part of the provider taken from another provider would change what
//!   a connection sends, or a run state would draw nothing.
//!
//! The tests check all three for each key type (the CA's ECDSA key and an
//! RSA-2048 key), each group (X25519, P-256, P-384) and both versions.

use super::*;
use rustls::budget::crypto::CryptoRoom;
use rustls::client::ClientSessionMemoryCache;
use rustls::crypto::{GetRandomFailed, SecureRandom};
use rustls::server::ServerSessionMemoryCache;
use rustls::{ClientConnection, ConnectionCommon, NamedGroup, RunState, ServerConnection};
use std::io::Write;
use std::sync::atomic::{AtomicU64, Ordering};

/// A seeded stream that counts the bytes drawn from it.
#[derive(Debug)]
struct Counted {
    inner: fictionet::Stream,
    drawn: Arc<AtomicU64>,
}

impl SecureRandom for Counted {
    fn fill(&mut self, out: &mut [u8]) -> Result<(), GetRandomFailed> {
        self.drawn.fetch_add(out.len() as u64, Ordering::Relaxed);
        self.inner.fill(out);
        Ok(())
    }

    fn fork(&self) -> Box<dyn SecureRandom> {
        Box::new(Counted {
            inner: fictionet_buf::Fork::fork(&self.inner),
            drawn: Arc::new(AtomicU64::new(self.drawn.load(Ordering::Relaxed))),
        })
    }
}

/// A run state whose stream is seeded with `seed`, at a fixed date, with
/// session stores on both sides, and the count of the bytes drawn from it.
fn counted(seed: u64) -> (RunState, Arc<AtomicU64>) {
    let drawn = Arc::new(AtomicU64::new(0));
    let random = Counted {
        inner: fictionet::Stream::new(Seed::from_u64(seed)),
        drawn: drawn.clone(),
    };
    let shared = RunState {
        server_sessions: Box::new(ServerSessionMemoryCache::new(256)),
        client_sessions: Box::new(ClientSessionMemoryCache::new(256)),
        ..RunState::new(
            Box::new(random),
            UnixTime::since_unix_epoch(date(2030, 1, 1).duration_since(UNIX_EPOCH).unwrap()),
        )
    };
    (shared, drawn)
}

struct Key {
    chain: Vec<CertificateDer<'static>>,
    key: PrivateKeyDer<'static>,
    roots: RootCertStore,
    name: &'static str,
}

fn ecdsa(fcx: &Cx) -> Key {
    let ca = Ca::new(fcx, "Test CA").unwrap();
    let (chain, key) = issue(fcx, &ca, &["example.test"], 2000, 2100, false);
    Key {
        chain,
        key,
        roots: roots(&ca),
        name: "example.test",
    }
}

fn rsa() -> Key {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/rustls/test-ca/rsa-2048/");
    let read = |name: &str| std::fs::read(format!("{dir}{name}")).unwrap();
    let der = fictionet::stdlib::protocols::x509::pem_decode(&read("end.key"))
        .unwrap()
        .remove(0)
        .data;
    let mut roots = RootCertStore::empty();
    roots.add(CertificateDer::from(read("ca.der"))).unwrap();
    Key {
        chain: vec![
            CertificateDer::from(read("end.der")),
            CertificateDer::from(read("inter.der")),
        ],
        key: PrivateKeyDer::Pkcs8(der.into()),
        roots,
        name: "testserver.com",
    }
}

fn server_on(key: &Key, provider: rustls::crypto::CryptoProvider) -> Arc<ServerConfig> {
    Arc::new(
        ServerConfig::builder_with_provider(Arc::new(provider))
            .with_safe_default_protocol_versions()
            .unwrap()
            .with_no_client_auth()
            .with_single_cert(key.chain.clone(), key.key.clone_key())
            .unwrap(),
    )
}

fn server(key: &Key) -> Arc<ServerConfig> {
    server_on(key, tls::crypto_provider())
}

fn client(
    key: &Key,
    group: NamedGroup,
    version: &'static rustls::SupportedProtocolVersion,
) -> Arc<ClientConfig> {
    let mut provider = tls::crypto_provider();
    provider.kx_groups.retain(|g| g.name() == group);
    assert_eq!(provider.kx_groups.len(), 1);
    Arc::new(
        ClientConfig::builder_with_provider(Arc::new(provider))
            .with_protocol_versions(&[version])
            .unwrap()
            .with_root_certificates(key.roots.clone())
            .with_no_client_auth(),
    )
}

fn drain<D: rustls::SideData>(conn: &mut ConnectionCommon<D>) -> Vec<u8> {
    let mut bytes = Vec::new();
    while conn.wants_write() {
        conn.write_tls(&mut bytes).unwrap();
    }
    bytes
}

fn feed<D: rustls::SideData>(conn: &mut ConnectionCommon<D>, shared: &mut RunState, bytes: &[u8]) {
    let mut rest = bytes;
    while !rest.is_empty() {
        conn.read_tls(&mut rest).unwrap();
        conn.process_new_packets(shared).unwrap();
    }
}

/// One connection: the handshake, a request, a reply, and close_notify
/// both ways. `up` and `down` are every byte each side sent. Each side has
/// a run state of its own.
struct Pair {
    client: ClientConnection,
    server: ServerConnection,
    client_state: RunState,
    server_state: RunState,
    up: Vec<u8>,
    down: Vec<u8>,
    stage: u8,
}

impl Pair {
    fn new(
        key: &Key,
        server: Arc<ServerConfig>,
        mut server_state: RunState,
        client: Arc<ClientConfig>,
        mut client_state: RunState,
    ) -> Pair {
        let name = rustls::pki_types::ServerName::try_from(key.name).unwrap();
        Pair {
            client: ClientConnection::new(client, name, &mut client_state).unwrap(),
            server: ServerConnection::new(server, &mut server_state).unwrap(),
            client_state,
            server_state,
            up: Vec::new(),
            down: Vec::new(),
            stage: 0,
        }
    }

    /// One flight each way; true once both sides have closed.
    fn step(&mut self) -> bool {
        let up = drain(&mut self.client);
        feed(&mut self.server, &mut self.server_state, &up);
        self.up.extend_from_slice(&up);
        let down = drain(&mut self.server);
        feed(&mut self.client, &mut self.client_state, &down);
        self.down.extend_from_slice(&down);
        if self.client.is_handshaking() || self.server.is_handshaking() {
            return false;
        }
        match self.stage {
            0 => {
                self.client.writer().write_all(b"request").unwrap();
                self.server.writer().write_all(b"reply").unwrap();
            }
            1 => {
                assert!(self.client.send_close_notify());
                assert!(self.server.send_close_notify());
            }
            _ => return up.is_empty() && down.is_empty(),
        }
        self.stage += 1;
        false
    }

    fn finish(mut self) -> (Vec<u8>, Vec<u8>) {
        for _ in 0..32 {
            if self.step() {
                return (self.up, self.down);
            }
        }
        panic!("the connection did not finish");
    }
}

/// A connection whose server's and client's run states are seeded `s` and
/// `c`.
fn pair(
    key: &Key,
    group: NamedGroup,
    version: &'static rustls::SupportedProtocolVersion,
    s: u64,
    c: u64,
) -> Pair {
    Pair::new(
        key,
        server(key),
        counted(s).0,
        client(key, group, version),
        counted(c).0,
    )
}

/// The bytes each side sends, with the server's and the client's run
/// states seeded `s` and `c`, and how many bytes each run state's stream
/// gave.
fn run(
    key: &Key,
    group: NamedGroup,
    version: &'static rustls::SupportedProtocolVersion,
    s: u64,
    c: u64,
) -> ((Vec<u8>, Vec<u8>), u64, u64) {
    let ((server_state, server_drawn), (client_state, client_drawn)) = (counted(s), counted(c));
    let pair = Pair::new(
        key,
        server(key),
        server_state,
        client(key, group, version),
        client_state,
    );
    let transcript = pair.finish();
    (
        transcript,
        server_drawn.load(Ordering::Relaxed),
        client_drawn.load(Ordering::Relaxed),
    )
}

const GROUPS: [NamedGroup; 3] = [
    NamedGroup::X25519,
    NamedGroup::secp256r1,
    NamedGroup::secp384r1,
];

fn versions() -> [&'static rustls::SupportedProtocolVersion; 2] {
    [&rustls::version::TLS12, &rustls::version::TLS13]
}

#[test]
fn a_connection_draws_only_from_its_run_state() {
    block_on(lab(Seed::from_u64(30), |fcx| async move {
        for key in [ecdsa(&fcx), rsa()] {
            for group in GROUPS {
                for version in versions() {
                    let what = format!("{} {group:?} {:?}", key.name, version.version);
                    let (first, s1, c1) = run(&key, group, version, 1, 2);
                    let (again, s2, c2) = run(&key, group, version, 1, 2);
                    assert!(
                        first == again,
                        "{what}: the same seeds sent different bytes"
                    );
                    assert_eq!((s1, c1), (s2, c2), "{what}");
                    assert!(s1 > 0 && c1 > 0, "{what}: a run state gave nothing");
                    // The server's bytes follow its own entropy and nothing else.
                    let (other, _, _) = run(&key, group, version, 3, 2);
                    assert!(other.1 != first.1, "{what}: the server ignored its entropy");
                    let (other, _, _) = run(&key, group, version, 1, 4);
                    assert!(other.0 != first.0, "{what}: the client ignored its entropy");
                }
            }
        }
        Ok(())
    }))
    .unwrap();
}

/// The provider's parts hold no randomness of their own: a server whose
/// key-exchange groups or key provider come from another provider sends
/// the same bytes, and one whose run state's stream is seeded otherwise
/// sends different bytes. RSA-PSS draws its salt from the run state's
/// stream, so with the RSA key the signature alone, made with the other
/// stream, also differs; ECDSA signatures are deterministic.
#[test]
fn the_provider_draws_nothing_of_its_own() {
    block_on(lab(Seed::from_u64(31), |fcx| async move {
        for key in [ecdsa(&fcx), rsa()] {
            let version = &rustls::version::TLS13;
            let group = NamedGroup::X25519;
            let reference = run(&key, group, version, 1, 2).0;
            let splice = |part: usize| {
                let base = tls::crypto_provider();
                let other = tls::crypto_provider();
                let provider = match part {
                    0 => rustls::crypto::CryptoProvider {
                        kx_groups: other.kx_groups,
                        ..base
                    },
                    _ => rustls::crypto::CryptoProvider {
                        key_provider: other.key_provider,
                        ..base
                    },
                };
                Pair::new(
                    &key,
                    server_on(&key, provider),
                    counted(1).0,
                    client(&key, group, version),
                    counted(2).0,
                )
                .finish()
            };
            assert!(
                splice(0).1 == reference.1,
                "{}: key exchange drew from elsewhere",
                key.name
            );
            assert!(
                splice(1).1 == reference.1,
                "{}: signing drew from elsewhere",
                key.name
            );
            assert!(
                run(&key, group, version, 9, 2).0.1 != reference.1,
                "{}: the server ignored its run state",
                key.name
            );
        }
        Ok(())
    }))
    .unwrap();
}

#[test]
fn connections_stepped_in_turn_send_what_each_sends_alone() {
    block_on(lab(Seed::from_u64(32), |fcx| async move {
        for key in [ecdsa(&fcx), rsa()] {
            let version = &rustls::version::TLS13;
            let alone_a = run(&key, NamedGroup::X25519, version, 1, 2).0;
            let alone_b = run(&key, NamedGroup::secp256r1, version, 5, 6).0;
            let mut a = pair(&key, NamedGroup::X25519, version, 1, 2);
            let mut b = pair(&key, NamedGroup::secp256r1, version, 5, 6);
            let (mut done_a, mut done_b) = (false, false);
            for _ in 0..32 {
                done_a = done_a || a.step();
                done_b = done_b || b.step();
            }
            assert!(done_a && done_b);
            assert!((a.up, a.down) == alone_a, "{}: connection a", key.name);
            assert!((b.up, b.down) == alone_b, "{}: connection b", key.name);
        }
        Ok(())
    }))
    .unwrap();
}

/// Each key exchange's secret comes from the stream it is handed, for
/// every group of the provider: two streams seeded alike give the same key
/// share, two seeded otherwise give different ones, and two exchanges in
/// turn from one stream, as two connections of one run make, give
/// different ones. A secret that ignored the stream would give one key
/// share for every seed.
#[test]
fn key_shares_follow_the_stream_they_are_handed() {
    for group in tls::crypto_provider().kx_groups {
        let share = |random: &mut dyn SecureRandom| {
            let mut room = CryptoRoom::new(None);
            assert!(room.reserve(group.start_room()));
            group.start(&mut room, random).unwrap().pub_key().to_vec()
        };
        let mut one = fictionet::Stream::new(Seed::from_u64(1));
        let first = share(&mut one);
        let alike = share(&mut fictionet::Stream::new(Seed::from_u64(1)));
        let other = share(&mut fictionet::Stream::new(Seed::from_u64(2)));
        let next = share(&mut one);
        let name = group.name();
        assert!(
            first == alike,
            "{name:?}: the same seed gave another key share"
        );
        assert!(
            first != other,
            "{name:?}: another seed gave the same key share"
        );
        assert!(
            first != next,
            "{name:?}: one stream gave the same key share twice"
        );
    }
}

/// Connections whose run states come from the SDK's own [`fictionet::run::tls_state`],
/// whose stream is `fictionet::Stream` as the provider hands it to rustls,
/// draw from those streams alone: two runs from one lab seed send the same
/// bytes, and the second connection of a run, whose run states are drawn
/// after the first's, sends other bytes than the first.
#[test]
fn a_connection_on_the_sdks_run_state_draws_from_its_own_stream() {
    let transcripts = || {
        let out = Arc::new(Mutex::new(None));
        let kept = out.clone();
        block_on(lab(Seed::from_u64(33), |fcx| async move {
            let key = ecdsa(&fcx);
            let start = date(2030, 1, 1);
            let connect = || {
                Pair::new(
                    &key,
                    server(&key),
                    fictionet::run::tls_state(&fcx, start),
                    client(&key, NamedGroup::X25519, &rustls::version::TLS13),
                    fictionet::run::tls_state(&fcx, start),
                )
                .finish()
            };
            let first = connect();
            let second = connect();
            *kept.lock().unwrap() = Some((first, second));
            Ok(())
        }))
        .unwrap();
        out.lock().unwrap().take().unwrap()
    };
    let (first, second) = transcripts();
    assert!(
        first != second,
        "two connections of one run sent the same bytes"
    );
    assert!(
        transcripts() == (first, second),
        "the same lab seed sent different bytes"
    );
}
