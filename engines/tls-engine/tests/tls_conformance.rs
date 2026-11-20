//! The engine as a TLS 1.3 endpoint for the reference conformance suites.
//!
//! - `cargo test` runs the self-check: rustls clients over loopback TCP
//!   against the conformance server, covering every suite, the groups
//!   rustls offers, a retry, resumption, client authentication, a key
//!   update, application data and closure; and the client role against
//!   rustls servers: every suite, resumption, a retry and client
//!   authentication.
//! - `tls_conformance serve --port <p> --cert <pem> --key <pem> ...` is the
//!   server the tlsfuzzer scripts connect to.
//! - Run with `BoGo`'s `-port`/`-shim-id` flags, it is a `BoGo` shim.

mod conformance;

use conformance::client::Grease;
use conformance::keys::GROUPS as GROUP_IDS;
use conformance::keys::{HashKind, Signer};
use conformance::server::{App, ClientAuth, Config, External, Outcome, serve};
use conformance::{bogo, client, der};
use rustls::crypto::ring::{cipher_suite, kx_group};
use rustls::pki_types::{CertificateDer, PrivatePkcs8KeyDer, ServerName};
use rustls::server::WebPkiClientVerifier;
use rustls::{
    ClientConfig, ClientConnection, RootCertStore, ServerConfig, ServerConnection, StreamOwned,
};
use std::io::{Read as _, Write as _};
use std::net::{TcpListener, TcpStream};
use std::sync::Arc;
use std::thread;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    // BoGo asks whether the shim can split the handshake off to a
    // handshaker process (its -handshaker-path tests); this one cannot.
    if args.iter().any(|arg| arg == "-is-handshaker-supported") {
        println!("No");
        return;
    }
    if args.iter().any(|arg| arg == "-port") {
        std::process::exit(bogo::run(&args));
    }
    if args.first().map(String::as_str) == Some("serve") {
        run_server(&args[1..]);
        return;
    }
    self_check();
}

fn hex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|index| u8::from_str_radix(&text[index..index + 2], 16).unwrap())
        .collect()
}

fn ids(text: &str) -> Vec<u16> {
    text.split(',')
        .map(|id| {
            id.strip_prefix("0x").map_or_else(
                || id.parse().unwrap(),
                |id| u16::from_str_radix(id, 16).unwrap(),
            )
        })
        .collect()
}

/// The tlsfuzzer server: one thread per connection, one line per outcome.
fn run_server(args: &[String]) {
    let option = |name: &str| {
        args.iter()
            .position(|arg| arg == name)
            .map(|index| args[index + 1].clone())
    };
    let port = option("--port").expect("--port");
    let chain = der::chain(&option("--cert").expect("--cert"));
    let signer = Signer::from_der(&der::private_key(&option("--key").expect("--key")));
    let mut config = Config::new(chain, signer);
    if let Some(auth) = option("--client-auth") {
        config.client_auth = match auth.as_str() {
            "request" => ClientAuth::Request,
            "require" => ClientAuth::Require,
            other => panic!("--client-auth {other}"),
        };
    }
    if let Some(groups) = option("--groups") {
        config.groups = ids(&groups);
    }
    if let Some(suites) = option("--suites") {
        config.suites = ids(&suites);
    }
    if let Some(tickets) = option("--tickets") {
        config.tickets = tickets.parse().unwrap();
    }
    if args.iter().any(|arg| arg == "--no-resumption") {
        config.resumption = false;
    }
    if args.iter().any(|arg| arg == "--echo") {
        config.app = App::Mirror;
    }
    if let Some(psk) = option("--psk") {
        let mut parts = psk.split(':');
        let identity = parts.next().unwrap().as_bytes().to_vec();
        let key = hex(parts.next().unwrap());
        let hash = match parts.next() {
            Some("sha384") => HashKind::Sha384,
            _ => HashKind::Sha256,
        };
        config.external = Some(External {
            identity,
            key,
            hash,
        });
    }
    let config: &'static Config = Box::leak(Box::new(config));
    let listener = TcpListener::bind(format!("127.0.0.1:{port}")).unwrap();
    println!("listening on {port}");
    for (index, stream) in listener.incoming().enumerate() {
        let Ok(stream) = stream else { continue };
        thread::spawn(move || {
            let outcome = serve(stream, config);
            println!("connection {index}: {}", outcome.log.join("; "));
        });
    }
}

struct Peer {
    roots: RootCertStore,
    chain: Vec<CertificateDer<'static>>,
    key: Vec<u8>,
}

fn peer() -> Peer {
    let rcgen::CertifiedKey { cert, signing_key } =
        rcgen::generate_simple_self_signed(vec!["localhost".to_owned()]).unwrap();
    let mut roots = RootCertStore::empty();
    roots.add(cert.der().clone()).unwrap();
    Peer {
        roots,
        chain: vec![cert.der().clone()],
        key: signing_key.serialize_der(),
    }
}

/// Serve `connections` connections on a fresh port with `config`.
fn start(config: Config, connections: usize) -> (u16, thread::JoinHandle<Vec<Outcome>>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let handle = thread::spawn(move || {
        (0..connections)
            .map(|_| serve(listener.accept().unwrap().0, &config))
            .collect()
    });
    (port, handle)
}

fn client_config(
    server: &Peer,
    suite: rustls::SupportedCipherSuite,
    groups: Vec<&'static dyn rustls::crypto::SupportedKxGroup>,
    auth: Option<&Peer>,
) -> Arc<ClientConfig> {
    let mut provider = rustls::crypto::ring::default_provider();
    provider.cipher_suites = vec![suite];
    provider.kx_groups = groups;
    let builder = ClientConfig::builder_with_provider(Arc::new(provider))
        .with_protocol_versions(&[&rustls::version::TLS13])
        .unwrap()
        .with_root_certificates(server.roots.clone());
    let config = match auth {
        Some(client) => builder
            .with_client_auth_cert(
                client.chain.clone(),
                PrivatePkcs8KeyDer::from(client.key.clone()).into(),
            )
            .unwrap(),
        None => builder.with_no_client_auth(),
    };
    Arc::new(config)
}

type Client = StreamOwned<ClientConnection, TcpStream>;

fn connect(port: u16, config: &Arc<ClientConfig>) -> Client {
    let connection =
        ClientConnection::new(config.clone(), ServerName::try_from("localhost").unwrap()).unwrap();
    StreamOwned::new(connection, TcpStream::connect(("127.0.0.1", port)).unwrap())
}

/// One HTTP request; the whole response, by its Content-Length.
fn request(client: &mut Client) {
    client.write_all(b"GET / HTTP/1.0\r\n\r\n").unwrap();
    client.flush().unwrap();
    let mut head = Vec::new();
    while !head.ends_with(b"\r\n\r\n") {
        let mut byte = [0];
        client.read_exact(&mut byte).unwrap();
        head.push(byte[0]);
    }
    let head = String::from_utf8(head).unwrap();
    assert!(head.starts_with("HTTP/1.0 200 OK\r\n"), "response {head:?}");
    let length: usize = head
        .lines()
        .find_map(|line| line.strip_prefix("Content-Length: "))
        .unwrap()
        .parse()
        .unwrap();
    let mut body = vec![0; length];
    client.read_exact(&mut body).unwrap();
}

/// `close_notify` both ways (RFC 8446 section 6.1): the server answers and
/// sends nothing after it.
fn close(mut client: Client) {
    client.conn.send_close_notify();
    client.flush().unwrap();
    let mut rest = Vec::new();
    // rustls reports a transport end without close_notify as an error.
    client.read_to_end(&mut rest).unwrap();
    assert_eq!(rest, [] as [u8; 0]);
}

fn check(outcome: &Outcome) {
    assert!(outcome.connected, "{:?}", outcome.log);
    assert!(!outcome.failed, "{:?}", outcome.log);
    assert!(outcome.peer_closed, "{:?}", outcome.log);
}

const SUITES: [(u16, rustls::SupportedCipherSuite); 3] = [
    (0x1301, cipher_suite::TLS13_AES_128_GCM_SHA256),
    (0x1302, cipher_suite::TLS13_AES_256_GCM_SHA384),
    (0x1303, cipher_suite::TLS13_CHACHA20_POLY1305_SHA256),
];

const GROUPS: [(u16, &dyn rustls::crypto::SupportedKxGroup); 3] = [
    (0x001d, kx_group::X25519),
    (0x0017, kx_group::SECP256R1),
    (0x0018, kx_group::SECP384R1),
];

fn signer(server: &Peer) -> Signer {
    Signer::from_der(&server.key)
}

/// Every suite with every group, a full handshake with one request.
fn suites_and_groups(server: &Peer, checks: &mut usize) {
    for (suite_id, suite) in SUITES {
        for (group_id, group) in GROUPS {
            let (port, handle) = start(Config::new(chain(server), signer(server)), 1);
            let config = client_config(server, suite, vec![group], None);
            let mut client = connect(port, &config);
            request(&mut client);
            close(client);
            let outcome = &handle.join().unwrap()[0];
            check(outcome);
            assert_eq!(outcome.suite, Some(suite_id));
            assert_eq!(outcome.group, Some(group_id));
            assert!(!outcome.resumed);
            *checks += 1;
        }
    }
}

/// A `HelloRetryRequest`: the client's first share is a group the server
/// does not take (RFC 8446 section 4.1.4).
fn retry(server: &Peer, checks: &mut usize) {
    let mut config = Config::new(chain(server), signer(server));
    config.groups = vec![0x0017];
    let (port, handle) = start(config, 1);
    let client = client_config(
        server,
        SUITES[0].1,
        vec![kx_group::X25519, kx_group::SECP256R1],
        None,
    );
    let mut client = connect(port, &client);
    request(&mut client);
    close(client);
    let outcome = &handle.join().unwrap()[0];
    check(outcome);
    assert_eq!(outcome.group, Some(0x0017));
    assert!(outcome.log.iter().any(|line| line.starts_with("retry")));
    *checks += 1;
}

/// Resumption with a ticket from the first connection (section 2.2).
fn resumption(server: &Peer, checks: &mut usize) {
    for (_, suite) in SUITES {
        let (port, handle) = start(Config::new(chain(server), signer(server)), 2);
        let config = client_config(server, suite, vec![kx_group::X25519], None);
        for _ in 0..2 {
            let mut client = connect(port, &config);
            request(&mut client);
            close(client);
        }
        let outcomes = handle.join().unwrap();
        check(&outcomes[0]);
        check(&outcomes[1]);
        assert!(!outcomes[0].resumed);
        assert!(outcomes[1].resumed, "{:?}", outcomes[1].log);
        *checks += 1;
    }
}

/// Client authentication, required and supplied (section 4.4.2).
fn client_authentication(server: &Peer, checks: &mut usize) {
    let client_peer = peer();
    let mut config = Config::new(chain(server), signer(server));
    config.client_auth = ClientAuth::Require;
    let (port, handle) = start(config, 2);
    let with_cert = client_config(
        server,
        SUITES[0].1,
        vec![kx_group::X25519],
        Some(&client_peer),
    );
    let mut client = connect(port, &with_cert);
    request(&mut client);
    close(client);
    // Required and refused: certificate_required (section 4.4.2.4).
    let without = client_config(server, SUITES[0].1, vec![kx_group::X25519], None);
    let mut client = connect(port, &without);
    let _ = client.write_all(b"GET / HTTP/1.0\r\n\r\n");
    let _ = client.flush();
    let mut sink = Vec::new();
    let refused = client.read_to_end(&mut sink);
    assert!(refused.is_err(), "the client saw no alert");
    let outcomes = handle.join().unwrap();
    check(&outcomes[0]);
    assert!(outcomes[1].failed && !outcomes[1].connected);
    assert!(
        outcomes[1]
            .log
            .iter()
            .any(|line| line == "harness alert 116"),
        "{:?}",
        outcomes[1].log
    );
    *checks += 2;
}

/// A `KeyUpdate` that requests one back, then more data (section 4.6.3).
fn key_update(server: &Peer, checks: &mut usize) {
    let (port, handle) = start(Config::new(chain(server), signer(server)), 1);
    let config = client_config(server, SUITES[1].1, vec![kx_group::X25519], None);
    let mut client = connect(port, &config);
    request(&mut client);
    client.conn.refresh_traffic_keys().unwrap();
    request(&mut client);
    request(&mut client);
    close(client);
    check(&handle.join().unwrap()[0]);
    *checks += 1;
}

/// Many requests in one connection.
fn many_requests(server: &Peer, checks: &mut usize) {
    {
        let (port, handle) = start(Config::new(chain(server), signer(server)), 1);
        let config = client_config(server, SUITES[2].1, vec![kx_group::X25519], None);
        let mut client = connect(port, &config);
        for _ in 0..50 {
            request(&mut client);
        }
        close(client);
        check(&handle.join().unwrap()[0]);
        *checks += 1;
    }

    *checks += client_checks(server);
}

fn self_check() {
    let server = peer();
    let mut checks = 0;
    suites_and_groups(&server, &mut checks);
    retry(&server, &mut checks);
    resumption(&server, &mut checks);
    client_authentication(&server, &mut checks);
    key_update(&server, &mut checks);
    many_requests(&server, &mut checks);
    grease(&server, &mut checks);
    println!("tls_conformance self-check: {checks} checks passed");
}

fn chain(peer: &Peer) -> Vec<Vec<u8>> {
    peer.chain
        .iter()
        .map(|certificate| certificate.to_vec())
        .collect()
}

fn rustls_server(
    server: &Peer,
    suite: rustls::SupportedCipherSuite,
    groups: Vec<&'static dyn rustls::crypto::SupportedKxGroup>,
    client_roots: Option<&Peer>,
) -> Arc<ServerConfig> {
    let mut provider = rustls::crypto::ring::default_provider();
    provider.cipher_suites = vec![suite];
    provider.kx_groups = groups;
    let provider = Arc::new(provider);
    let builder = ServerConfig::builder_with_provider(provider.clone())
        .with_protocol_versions(&[&rustls::version::TLS13])
        .unwrap();
    let builder = match client_roots {
        Some(client) => builder.with_client_cert_verifier(
            WebPkiClientVerifier::builder_with_provider(Arc::new(client.roots.clone()), provider)
                .build()
                .unwrap(),
        ),
        None => builder.with_no_client_auth(),
    };
    Arc::new(
        builder
            .with_single_cert(
                server.chain.clone(),
                PrivatePkcs8KeyDer::from(server.key.clone()).into(),
            )
            .unwrap(),
    )
}

/// A rustls server for `connections` connections: it writes a message,
/// reads it back inverted, as the `BoGo` shim protocol does, and closes with
/// `close_notify`. It reports whether each connection resumed.
fn start_rustls(
    config: Arc<ServerConfig>,
    connections: usize,
) -> (u16, thread::JoinHandle<Vec<bool>>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let handle = thread::spawn(move || {
        (0..connections)
            .map(|_| {
                let stream = listener.accept().unwrap().0;
                let connection = ServerConnection::new(config.clone()).unwrap();
                let mut server = StreamOwned::new(connection, stream);
                let message = [0x42; 32];
                server.write_all(&message).unwrap();
                server.flush().unwrap();
                let mut reply = [0; 32];
                server.read_exact(&mut reply).unwrap();
                assert_eq!(reply, [0x42 ^ 0xff; 32]);
                server.conn.send_close_notify();
                server.flush().unwrap();
                let mut rest = Vec::new();
                server.read_to_end(&mut rest).unwrap();
                assert_eq!(rest, [] as [u8; 0]);
                server.conn.handshake_kind() == Some(rustls::HandshakeKind::Resumed)
            })
            .collect()
    });
    (port, handle)
}

/// RFC 8701: a `ClientHello` with GREASE in every list, two GREASE
/// extensions and a GREASE key share, through the engine on both sides:
/// a full handshake, a resumption whose PSK still ends the extensions, and
/// a retry whose second hello keeps the same GREASE values; then the same
/// hello to a rustls server.
fn grease(server: &Peer, checks: &mut usize) {
    // The client writes "hello" and closes; the server echoes it inverted
    // and answers the close_notify.
    let talking = || {
        let mut config = client::Config::new();
        config.grease = Grease::On;
        config.writes_first = true;
        config.shuts_down = true;
        config
    };
    let echoing = |groups: Vec<u16>| {
        let mut config = Config::new(chain(server), signer(server));
        config.app = App::Echo;
        config.groups = groups;
        config
    };
    let mut config = talking();
    let (port, handle) = start(echoing(GROUP_IDS.to_vec()), 2);
    let first = dial(port, &config);
    config.resume = true;
    let second = dial(port, &config);
    let accepted = handle.join().unwrap();
    for outcome in [&first, &second, &accepted[0], &accepted[1]] {
        check(outcome);
    }
    assert_eq!((accepted[0].resumed, accepted[1].resumed), (false, true));
    *checks += 2;
    let (port, handle) = start(echoing(vec![0x0018]), 1);
    let outcome = dial(port, &talking());
    let retried = &handle.join().unwrap()[0];
    check(&outcome);
    check(retried);
    assert!(retried.log.iter().any(|line| line.starts_with("retry")));
    assert_eq!(retried.group, Some(0x0018));
    *checks += 1;
    let mut config = client::Config::new();
    config.grease = Grease::On;
    let (port, handle) = start_rustls(
        rustls_server(server, SUITES[0].1, vec![kx_group::X25519], None),
        1,
    );
    check(&dial(port, &config));
    handle.join().unwrap();
    *checks += 1;
}

fn dial(port: u16, config: &client::Config) -> Outcome {
    client::connect(TcpStream::connect(("127.0.0.1", port)).unwrap(), config)
}

/// The client role against rustls servers.
fn client_checks(server: &Peer) -> usize {
    let mut checks = 0;
    // Every suite, then a resumption with the ticket from the first.
    for (suite_id, suite) in SUITES {
        let (port, handle) = start_rustls(
            rustls_server(server, suite, vec![kx_group::X25519], None),
            2,
        );
        let mut config = client::Config::new();
        config.server_name = Some("localhost".into());
        let first = dial(port, &config);
        check(&first);
        config.resume = true;
        let second = dial(port, &config);
        let resumed = handle.join().unwrap();
        check(&second);
        assert_eq!(first.suite, Some(suite_id));
        assert_eq!(first.group, Some(0x001d));
        assert_eq!(
            (first.resumed, second.resumed),
            (false, true),
            "{:?}",
            second.log
        );
        assert_eq!(resumed, [false, true]);
        checks += 2;
    }
    // A HelloRetryRequest for the client's second group.
    {
        let config = rustls_server(server, SUITES[0].1, vec![kx_group::SECP384R1], None);
        let (port, handle) = start_rustls(config, 1);
        let outcome = dial(port, &client::Config::new());
        handle.join().unwrap();
        check(&outcome);
        assert_eq!(outcome.group, Some(0x0018));
        assert!(outcome.log.iter().any(|line| line.starts_with("retry")));
        checks += 1;
    }
    // Client authentication that rustls requires and verifies.
    {
        let client_peer = peer();
        let config = rustls_server(
            server,
            SUITES[1].1,
            vec![kx_group::SECP256R1],
            Some(&client_peer),
        );
        let (port, handle) = start_rustls(config, 1);
        let mut config = client::Config::new();
        config.groups = vec![0x0017];
        config.credential = Some((chain(&client_peer), Signer::from_der(&client_peer.key)));
        let outcome = dial(port, &config);
        handle.join().unwrap();
        check(&outcome);
        checks += 1;
    }
    checks
}
