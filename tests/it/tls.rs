//! TLS: the world as a TLS server, with a rustls client over an in-memory
//! connection, all under the lab, with a real-time throughput test.

use fictionet_test_support::world::lab_world;

use std::collections::VecDeque;
use std::sync::{Arc, Mutex, mpsc};
use std::task::{Poll, Waker};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use fictionet::prelude::*;
use fictionet::stdlib::network::{ConnError, Connection};
use fictionet::stdlib::services::ca::Ca;
use fictionet::stdlib::services::tls::{self, ServerConfig};
use fictionet::world::Env;
use fictionet::{AsyncState, Cx, RunProc, Seed, block_on, lab};
use rustls::pki_types::{CertificateDer, PrivateKeyDer, UnixTime};
use rustls::{AlertDescription, ClientConfig, RootCertStore};

#[path = "tls_capture.rs"]
mod capture;
#[path = "tls_costs.rs"]
mod costs;
#[path = "tls_layer.rs"]
mod layer;
#[path = "tls_stack.rs"]
mod stack;

/// The provider's entropy checks, kept with the other TLS proofs.
#[path = "../../verification/tls/entropy.rs"]
mod entropy;

// ---------------------------------------------------------------------------
// An in-memory connection pair.

const PIPE_CAPACITY: usize = 64 * 1024;

#[derive(Default)]
struct Pipe {
    buf: VecDeque<u8>,
    /// The writer shut down or was dropped.
    write_closed: bool,
    /// The reader was dropped.
    read_closed: bool,
    reader: Option<Waker>,
    writer: Option<Waker>,
}

/// One end of an in-memory byte stream, with a bounded buffer each way.
struct MemConn {
    rx: Arc<Mutex<Pipe>>,
    tx: Arc<Mutex<Pipe>>,
    /// Where this end's writes are recorded, and whether it is the second
    /// end of its pair.
    tap: Option<(Tap, bool)>,
}

/// What both ends of a pair wrote, in order: whether the second end wrote
/// it, and the bytes.
type Tap = Arc<Mutex<Vec<(bool, Vec<u8>)>>>;

fn mem_pair() -> (MemConn, MemConn) {
    let a = Arc::new(Mutex::new(Pipe::default()));
    let b = Arc::new(Mutex::new(Pipe::default()));
    (
        MemConn {
            rx: a.clone(),
            tx: b.clone(),
            tap: None,
        },
        MemConn {
            rx: b,
            tx: a,
            tap: None,
        },
    )
}

/// A pair whose writes, both ways, are recorded in `tap`.
fn tapped_pair(tap: &Tap) -> (MemConn, MemConn) {
    let (mut first, mut second) = mem_pair();
    first.tap = Some((tap.clone(), false));
    second.tap = Some((tap.clone(), true));
    (first, second)
}

impl Connection<AsyncState, RunProc> for MemConn {
    fn poll_read(
        &mut self,
        env: &mut Env<'_, AsyncState, RunProc>,
        buf: &mut [u8],
    ) -> Poll<Result<usize, ConnError>> {
        let mut p = self.rx.lock().unwrap();
        if p.buf.is_empty() {
            if p.write_closed {
                return Poll::Ready(Ok(0));
            }
            p.reader = Some(env.task_waker());
            return Poll::Pending;
        }
        let n = buf.len().min(p.buf.len());
        for (i, b) in p.buf.drain(..n).enumerate() {
            buf[i] = b;
        }
        if let Some(w) = p.writer.take() {
            w.wake();
        }
        Poll::Ready(Ok(n))
    }

    fn poll_write(
        &mut self,
        env: &mut Env<'_, AsyncState, RunProc>,
        data: &[u8],
    ) -> Poll<Result<usize, ConnError>> {
        let mut p = self.tx.lock().unwrap();
        if p.read_closed {
            return Poll::Ready(Err(ConnError::Reset));
        }
        if p.write_closed {
            return Poll::Ready(Err(ConnError::Closed));
        }
        let room = PIPE_CAPACITY - p.buf.len();
        if room == 0 {
            p.writer = Some(env.task_waker());
            return Poll::Pending;
        }
        let n = room.min(data.len());
        p.buf.extend(&data[..n]);
        if let Some((tap, second)) = &self.tap {
            tap.lock().unwrap().push((*second, data[..n].to_vec()));
        }
        if let Some(w) = p.reader.take() {
            w.wake();
        }
        Poll::Ready(Ok(n))
    }

    fn poll_shutdown(
        &mut self,
        _: &mut Env<'_, AsyncState, RunProc>,
    ) -> Poll<Result<(), ConnError>> {
        let mut p = self.tx.lock().unwrap();
        p.write_closed = true;
        if let Some(w) = p.reader.take() {
            w.wake();
        }
        Poll::Ready(Ok(()))
    }
}

impl Drop for MemConn {
    fn drop(&mut self) {
        let mut p = self.tx.lock().unwrap();
        p.write_closed = true;
        if let Some(w) = p.reader.take() {
            w.wake();
        }
        drop(p);
        let mut p = self.rx.lock().unwrap();
        p.read_closed = true;
        if let Some(w) = p.writer.take() {
            w.wake();
        }
    }
}

// ---------------------------------------------------------------------------
// A rustls client over a connection.

use crate::common::rustls_client;
use rustls_client::ClientError;
type Client = rustls_client::Client<MemConn>;

// ---------------------------------------------------------------------------
// Certificates.

fn date(y: i32, m: u8, d: u8) -> SystemTime {
    let secs =
        fictionet::stdlib::protocols::x509::Time::Generalized(format!("{y:04}{m:02}{d:02}000000Z"))
            .unix()
            .unwrap();
    UNIX_EPOCH + Duration::from_secs(secs as u64)
}

fn roots(ca: &Ca) -> RootCertStore {
    let mut roots = RootCertStore::empty();
    roots.add(ca.cert_der()).unwrap();
    roots
}

fn issue(
    fcx: &Cx,
    ca: &Ca,
    names: &[&str],
    from: i32,
    to: i32,
    client: bool,
) -> (Vec<CertificateDer<'static>>, PrivateKeyDer<'static>) {
    use fictionet::stdlib::{
        codec::Wire,
        protocols::x509::{self, ExtensionValue},
    };
    let time = |year| {
        x509::Time::from_unix(
            date(year, 1, 1)
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_secs() as i64,
        )
        .unwrap()
    };
    let mut leaf = ca
        .issue(
            fcx,
            names,
            x509::Validity {
                not_before: time(from),
                not_after: time(to),
            },
        )
        .unwrap();
    if client {
        let mut tbs = x509::Certificate::parse(&leaf.chain[0]).unwrap().tbs;
        tbs.extensions
            .retain(|e| e.oid.as_bytes() != x509::oid::EXTENDED_KEY_USAGE);
        let oid =
            fictionet::stdlib::protocols::asn1::Oid::from_contents(x509::oid::CLIENT_AUTH).unwrap();
        tbs.extensions.push(
            x509::ExtendedKeyUsage(vec![oid])
                .to_extension(false)
                .unwrap(),
        );
        leaf.chain[0] = ca.sign(tbs).unwrap().to_bytes().unwrap().into();
    }
    (leaf.chain, leaf.key)
}

/// The world's date when these tests' runs start.
pub(crate) fn start() -> SystemTime {
    date(2030, 1, 1)
}

/// The server side of a TLS handshake on `conn`, up to the client's
/// hello, with the run's randomness and no limit on its memory: the step
/// [`tls::server`] makes, for a task of `fcx`'s run.
pub(crate) fn tls_server<C>(fcx: &Cx, start: SystemTime, conn: C) -> tls::Server<C> {
    tls::server(fcx.stream(fictionet::Label::Named("tls")), start, conn, fcx.unlimited_budget())
}

/// A connection's run state in these tests: the run's randomness and the
/// world's date from [`start`].
pub(crate) fn run_state(fcx: &Cx) -> rustls::RunState {
    fictionet::run::tls_state(fcx, start())
}

/// A run state whose randomness comes from `seed`, at the world's date
/// from [`start`], for code that has no world's context at hand.
pub(crate) fn seeded(seed: u64) -> rustls::RunState {
    rustls::RunState::new(
        Box::new(fictionet::Stream::new(Seed::from_u64(seed))),
        UnixTime::since_unix_epoch(start().duration_since(UNIX_EPOCH).unwrap()),
    )
}

/// A layer serving `config`, with its session store in the layer's run
/// state.
pub(crate) fn serving(config: &tls::SelectedConfig) -> tls::TlsLayer {
    let mut shared = seeded(11);
    if let Some(sessions) = &config.sessions {
        shared.server_sessions = Box::new(sessions.clone());
    }
    tls::TlsLayer::new(config.config.clone(), shared)
}

/// What a layer made by [`serving`] picks for a hello, for a test that
/// completes the pick by hand: the config, whose session store the layer
/// already holds.
pub(crate) fn picked(config: &tls::SelectedConfig) -> Option<tls::SelectedConfig> {
    Some(config.config.clone().into())
}

/// A rustls client and the run state it is driven with.
pub(crate) struct RustlsClient {
    tls: rustls::ClientConnection,
    shared: rustls::RunState,
}

impl RustlsClient {
    /// A client whose randomness comes from a fixed seed, at the world's
    /// date from [`start`].
    pub(crate) fn new(config: Arc<ClientConfig>, name: &str) -> Result<Self, rustls::Error> {
        Self::with(config, name, seeded(9))
    }

    /// A client driven with the run state `shared`.
    pub(crate) fn with(
        config: Arc<ClientConfig>,
        name: &str,
        mut shared: rustls::RunState,
    ) -> Result<Self, rustls::Error> {
        let tls = rustls::ClientConnection::new(
            config,
            rustls::pki_types::ServerName::try_from(name.to_owned()).unwrap(),
            &mut shared,
        )?;
        Ok(Self { tls, shared })
    }

    pub(crate) fn process_new_packets(&mut self) -> Result<rustls::IoState, rustls::Error> {
        self.tls.process_new_packets(&mut self.shared)
    }
}

impl std::ops::Deref for RustlsClient {
    type Target = rustls::ClientConnection;
    fn deref(&self) -> &Self::Target {
        &self.tls
    }
}

impl std::ops::DerefMut for RustlsClient {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.tls
    }
}

/// A server config for `name`, issued by `ca`, offering `alpn`, with the
/// session store its connections share.
pub(crate) fn server_config(fcx: &Cx, ca: &Ca, name: &str, alpn: &[&[u8]]) -> tls::SelectedConfig {
    let (chain, key) = issue(fcx, ca, &[name], 2000, 2100, false);
    let mut config = tls::config_builder()
        .with_safe_default_protocol_versions()
        .unwrap()
        .with_no_client_auth()
        .with_single_cert(chain, key)
        .unwrap();
    config.alpn_protocols = alpn.iter().map(|p| p.to_vec()).collect();
    tls::SelectedConfig {
        config: Arc::new(config),
        sessions: Some(tls::session_store(&fictionet::Budget::unlimited()).unwrap()),
    }
}

/// A client's run state whose clock reads `at` when it connects.
fn fixed_time(fcx: &Cx, at: SystemTime) -> rustls::RunState {
    rustls::RunState {
        now: UnixTime::since_unix_epoch(at.duration_since(UNIX_EPOCH).unwrap()),
        ..run_state(fcx)
    }
}

pub(crate) fn client_config(ca: &Ca, alpn: &[&[u8]]) -> Arc<ClientConfig> {
    fictionet_test_support::sandbox::client_config(Some(&Arc::new(roots(ca))), alpn).unwrap()
}

// ---------------------------------------------------------------------------
// Tests.

#[test]
fn handshake_with_sni_and_alpn() {
    lab_world(
        Seed::from_u64(1),
        Duration::from_secs(30),
        |fcx| async move {
            let ca = Ca::new(&fcx, "Test CA").unwrap();
            let config = server_config(&fcx, &ca, "example.test", &[b"h2", b"http/1.1"]);
            let client_config = client_config(&ca, &[b"h2", b"http/1.1"]);
            let (server_side, client_side) = mem_pair();

            let server = fcx.spawn(move |fcx| async move {
                let hello = fcx
                    .until_cancelled(tls_server(&fcx, start(), server_side))
                    .await?;
                assert_eq!(hello.server_name(), Some("example.test"));
                assert_eq!(hello.alpn(), vec![&b"h2"[..], &b"http/1.1"[..]]);
                let mut conn = fcx.until_cancelled(hello.finish(config)).await?;
                assert_eq!(conn.alpn(), Some(&b"h2"[..]));
                let mut buf = [0; 4];
                let mut got = 0;
                while got < 4 {
                    got += fcx.until_cancelled(conn.read(&mut buf[got..])).await?;
                }
                assert_eq!(&buf, b"ping");
                fcx.until_cancelled(conn.write_all(b"pong")).await?;
                fcx.until_cancelled(conn.shutdown()).await?;
                Ok(())
            });

            let mut client = Client::connect(
                &fcx,
                client_side,
                client_config,
                "example.test",
                run_state(&fcx),
            )
            .await
            .unwrap();
            assert_eq!(client.tls.alpn_protocol(), Some(&b"h2"[..]));
            client.write_all(&fcx, b"ping").await.unwrap();
            let mut buf = [0; 4];
            let mut got = 0;
            while got < 4 {
                got += client.read(&fcx, &mut buf[got..]).await.unwrap();
            }
            assert_eq!(&buf, b"pong");
            Ok(server.join(&fcx).await?)
        },
    )
    .unwrap();
}

#[test]
fn the_world_picks_a_config_per_handshake() {
    lab_world(
        Seed::from_u64(1),
        Duration::from_secs(30),
        |fcx| async move {
            let ca = Ca::new(&fcx, "Test CA").unwrap();
            let a = server_config(&fcx, &ca, "a.test", &[]);
            let b = server_config(&fcx, &ca, "b.test", &[]);
            let client_config = client_config(&ca, &[]);

            for name in ["a.test", "b.test", "a.test"] {
                let (server_side, client_side) = mem_pair();
                let (a, b) = (a.clone(), b.clone());
                let server = fcx.spawn(move |fcx| async move {
                    let hello = fcx
                        .until_cancelled(tls_server(&fcx, start(), server_side))
                        .await?;
                    let config = if hello.server_name() == Some("a.test") {
                        a
                    } else {
                        b
                    };
                    let mut conn = fcx.until_cancelled(hello.finish(config)).await?;
                    fcx.until_cancelled(conn.write_all(b"hi")).await?;
                    fcx.until_cancelled(conn.shutdown()).await?;
                    Ok(())
                });
                // The client checks the certificate matches the name, so the
                // handshake succeeds only if the server picked the right one.
                let mut client = Client::connect(
                    &fcx,
                    client_side,
                    client_config.clone(),
                    name,
                    run_state(&fcx),
                )
                .await
                .unwrap();
                let mut buf = [0; 2];
                let mut got = 0;
                while got < 2 {
                    got += client.read(&fcx, &mut buf[got..]).await.unwrap();
                }
                assert_eq!(&buf, b"hi");
                server.join(&fcx).await?;
            }

            // The wrong config fails the handshake on the client's side.
            let (server_side, client_side) = mem_pair();
            let a2 = a.clone();
            let server = fcx.spawn(move |fcx| async move {
                let hello = fcx
                    .until_cancelled(tls_server(&fcx, start(), server_side))
                    .await?;
                assert_eq!(hello.server_name(), Some("b.test"));
                assert_eq!(
                    fcx.until_cancelled(hello.finish(a2))
                        .await
                        .map_err(ConnError::from)
                        .err(),
                    Some(ConnError::Broken)
                );
                Ok(())
            });
            let err = Client::connect(&fcx, client_side, client_config, "b.test", run_state(&fcx))
                .await
                .err()
                .unwrap();
            assert!(
                matches!(err, ClientError::Tls(rustls::Error::InvalidCertificate(_))),
                "{err:?}"
            );
            Ok(server.join(&fcx).await?)
        },
    )
    .unwrap();
}

/// How many asks the task that steps it keeps, as a step for that task.
struct AsksKept;

impl fictionet::world::Step<AsyncState, RunProc> for AsksKept {
    type Output = usize;

    fn step(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> Poll<usize> {
        Poll::Ready(env.asks())
    }
}

/// One task serves connection after connection: finished, then read and
/// dropped; refused; and failed on a first message that is not TLS. Each
/// way a handshake ends gives back what it held: the task keeps no more
/// asks than before it served any, and the budget it paid from holds
/// nothing.
#[test]
fn handshakes_that_end_any_way_leave_their_task_as_they_found_it() {
    lab_world(
        Seed::from_u64(1),
        Duration::from_secs(30),
        |fcx| async move {
            let ca = Ca::new(&fcx, "Test CA").unwrap();
            let config = server_config(&fcx, &ca, "example.test", &[]);
            let client_config = client_config(&ca, &[]);
            let budget = fcx.budget(1 << 20);
            let before = fcx.run(AsksKept).await;
            for _ in 0..3 {
                // Finished: the server reads the client's bytes and drops
                // the connection.
                let (server_side, client_side) = mem_pair();
                let asking = client_config.clone();
                let client = fcx.spawn(move |fcx| async move {
                    let mut client =
                        Client::connect(&fcx, client_side, asking, "example.test", run_state(&fcx))
                            .await
                            .unwrap();
                    client.write_all(&fcx, b"ping").await.unwrap();
                    // Stays until the server drops the connection.
                    let _ = client.read(&fcx, &mut [0; 1]).await;
                    Ok(())
                });
                let entropy = fcx.stream(fictionet::Label::Named("tls"));
                let serving = tls::server(entropy, start(), server_side, budget.clone());
                let hello = fcx
                    .until_cancelled(serving)
                    .await
                    .expect("the finished hello");
                let mut conn = fcx
                    .until_cancelled(hello.finish(config.clone()))
                    .await
                    .expect("the finished handshake");
                let mut buf = [0; 4];
                let mut got = 0;
                while got < 4 {
                    got += fcx.until_cancelled(conn.read(&mut buf[got..])).await?;
                }
                // A read the client never answers leaves the connection
                // waiting, and a connection dropped outside a step has the
                // world forget its wake at the run's next turn.
                let waited = fcx
                    .run(fictionet::world::timeout(
                        Duration::from_millis(5),
                        conn.read(&mut buf),
                    ))
                    .await;
                assert!(waited.is_err(), "the client sent nothing more");
                drop(conn);
                fcx.yield_now().await?;
                client.join(&fcx).await?;
                assert_eq!(
                    fcx.run(AsksKept).await,
                    before,
                    "after a finished connection"
                );
                assert_eq!(budget.used(), 0, "after a finished connection");

                // Refused.
                let (server_side, client_side) = mem_pair();
                let asking = client_config.clone();
                let client = fcx.spawn(move |fcx| async move {
                    let refused =
                        Client::connect(&fcx, client_side, asking, "unknown.test", run_state(&fcx))
                            .await;
                    assert!(refused.is_err(), "the name was refused");
                    Ok(())
                });
                let entropy = fcx.stream(fictionet::Label::Named("tls"));
                let serving = tls::server(entropy, start(), server_side, budget.clone());
                let hello = fcx
                    .until_cancelled(serving)
                    .await
                    .expect("the refused hello");
                fcx.until_cancelled(hello.reject())
                    .await
                    .expect("the refusal");
                client.join(&fcx).await?;
                assert_eq!(
                    fcx.run(AsksKept).await,
                    before,
                    "after a refused connection"
                );
                assert_eq!(budget.used(), 0, "after a refused connection");

                // Failed: the first message is not TLS.
                let (server_side, mut client_side) = mem_pair();
                let client = fcx.spawn(move |fcx| async move {
                    fcx.until_cancelled(client_side.write_all(b"GET / HTTP/1.1\r\n\r\n"))
                        .await?;
                    Ok(())
                });
                let entropy = fcx.stream(fictionet::Label::Named("tls"));
                let serving = tls::server(entropy, start(), server_side, budget.clone());
                assert!(fcx.until_cancelled(serving).await.is_err());
                client.join(&fcx).await?;
                assert_eq!(fcx.run(AsksKept).await, before, "after a failed connection");
                assert_eq!(budget.used(), 0, "after a failed connection");
            }
            Ok(())
        },
    )
    .unwrap();
}

#[test]
fn reject_sends_unrecognized_name() {
    lab_world(
        Seed::from_u64(1),
        Duration::from_secs(30),
        |fcx| async move {
            let ca = Ca::new(&fcx, "Test CA").unwrap();
            let client_config = client_config(&ca, &[]);
            let (server_side, client_side) = mem_pair();
            let server = fcx.spawn(move |fcx| async move {
                let hello = fcx
                    .until_cancelled(tls_server(&fcx, start(), server_side))
                    .await?;
                assert_eq!(hello.server_name(), Some("unknown.test"));
                fcx.until_cancelled(hello.reject()).await?;
                Ok(())
            });
            let err = Client::connect(
                &fcx,
                client_side,
                client_config,
                "unknown.test",
                run_state(&fcx),
            )
            .await
            .err()
            .unwrap();
            assert!(
                matches!(
                    err,
                    ClientError::Tls(rustls::Error::AlertReceived(
                        AlertDescription::UnrecognisedName
                    ))
                ),
                "{err:?}"
            );
            Ok(server.join(&fcx).await?)
        },
    )
    .unwrap();
}

#[test]
fn a_dropped_hello_closes_with_no_alert() {
    lab_world(
        Seed::from_u64(1),
        Duration::from_secs(30),
        |fcx| async move {
            let ca = Ca::new(&fcx, "Test CA").unwrap();
            let client_config = client_config(&ca, &[]);
            let (server_side, client_side) = mem_pair();
            let server = fcx.spawn(move |fcx| async move {
                drop(
                    fcx.until_cancelled(tls_server(&fcx, start(), server_side))
                        .await?,
                );
                Ok(())
            });
            let err = Client::connect(&fcx, client_side, client_config, "x.test", run_state(&fcx))
                .await
                .err()
                .unwrap();
            // The client reads the end of the stream, not an alert.
            assert!(matches!(err, ClientError::Truncated), "{err:?}");
            Ok(server.join(&fcx).await?)
        },
    )
    .unwrap();
}

#[test]
fn a_malformed_hello_gets_a_decode_error_alert() {
    lab_world(
        Seed::from_u64(1),
        Duration::from_secs(30),
        |fcx| async move {
            let (server_side, mut client_side) = mem_pair();
            let server = fcx.spawn(move |fcx| async move {
                assert_eq!(
                    fcx.until_cancelled(tls_server(&fcx, start(), server_side))
                        .await
                        .map_err(ConnError::from)
                        .err(),
                    Some(ConnError::Broken)
                );
                Ok(())
            });
            // The record and handshake lengths match the 35-byte body, but
            // the session ID claims 200 bytes with none left in the body.
            let mut hello = vec![22, 3, 1, 0, 39, 1, 0, 0, 35, 3, 3];
            hello.extend_from_slice(&[0; 32]);
            hello.push(200);
            fcx.until_cancelled(client_side.write_all(&hello)).await?;
            server.join(&fcx).await?;
            let mut buf = [0; 16];
            let n = fcx.until_cancelled(client_side.read(&mut buf)).await?;
            assert_eq!(n, 7, "expected a fatal TLS alert");
            assert_eq!(&buf[..n], &[21, 3, 3, 0, 2, 2, 50]);
            // Then the end of the stream.
            assert_eq!(fcx.until_cancelled(client_side.read(&mut buf)).await?, 0);
            Ok(())
        },
    )
    .unwrap();
}

#[test]
fn a_first_message_that_is_not_a_hello_is_broken() {
    lab_world(
        Seed::from_u64(1),
        Duration::from_secs(30),
        |fcx| async move {
            let (server_side, mut client_side) = mem_pair();
            let server = fcx.spawn(move |fcx| async move {
                assert_eq!(
                    fcx.until_cancelled(tls_server(&fcx, start(), server_side))
                        .await
                        .map_err(ConnError::from)
                        .err(),
                    Some(ConnError::Broken)
                );
                Ok(())
            });
            fcx.until_cancelled(client_side.write_all(b"GET / HTTP/1.1\r\nHost: x\r\n\r\n"))
                .await?;
            server.join(&fcx).await?;
            // Nothing was sent back.
            let mut buf = [0; 16];
            assert_eq!(fcx.until_cancelled(client_side.read(&mut buf)).await?, 0);

            // A client that closes before its hello is complete.
            let (server_side, mut client_side) = mem_pair();
            let server = fcx.spawn(move |fcx| async move {
                assert_eq!(
                    fcx.until_cancelled(tls_server(&fcx, start(), server_side))
                        .await
                        .map_err(ConnError::from)
                        .err(),
                    Some(ConnError::Broken)
                );
                Ok(())
            });
            fcx.until_cancelled(client_side.write_all(&[22, 3, 1, 0, 200, 1]))
                .await?;
            fcx.until_cancelled(client_side.shutdown()).await?;
            Ok(server.join(&fcx).await?)
        },
    )
    .unwrap();
}

/// The server checks the client's certificate against its config's clock:
/// `start` plus the time since the run started.
fn client_auth_at(start: SystemTime) -> (Result<(), ConnError>, Result<(), String>) {
    let result = Arc::new(Mutex::new(None));
    let r = result.clone();
    let outcome = Arc::new(Mutex::new(None));
    let o = outcome.clone();
    lab_world(
        Seed::from_u64(1),
        Duration::from_secs(30),
        move |fcx| async move {
            let ca = Ca::new(&fcx, "Test CA").unwrap();
            // Valid only in 2019.
            let (client_chain, client_key) = issue(&fcx, &ca, &["client.test"], 2019, 2020, true);
            let (chain, key) = issue(&fcx, &ca, &["example.test"], 2000, 2100, false);
            let verifier = rustls::server::WebPkiClientVerifier::builder_with_provider(
                Arc::new(roots(&ca)),
                Arc::new(tls::crypto_provider()),
            )
            .build()
            .unwrap();
            let config = Arc::new(
                tls::config_builder()
                    .with_safe_default_protocol_versions()
                    .unwrap()
                    .with_client_cert_verifier(verifier)
                    .with_single_cert(chain, key)
                    .unwrap(),
            );
            let client_config = Arc::new(
                ClientConfig::builder_with_provider(Arc::new(tls::crypto_provider()))
                    .with_safe_default_protocol_versions()
                    .unwrap()
                    .with_root_certificates(roots(&ca))
                    .with_client_auth_cert(client_chain, client_key)
                    .unwrap(),
            );
            // The client's clock says mid-2019, so it accepts the server.
            let client_state = fixed_time(&fcx, date(2019, 6, 1));

            let (server_side, client_side) = mem_pair();
            let server = fcx.spawn(move |fcx| async move {
                let hello = fcx
                    .until_cancelled(tls_server(&fcx, start, server_side))
                    .await?;
                let finished = fcx.until_cancelled(hello.finish(config)).await;
                let ok = finished.is_ok();
                if let Ok(mut conn) = finished {
                    fcx.until_cancelled(conn.write_all(b"ok")).await?;
                }
                *r.lock().unwrap() = Some(ok);
                Ok(())
            });
            let client = async {
                let mut c = Client::connect(
                    &fcx,
                    client_side,
                    client_config,
                    "example.test",
                    client_state,
                )
                .await
                .map_err(|e| format!("{e:?}"))?;
                // In TLS 1.3 the client finishes first; the server's verdict
                // arrives with the first read.
                let mut buf = [0; 2];
                let mut got = 0;
                while got < 2 {
                    got += c
                        .read(&fcx, &mut buf[got..])
                        .await
                        .map_err(|e| format!("{e:?}"))?;
                }
                Ok::<_, String>(())
            };
            let client_result = client.await;
            server.join(&fcx).await?;
            let server_ok = result.lock().unwrap().unwrap();
            *o.lock().unwrap() = Some((
                if server_ok {
                    Ok(())
                } else {
                    Err(ConnError::Broken)
                },
                client_result,
            ));
            Ok(())
        },
    )
    .unwrap();
    outcome.lock().unwrap().take().unwrap()
}

#[test]
fn certificates_are_checked_against_the_worlds_date() {
    let (server, client) = client_auth_at(date(2019, 6, 1));
    assert_eq!(server, Ok(()));
    assert_eq!(client, Ok(()));

    let (server, client) = client_auth_at(date(2030, 6, 1));
    assert_eq!(server, Err(ConnError::Broken));
    let client = client.unwrap_err();
    assert!(client.contains("CertificateExpired"), "{client}");
}

#[test]
fn close_notify_both_ways() {
    lab_world(
        Seed::from_u64(1),
        Duration::from_secs(30),
        |fcx| async move {
            let ca = Ca::new(&fcx, "Test CA").unwrap();
            let config = server_config(&fcx, &ca, "example.test", &[]);
            let client_config = client_config(&ca, &[]);
            let (server_side, client_side) = mem_pair();

            let server = fcx.spawn(move |fcx| async move {
                let hello = fcx
                    .until_cancelled(tls_server(&fcx, start(), server_side))
                    .await?;
                let mut conn = fcx.until_cancelled(hello.finish(config)).await?;
                fcx.until_cancelled(conn.write_all(b"bye")).await?;
                fcx.until_cancelled(conn.shutdown()).await?;
                // Writing after shutdown fails.
                assert!(fcx.until_cancelled(conn.write(b"more")).await.is_err());
                // Reading still works, until the client's close_notify.
                let mut got = Vec::new();
                let mut buf = [0; 64];
                loop {
                    let n = fcx.until_cancelled(conn.read(&mut buf)).await?;
                    if n == 0 {
                        break;
                    }
                    got.extend_from_slice(&buf[..n]);
                }
                assert_eq!(got, b"last words");
                Ok(())
            });

            let mut client = Client::connect(
                &fcx,
                client_side,
                client_config,
                "example.test",
                run_state(&fcx),
            )
            .await
            .unwrap();
            let mut got = Vec::new();
            let mut buf = [0; 64];
            loop {
                // Ok(0) from rustls means a real close_notify; a bare end of
                // stream would be `Truncated`.
                let n = client.read(&fcx, &mut buf).await.unwrap();
                if n == 0 {
                    break;
                }
                got.extend_from_slice(&buf[..n]);
            }
            assert_eq!(got, b"bye");
            client.write_all(&fcx, b"last words").await.unwrap();
            client.close(&fcx).await.unwrap();
            Ok(server.join(&fcx).await?)
        },
    )
    .unwrap();
}

fn pattern(i: usize) -> u8 {
    (i * 31 + i / 997) as u8
}

#[test]
fn five_megabytes_each_way() {
    const SIZE: usize = 5 * 1024 * 1024;
    lab_world(
        Seed::from_u64(1),
        Duration::from_secs(30),
        |fcx| async move {
            let ca = Ca::new(&fcx, "Test CA").unwrap();
            let config = server_config(&fcx, &ca, "example.test", &[]);
            let client_config = client_config(&ca, &[]);
            let (server_side, client_side) = mem_pair();
            let data: Arc<Vec<u8>> = Arc::new((0..SIZE).map(pattern).collect());

            let d = data.clone();
            let server = fcx.spawn(move |fcx| async move {
                let hello = fcx
                    .until_cancelled(tls_server(&fcx, start(), server_side))
                    .await?;
                let mut conn = fcx.until_cancelled(hello.finish(config)).await?;
                // Odd-sized writes, so records do not line up with them.
                for chunk in d.chunks(70_001) {
                    fcx.until_cancelled(conn.write_all(chunk)).await?;
                }
                let mut received = 0usize;
                let mut buf = vec![0; 50_000];
                loop {
                    let n = fcx.until_cancelled(conn.read(&mut buf)).await?;
                    if n == 0 {
                        break;
                    }
                    for (i, b) in buf[..n].iter().enumerate() {
                        assert_eq!(*b, pattern(received + i));
                    }
                    received += n;
                }
                assert_eq!(received, SIZE);
                fcx.until_cancelled(conn.shutdown()).await?;
                Ok(())
            });

            let mut client = Client::connect(
                &fcx,
                client_side,
                client_config,
                "example.test",
                run_state(&fcx),
            )
            .await
            .unwrap();
            let mut received = Vec::with_capacity(SIZE);
            let mut buf = vec![0; 40_000];
            while received.len() < SIZE {
                let n = client.read(&fcx, &mut buf).await.unwrap();
                assert!(n > 0);
                received.extend_from_slice(&buf[..n]);
            }
            assert!(received == *data);
            client.write_all(&fcx, &data).await.unwrap();
            client.close(&fcx).await.unwrap();
            let n = client.read(&fcx, &mut buf).await.unwrap();
            assert_eq!(n, 0);
            Ok(server.join(&fcx).await?)
        },
    )
    .unwrap();
}

#[test]
fn tls12_clients_work_too() {
    lab_world(
        Seed::from_u64(1),
        Duration::from_secs(30),
        |fcx| async move {
            let ca = Ca::new(&fcx, "Test CA").unwrap();
            let config = server_config(&fcx, &ca, "example.test", &[b"http/1.1"]);
            let mut client_config =
                ClientConfig::builder_with_provider(Arc::new(tls::crypto_provider()))
                    .with_protocol_versions(&[&rustls::version::TLS12])
                    .unwrap()
                    .with_root_certificates(roots(&ca))
                    .with_no_client_auth();
            client_config.alpn_protocols = vec![b"http/1.1".to_vec()];
            let (server_side, client_side) = mem_pair();
            let server = fcx.spawn(move |fcx| async move {
                let hello = fcx
                    .until_cancelled(tls_server(&fcx, start(), server_side))
                    .await?;
                let mut conn = fcx.until_cancelled(hello.finish(config)).await?;
                assert_eq!(conn.alpn(), Some(&b"http/1.1"[..]));
                fcx.until_cancelled(conn.write_all(b"twelve")).await?;
                fcx.until_cancelled(conn.shutdown()).await?;
                Ok(())
            });
            let mut client = Client::connect(
                &fcx,
                client_side,
                Arc::new(client_config),
                "example.test",
                fixed_time(&fcx, date(2030, 1, 1)),
            )
            .await
            .unwrap();
            assert_eq!(
                client.tls.protocol_version(),
                Some(rustls::ProtocolVersion::TLSv1_2)
            );
            let mut got = Vec::new();
            let mut buf = [0; 64];
            loop {
                let n = client.read(&fcx, &mut buf).await.unwrap();
                if n == 0 {
                    break;
                }
                got.extend_from_slice(&buf[..n]);
            }
            assert_eq!(got, b"twelve");
            Ok(server.join(&fcx).await?)
        },
    )
    .unwrap();
}

/// A cancel comes before plaintext the TLS connection already decrypted,
/// and a handshake cut by a cancel says `Cancelled`, not a broken
/// connection.
#[test]
fn a_cancel_comes_first_and_is_never_a_broken_handshake() {
    lab_world(
        Seed::from_u64(1),
        Duration::from_secs(30),
        |fcx| async move {
            let ca = Ca::new(&fcx, "Test CA").unwrap();
            let config = server_config(&fcx, &ca, "example.test", &[]);
            let client_config = client_config(&ca, &[]);
            let (server_side, client_side) = mem_pair();
            let (tx, rx) = mpsc::channel();
            let server = fcx.spawn(move |fcx| async move {
                let _ = fcx
                    .region(|region_fcx| async move {
                        let hello = region_fcx
                            .until_cancelled(tls_server(&region_fcx, start(), server_side))
                            .await?;
                        let mut conn = region_fcx.until_cancelled(hello.finish(config)).await?;
                        // One byte now: rustls holds the rest, decrypted.
                        let mut one = [0; 1];
                        assert_eq!(region_fcx.until_cancelled(conn.read(&mut one)).await?, 1);
                        region_fcx.cancel();
                        let _ = tx.send(region_fcx.until_cancelled(conn.read(&mut one)).await);
                        Ok(())
                    })
                    .await;
                Ok(())
            });
            let mut client = Client::connect(
                &fcx,
                client_side,
                client_config,
                "example.test",
                run_state(&fcx),
            )
            .await
            .unwrap();
            client.write_all(&fcx, b"hello").await.unwrap();
            server.join(&fcx).await?;
            assert_eq!(rx.recv().unwrap(), Err(ConnError::Cancelled));
            Ok(())
        },
    )
    .unwrap();

    lab_world(
        Seed::from_u64(1),
        Duration::from_secs(30),
        |fcx| async move {
            let (server_side, _client_side) = mem_pair();
            fcx.region(|region_fcx| async move {
                let stopper = region_fcx.clone();
                region_fcx.spawn(move |fcx| async move {
                    fcx.sleep(Duration::from_millis(20)).await?;
                    stopper.cancel();
                    Ok(())
                });
                // The client never says hello.
                let res = region_fcx
                    .until_cancelled(tls_server(&region_fcx, start(), server_side))
                    .await;
                assert!(
                    matches!(res, Err(tls::HandshakeError::Cancelled)),
                    "{:?}",
                    res.err()
                );
                Ok(())
            })
            .await
        },
    )
    .unwrap();
}

#[test]
fn sandbox_client_returns_invalid_server_name() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (_, conn) = mem_pair();
        let roots = Arc::new(RootCertStore::empty());
        let result = fictionet_test_support::sandbox::TlsClient::new(
            &fcx,
            conn,
            &roots,
            "invalid name",
            &[],
            date(2030, 1, 1),
        );
        assert!(result.is_err());
        Ok(())
    }))
    .unwrap();
}

#[derive(Default)]
struct KeyObserver(Mutex<Vec<ObservedKey>>);

type ObservedKey = (String, Vec<u8>, Vec<u8>);

impl std::fmt::Debug for KeyObserver {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("KeyObserver")
    }
}
impl rustls::KeyLog for KeyObserver {
    fn log(&self, label: &str, random: &[u8], secret: &[u8]) {
        self.0
            .lock()
            .unwrap()
            .push((label.to_owned(), random.to_vec(), secret.to_vec()));
    }
}

#[test]
fn a_lab_tls_handshake_uses_the_worlds_key_log() {
    let observer = Arc::new(KeyObserver::default());
    let client_keys = Arc::new(KeyObserver::default());
    let server_log = observer.clone();
    let client_log = client_keys.clone();
    block_on(lab(Seed::from_u64(9), move |cx| async move {
        let ca = Ca::new(&cx, "Test CA")?;
        let selected = server_config(&cx, &ca, "example.test", &[]);
        let mut config = (*selected.config).clone();
        config.key_log = server_log;
        let config = tls::SelectedConfig {
            config: Arc::new(config),
            ..selected
        };
        let mut client_config = (*client_config(&ca, &[])).clone();
        client_config.key_log = client_log;
        let (server_side, client_side) = mem_pair();
        let server = cx.spawn(move |cx| async move {
            let hello = cx
                .until_cancelled(tls_server(&cx, start(), server_side))
                .await?;
            let mut conn = cx.until_cancelled(hello.finish(config)).await?;
            cx.until_cancelled(conn.write_all(b"ok")).await?;
            cx.until_cancelled(conn.shutdown()).await?;
            Ok(())
        });
        let mut client = Client::connect(
            &cx,
            client_side,
            Arc::new(client_config),
            "example.test",
            run_state(&cx),
        )
        .await?;
        let mut bytes = Vec::new();
        let mut buf = [0; 16];
        loop {
            let len = client.read(&cx, &mut buf).await?;
            if len == 0 {
                break;
            }
            bytes.extend_from_slice(&buf[..len]);
        }
        assert_eq!(bytes, b"ok");
        server.join(&cx).await?;
        Ok(())
    }))
    .unwrap();
    let keys = observer.0.lock().unwrap();
    assert!(!keys.is_empty());
    let client = client_keys.0.lock().unwrap();
    for (label, random, secret) in keys.iter() {
        assert_eq!(random.len(), 32);
        assert!(
            client
                .iter()
                .any(|(l, r, s)| l == label && r == random && s == secret)
        );
    }
    assert!(
        keys.iter()
            .any(|(label, _, _)| label == "SERVER_TRAFFIC_SECRET_0")
    );
}

#[test]
fn world_tls_resumes_without_reusing_a_rotated_certificate() {
    use fictionet::stdlib::codec::Wire;
    use fictionet::stdlib::protocols::http1;
    use fictionet::stdlib::web::httpd;
    use fictionet::stdlib::world::net::{Host, Net};
    use fictionet_test_support::sandbox::{machine, request};
    use rustls::HandshakeKind;
    use std::net::Ipv4Addr;

    fictionet_test_support::world::world(Duration::from_secs(30), |fcx| async move {
        let (attacher, attachments) = fictionet::attachments();
        let ca = Ca::new(&fcx, "Resumption CA")?;
        let material = || {
            let (chain, key) = issue(&fcx, &ca, &["resume.test"], 2000, 2100, false);
            Arc::new(tls::CertifiedKey { chain, key })
        };
        let certificate = Arc::new(Mutex::new(material()));
        let selected = certificate.clone();
        let address = Ipv4Addr::new(203, 0, 113, 90);
        let server = httpd::Server::new(fictionet_test_support::handler(
            |_: &mut httpd::Exchange<'_>, _: http::Request<bytes::Bytes>| {
                http::Response::new(bytes::Bytes::from_static(b"resumed response"))
            },
        ))
        .https();
        Net::new(fictionet_extras::network::cdn_pools())
            .ipv4_only()
            .add_host(
                Host::new("resumption")
                    .at(address)
                    .dns_name("resume.test")
                    .tls_accept(
                        443,
                        "resume.test",
                        move |_| selected.lock().unwrap().clone(),
                        server,
                    ),
            )
            .start(&fcx, attachments)?;
        let machine = machine(&fcx, attacher.attach("client")?, Ipv4Addr::new(10, 0, 0, 2));
        for version in [&rustls::version::TLS12, &rustls::version::TLS13] {
            let mut config = tls::client_config_builder()
                .with_protocol_versions(&[version])?
                .with_root_certificates(roots(&ca))
                .with_no_client_auth();
            config.alpn_protocols = vec![b"http/1.1".to_vec()];
            let config = Arc::new(config);
            // The client's connections run one after another with one run
            // state, which keeps the client's sessions.
            let sessions = fictionet::Budget::new(1 << 20);
            let mut shared = rustls::RunState {
                client_sessions: Box::new(tls::client_session_store(&sessions)?),
                ..run_state(&fcx)
            };
            let array = sessions.used();
            for (attempt, expected) in [
                HandshakeKind::Full,
                HandshakeKind::Resumed,
                HandshakeKind::Full,
                HandshakeKind::Resumed,
            ]
            .into_iter()
            .enumerate()
            {
                if attempt == 2 {
                    *certificate.lock().unwrap() = material();
                }
                let mut conn = machine
                    .tls_with_config(
                        &fcx,
                        (address, 443).into(),
                        "resume.test",
                        config.clone(),
                        shared,
                    )
                    .await?;
                let query = http1::Request::parse(
                    b"GET / HTTP/1.1\r\nHost: resume.test\r\nConnection: close\r\n\r\n",
                )?;
                let response = request(&fcx, &mut conn, &query).await?;
                assert_eq!(response.head.status, 200);
                assert_eq!(conn.tls.protocol_version(), Some(version.version));
                assert_eq!(conn.tls.handshake_kind(), Some(expected));
                shared = conn.shared;
            }
            // What the store keeps is paid from its own budget.
            assert!(sessions.used() > array, "{version:?}");
        }
        Ok(())
    });
}

fn observed_world_handshake_failure(rejected_name: bool) {
    use std::net::{Ipv4Addr, SocketAddr};

    use fictionet::stdlib::web::httpd;
    use fictionet::stdlib::world::net::{Host, Limits, Net};
    use fictionet_test_support::sandbox::{TlsClient, machine};

    fictionet_test_support::world::world(Duration::from_secs(20), move |fcx| async move {
        let (attacher, attachments) = fictionet::attachments();
        let ca = Ca::new(&fcx, "Test CA")?;
        let (chain, key) = issue(&fcx, &ca, &["accepted.test"], 2000, 2100, false);
        let config = Arc::new(tls::CertifiedKey { chain, key });
        let address = Ipv4Addr::new(192, 0, 2, 10);
        let (observed, observation) = tokio::sync::oneshot::channel();
        let observed = Mutex::new(Some(observed));
        let host = Host::new("tls")
            .at(address)
            .dns_name("accepted.test")
            .tls_accept(
                443,
                "accepted.test",
                move |_| config.clone(),
                httpd::Server::new(fictionet_extras::httpd::tower(axum::Router::new())),
            );
        Net::new(fictionet_extras::network::cdn_pools())
            .ipv4_only()
            .limits(Limits {
                handshake: Duration::from_millis(100),
                ..Limits::default()
            })
            .on_tls(move |event| {
                if rejected_name {
                    assert!(
                        matches!(event.result, Err(tls::HandshakeError::Rejected)),
                        "{:?}",
                        event.result
                    );
                    assert_eq!(event.conn.sni.as_deref(), Some("rejected.test"));
                } else {
                    assert!(
                        matches!(event.result, Err(tls::HandshakeError::TimedOut)),
                        "{:?}",
                        event.result
                    );
                    assert!(event.conn.sni.is_none());
                }
                observed.lock().unwrap().take().unwrap().send(()).unwrap();
            })
            .hosts([host])
            .start(&fcx, attachments)?;
        let machine = machine(&fcx, attacher.attach("client")?, Ipv4Addr::new(10, 0, 0, 2));
        let conn = fcx.run(machine
            .tcp
            .connect(&fcx, SocketAddr::new(address.into(), 443)))
            .await?;
        if rejected_name {
            let mut client = TlsClient::new(
                &fcx,
                conn,
                &Arc::new(roots(&ca)),
                "rejected.test",
                &[b"http/1.1"],
                date(2030, 1, 1),
            )?;
            assert!(client.handshake(&fcx).await.is_err());
            observation.await?;
        } else {
            // Keep the TCP connection open without a ClientHello. The
            // listener's own handshake deadline must end the attempt.
            observation.await?;
            drop(conn);
        }
        Ok(())
    });
}

#[test]
fn world_observer_preserves_handshake_timeout() {
    observed_world_handshake_failure(false);
}

#[test]
fn world_observer_preserves_rejected_server_name() {
    observed_world_handshake_failure(true);
}
