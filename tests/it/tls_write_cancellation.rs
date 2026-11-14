//! A pending TLS write takes nothing, and a flush returns once the
//! connection underneath took the ciphertext.

use fictionet::{BoxedConnection, RunConnection};
use fictionet_test_support::certs;

use std::future::{Future, poll_fn};
use std::io::{ErrorKind, Read};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::task::Poll;
use std::time::SystemTime;

use fictionet::stdlib::layer::Budget;
use fictionet::stdlib::network::{Connection, ConnectionExt, tcp};
use fictionet::stdlib::services::tls::{self, ServerConfig};
use fictionet::time::ms;
use fictionet::{Cx, Result};
use rustls::pki_types::ServerName;
use rustls::{ClientConfig, ClientConnection, RootCertStore};

fn configs(fcx: &Cx) -> (Arc<ServerConfig>, Arc<ClientConfig>) {
    let (ca, leaf) = certs::issue(fcx, "Test CA", &["secret.test"]).unwrap();
    let server = tls::config_builder()
        .with_safe_default_protocol_versions()
        .unwrap()
        .with_no_client_auth()
        .with_single_cert(leaf.chain, leaf.key)
        .unwrap();
    let mut roots = RootCertStore::empty();
    roots.add(ca.cert_der()).unwrap();
    let client =
        ClientConfig::builder_with_provider(Arc::new(rustls::crypto::ring::default_provider()))
            .with_safe_default_protocol_versions()
            .unwrap()
            .with_root_certificates(roots)
            .with_no_client_auth();
    (Arc::new(server), Arc::new(client))
}

/// A TLS client that finishes the handshake, then reads nothing until
/// `drain` receives a message, then reads and discards everything.
async fn client<C: RunConnection>(
    fcx: &Cx,
    mut conn: C,
    config: Arc<ClientConfig>,
    mut drain: fictionet::End,
    received: Arc<AtomicBool>,
) -> Result {
    // A stock rustls client: the system's randomness and clock.
    let mut shared = rustls::RunState::new(
        Box::new(rustls::crypto::ring::Ring),
        rustls::pki_types::UnixTime::now(),
    );
    let mut tls = ClientConnection::new(
        config,
        ServerName::try_from("secret.test").unwrap(),
        &mut shared,
    )?;
    let mut buf = vec![0u8; 16 << 10];
    loop {
        while tls.wants_write() {
            let mut out = Vec::new();
            tls.write_tls(&mut out)?;
            fcx.until_cancelled(conn.write_all(&out)).await?;
        }
        if !tls.is_handshaking() {
            break;
        }
        let n = fcx.until_cancelled(conn.read(&mut buf)).await?;
        // rustls reads a record at a time.
        let mut rest = &buf[..n];
        while !rest.is_empty() {
            tls.read_tls(&mut rest)?;
            tls.process_new_packets(&mut shared)?;
        }
    }
    fcx.recv(&mut drain).await?;
    let mut sink = Vec::new();
    loop {
        let n = fcx.until_cancelled(conn.read(&mut buf)).await?;
        if n == 0 {
            return Ok(());
        }
        let mut rest = &buf[..n];
        while !rest.is_empty() {
            tls.read_tls(&mut rest)?;
            tls.process_new_packets(&mut shared)?;
            let _ = tls
                .reader()
                .read_to_end(&mut sink)
                .map_err(|e| assert_eq!(e.kind(), ErrorKind::WouldBlock));
            if sink.ends_with(b"hi") {
                assert!(sink[..sink.len() - 2].iter().all(|b| *b == b'A'));
                received.store(true, Ordering::SeqCst);
                return Ok(());
            }
        }
    }
}

fn scenario(use_write_all: bool) {
    scenario_mode(if use_write_all { 1 } else { 0 })
}

fn scenario_mode(mode: u8) {
    let r = fictionet::block_on(fictionet::lab(
        fictionet::Seed::from_u64(3),
        move |fcx| async move {
            let (server_cfg, client_cfg) = configs(&fcx);
            let (a, b) = fictionet::pair();
            let c_ep = tcp::endpoint(&fcx, a, "10.0.0.2".parse()?);
            let s_ep = tcp::endpoint(&fcx, b, "10.0.0.1".parse()?);
            let mut listener = s_ep.listen(443)?;
            let (mut drain, d) = fictionet::pair();
            let received = Arc::new(AtomicBool::new(false));
            let got = received.clone();
            let peer = fcx.spawn(move |fcx| async move {
                let conn = fcx.run(c_ep.connect(&fcx, "10.0.0.1:443".parse()?)).await?;
                client(&fcx, conn, client_cfg, d, got).await
            });
            let conn = fcx.run(listener.accept(&fcx)).await?;
            let hello = fcx
                .until_cancelled(crate::tls::tls_server(&fcx, SystemTime::now(), conn))
                .await?;
            let mut conn = fcx.until_cancelled(hello.finish(server_cfg)).await?;
            // Write until a write is pending, then drop that write's future,
            // as a timeout or select! would.
            let chunk = vec![b'A'; 16 << 10];
            if mode == 2 {
                // Control: retry the same bytes, never drop a pending write.
                let big = vec![b'A'; 600 << 10];
                let w = fcx.until_cancelled(conn.write_all(&big));
                let mut d2 = drain;
                fcx.spawn(move |fcx| async move {
                    fcx.sleep(ms(200)).await?;
                    d2.send(fictionet::Packet::new(Vec::new()));
                    Ok(())
                });
                w.await?;
                fcx.until_cancelled(conn.write_all(b"hi")).await?;
                fcx.race(Some(fcx.now() + ms(500)), peer.join(&fcx))
                    .await??;
                eprintln!("control: wrote 600 KiB + 2 without dropping a write");
                assert!(received.load(Ordering::SeqCst));
                fcx.cancel();
                return Ok(());
            }
            let mut total = 0usize;
            loop {
                let mut fut = Box::pin(fcx.until_cancelled(conn.write(&chunk)));
                let polled = poll_fn(|cx| Poll::Ready(fut.as_mut().poll(cx))).await;
                match polled {
                    Poll::Ready(r) => total += r?,
                    Poll::Pending => break, // dropped here
                }
                fcx.idle().await?;
            }
            eprintln!(
                "wrote {total} bytes, then dropped a pending write of {}",
                chunk.len()
            );
            drain.send(fictionet::Packet::new(Vec::new()));
            if mode == 1 {
                fcx.until_cancelled(conn.write_all(b"hi")).await?;
                eprintln!("write_all of 2 bytes returned");
            } else {
                let n = fcx.until_cancelled(conn.write(b"hi")).await?;
                eprintln!("write(b\"hi\") (2 bytes) returned Ok({n})");
                assert_eq!(n, 2);
                fcx.until_cancelled(conn.flush()).await?;
            }
            fcx.race(Some(fcx.now() + ms(500)), peer.join(&fcx))
                .await??;
            assert!(
                received.load(Ordering::SeqCst),
                "the peer received the new bytes"
            );
            fcx.cancel();
            Ok(())
        },
    ));
    r.unwrap();
}

#[test]
fn a_new_write_reports_only_its_own_bytes() {
    scenario(false);
}

#[test]
fn write_all_accepts_new_bytes_after_a_dropped_write() {
    scenario(true);
}

#[test]
fn control_no_dropped_write() {
    scenario_mode(2);
}

mod contract {
    use super::*;
    use fictionet::stdlib::network::ConnError;
    use fictionet::world::Env;
    use fictionet::{FromCancelled, RunStep};
    use fictionet_test_support::sandbox::TlsClient;
    use std::io::Write;
    use std::pin::Pin;
    use std::sync::Mutex;
    use std::task::{Context, Waker};
    use std::time::{Duration, UNIX_EPOCH};

    struct Peer {
        tls: rustls::Connection,
        /// The randomness, time and sessions the peer's rustls reads and
        /// changes.
        shared: rustls::RunState,
        budget: usize,
        terminal: Option<Result<usize, ConnError>>,
        received: Vec<u8>,
        corrupt: bool,
    }

    struct Transport(Arc<Mutex<Peer>>);

    impl<S: 'static, P: 'static> Connection<S, P> for Transport {
        fn poll_read(
            &mut self,
            _: &mut Env<'_, S, P>,
            buf: &mut [u8],
        ) -> Poll<Result<usize, ConnError>> {
            let mut peer = self.0.lock().unwrap();
            if !peer.tls.wants_write() {
                return Poll::Pending;
            }
            let n = peer.tls.write_tls(&mut &mut *buf).unwrap();
            if peer.corrupt {
                buf[n - 1] ^= 1;
            }
            Poll::Ready(Ok(n))
        }

        fn poll_write(
            &mut self,
            _: &mut Env<'_, S, P>,
            data: &[u8],
        ) -> Poll<Result<usize, ConnError>> {
            let mut peer = self.0.lock().unwrap();
            if let Some(result) = peer.terminal.take() {
                return Poll::Ready(result);
            }
            if peer.budget == 0 {
                return Poll::Pending;
            }
            let limit = data.len().min(peer.budget);
            let n = peer.tls.read_tls(&mut &data[..limit]).unwrap();
            peer.budget -= n;
            let Peer {
                tls,
                shared,
                received,
                ..
            } = &mut *peer;
            tls.process_new_packets(shared).unwrap();
            let result = tls.reader().read_to_end(received);
            assert_eq!(result.unwrap_err().kind(), ErrorKind::WouldBlock);
            Poll::Ready(Ok(n))
        }

        fn poll_shutdown(&mut self, _: &mut Env<'_, S, P>) -> Poll<Result<(), ConnError>> {
            Poll::Ready(Ok(()))
        }
    }

    /// Steps `step` once, as the run's task, with a waker that wakes
    /// nothing: what a connection call does now, without waiting.
    fn once<T>(fcx: &Cx, step: T) -> Poll<T::Output>
    where
        T: RunStep + Unpin,
        T::Output: FromCancelled,
    {
        let mut cx = Context::from_waker(Waker::noop());
        Pin::new(&mut fcx.until_cancelled(step)).poll(&mut cx)
    }

    async fn connected(fcx: &Cx, server: bool) -> (BoxedConnection, Arc<Mutex<Peer>>) {
        let start = UNIX_EPOCH + Duration::from_secs(1_800_000_000);
        let (ca, leaf) = certs::issue(fcx, "Test CA", &["secret.test"]).unwrap();
        let config = leaf.server_config(&Budget::unlimited()).unwrap();
        let mut roots = RootCertStore::empty();
        roots.add(ca.cert_der()).unwrap();
        let client_config =
            fictionet_test_support::sandbox::client_config(Some(&Arc::new(roots)), &[]).unwrap();
        let mut shared = fictionet::run::tls_state(fcx, start);
        let session = if server {
            let client = ClientConnection::new(
                client_config.clone(),
                ServerName::try_from("secret.test").unwrap(),
                &mut shared,
            )
            .unwrap();
            rustls::Connection::Client(client)
        } else {
            if let Some(sessions) = &config.sessions {
                shared.server_sessions = Box::new(sessions.clone());
            }
            rustls::Connection::Server(
                rustls::ServerConnection::new(config.config.clone(), &mut shared).unwrap(),
            )
        };
        let peer = Arc::new(Mutex::new(Peer {
            tls: session,
            shared,
            budget: usize::MAX,
            terminal: None,
            received: Vec::new(),
            corrupt: false,
        }));
        let transport = Transport(peer.clone());
        let conn: BoxedConnection = if server {
            let hello = fcx
                .until_cancelled(crate::tls::tls_server(fcx, start, transport))
                .await
                .unwrap();
            let conn = fcx.until_cancelled(hello.finish(config)).await.unwrap();
            assert!(!conn.inner().0.lock().unwrap().tls.is_handshaking());
            Box::new(conn)
        } else {
            let mut shared = fictionet::run::tls_state(fcx, start);
            let session = ClientConnection::new(
                client_config,
                ServerName::try_from("secret.test").unwrap(),
                &mut shared,
            )
            .unwrap();
            let mut conn = TlsClient::with(transport, session, shared);
            conn.handshake(fcx).await.unwrap();
            assert!(!conn.tls.is_handshaking());
            assert!(!conn.conn.0.lock().unwrap().tls.is_handshaking());
            Box::new(conn)
        };
        (conn, peer)
    }

    fn flush_waits_for_complete_ciphertext(server: bool) {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(4),
            move |fcx| async move {
                let (mut client, peer) = connected(&fcx, server).await;
                let data = b"hello";
                {
                    peer.lock().unwrap().budget = 0;
                    assert_eq!(once(&fcx, client.write(data)), Poll::Ready(Ok(data.len())));
                    assert!(once(&fcx, client.flush()).is_pending());
                    let mut complete = false;
                    for _ in 0..128 {
                        assert!(peer.lock().unwrap().received.is_empty());
                        peer.lock().unwrap().budget = 1;
                        match once(&fcx, client.flush()) {
                            Poll::Pending => {
                                // The write before is still on its way, so
                                // this one takes nothing.
                                assert!(once(&fcx, client.write(b"?")).is_pending());
                            }
                            Poll::Ready(result) => {
                                assert_eq!(result, Ok(()));
                                assert_eq!(peer.lock().unwrap().received, data);
                                complete = true;
                                break;
                            }
                        }
                    }
                    assert!(complete, "ciphertext did not drain");
                }
                peer.lock().unwrap().budget = usize::MAX;
                fcx.until_cancelled(client.write_all(b"!")).await?;
                assert_eq!(peer.lock().unwrap().received, b"hello!");
                Ok(())
            },
        ))
        .unwrap();
    }

    /// A write that returned `Pending` took nothing, whatever bytes it
    /// offered: the next write's bytes are its own and go out once, after
    /// the bytes taken before.
    fn a_pending_write_takes_nothing(server: bool) {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(5),
            move |fcx| async move {
                let original = b"original";
                let next: &[&[u8]] = &[original, b"original plus", b"orig", b"other"];
                for flush_by_read in [false, true] {
                    for &next in next {
                        let (mut client, peer) = connected(&fcx, server).await;
                        {
                            peer.lock().unwrap().budget = 1;
                            assert_eq!(
                                once(&fcx, client.write(original)),
                                Poll::Ready(Ok(original.len()))
                            );
                            assert!(once(&fcx, client.write(next)).is_pending());
                            assert!(peer.lock().unwrap().received.is_empty());
                            peer.lock().unwrap().budget = usize::MAX;
                            if flush_by_read {
                                assert!(once(&fcx, client.read(&mut [0])).is_pending());
                                assert_eq!(peer.lock().unwrap().received, original);
                            }
                        }
                        assert_eq!(fcx.until_cancelled(client.write(next)).await?, next.len());
                        fcx.until_cancelled(client.write_all(b"!")).await?;
                        let mut expected = original.to_vec();
                        expected.extend_from_slice(next);
                        expected.push(b'!');
                        assert_eq!(peer.lock().unwrap().received, expected);
                    }
                }
                Ok(())
            },
        ))
        .unwrap();
    }

    fn flush_reports_downstream_failures(server: bool) {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(6),
            move |fcx| async move {
                for partial in [false, true] {
                    for (result, error) in [
                        (Ok(0), ConnError::Closed),
                        (Err(ConnError::Reset), ConnError::Reset),
                        (Err(ConnError::Broken), ConnError::Broken),
                    ] {
                        let (mut client, peer) = connected(&fcx, server).await;
                        if partial {
                            peer.lock().unwrap().budget = 1;
                        } else {
                            peer.lock().unwrap().terminal = Some(result);
                        }
                        assert_eq!(once(&fcx, client.write(b"hello")), Poll::Ready(Ok(5)));
                        if partial {
                            assert!(once(&fcx, client.flush()).is_pending());
                            peer.lock().unwrap().terminal = Some(result);
                        }
                        assert_eq!(once(&fcx, client.flush()), Poll::Ready(Err(error)));
                        assert!(peer.lock().unwrap().received.is_empty());
                    }
                }
                Ok(())
            },
        ))
        .unwrap();
    }

    fn read_propagates_output_failure(
        server: bool,
        incoming: bool,
        result: Result<usize, ConnError>,
        error: ConnError,
    ) {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(7),
            move |fcx| async move {
                let (mut conn, peer) = connected(&fcx, server).await;
                // Leave ciphertext queued: taken, not yet flushed.
                peer.lock().unwrap().budget = 0;
                assert_eq!(once(&fcx, conn.write(b"queued")), Poll::Ready(Ok(6)));
                if incoming {
                    let mut peer = peer.lock().unwrap();
                    peer.tls.refresh_traffic_keys().unwrap();
                    peer.tls.writer().write_all(b"hello").unwrap();
                }
                peer.lock().unwrap().terminal = Some(result);
                let mut buf = [0; 16];
                assert_eq!(once(&fcx, conn.read(&mut buf)), Poll::Ready(Err(error)));
                assert!(peer.lock().unwrap().received.is_empty());
                if incoming && server {
                    assert!(!peer.lock().unwrap().tls.wants_write());
                }
                // The output error must not consume decrypted application bytes.
                peer.lock().unwrap().budget = usize::MAX;
                if incoming {
                    assert_eq!(once(&fcx, conn.read(&mut buf)), Poll::Ready(Ok(5)));
                    assert_eq!(&buf[..5], b"hello");
                } else {
                    assert!(once(&fcx, conn.read(&mut buf)).is_pending());
                }
                Ok(())
            },
        ))
        .unwrap();
    }

    #[test]
    fn server_tls_error_wins_over_output_failure() {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(8),
            |fcx| async move {
                let (mut conn, peer) = connected(&fcx, true).await;
                {
                    let mut peer = peer.lock().unwrap();
                    peer.tls.writer().write_all(b"hello").unwrap();
                    peer.corrupt = true;
                    peer.terminal = Some(Err(ConnError::Reset));
                }
                assert_eq!(
                    once(&fcx, conn.read(&mut [0; 16])),
                    Poll::Ready(Err(ConnError::Broken))
                );
                assert!(peer.lock().unwrap().terminal.is_none());
                Ok(())
            },
        ))
        .unwrap();
    }

    macro_rules! contracts {
        ($name:ident, $server:expr) => {
            mod $name {
                use super::*;

                #[test]
                fn flush_waits_for_complete_ciphertext() {
                    super::flush_waits_for_complete_ciphertext($server);
                }
                #[test]
                fn a_pending_write_takes_nothing() {
                    super::a_pending_write_takes_nothing($server);
                }
                #[test]
                fn flush_reports_downstream_failures() {
                    super::flush_reports_downstream_failures($server);
                }
                #[test]
                fn read_with_input_reports_closed_output() {
                    read_propagates_output_failure($server, true, Ok(0), ConnError::Closed);
                }
                #[test]
                fn read_with_input_reports_reset_output() {
                    read_propagates_output_failure(
                        $server,
                        true,
                        Err(ConnError::Reset),
                        ConnError::Reset,
                    );
                }
                #[test]
                fn read_with_input_reports_broken_output() {
                    read_propagates_output_failure(
                        $server,
                        true,
                        Err(ConnError::Broken),
                        ConnError::Broken,
                    );
                }
                #[test]
                fn read_without_input_reports_closed_output() {
                    read_propagates_output_failure($server, false, Ok(0), ConnError::Closed);
                }
                #[test]
                fn read_without_input_reports_reset_output() {
                    read_propagates_output_failure(
                        $server,
                        false,
                        Err(ConnError::Reset),
                        ConnError::Reset,
                    );
                }
                #[test]
                fn read_without_input_reports_broken_output() {
                    read_propagates_output_failure(
                        $server,
                        false,
                        Err(ConnError::Broken),
                        ConnError::Broken,
                    );
                }
            }
        };
    }

    contracts!(server, true);
    contracts!(sandbox_client, false);
}
