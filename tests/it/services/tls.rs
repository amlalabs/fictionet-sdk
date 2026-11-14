use super::*;
use crate::tls::RustlsClient;
use fictionet_test_support::sandbox::TlsClient;
use std::io::{ErrorKind, Read, Write};

use fictionet::stdlib::layer::{Budget, Chain, Harness, Side, Switch};
use fictionet::stdlib::services::stack::{self, StreamLimits};
use fictionet::stdlib::services::tls::{self, Secure, SelectedConfig, TlsLayer};

#[path = "../../support/starttls.rs"]
mod session;
use session::*;

// ---------------------------------------------------------------------------
// TLS by name

/// A server config for `names`, and roots that trust it.
fn tls_pair(fcx: &Cx, names: &[&str]) -> (SelectedConfig, Arc<rustls::RootCertStore>) {
    let (ca, leaf) = certs::issue(fcx, "Test CA", names).unwrap();
    let mut roots = rustls::RootCertStore::empty();
    roots.add(ca.cert_der()).unwrap();
    (
        leaf.server_config(&Budget::unlimited()).unwrap(),
        Arc::new(roots),
    )
}

/// A connection's run state: the run's randomness and the world's date
/// now.
fn run_state(fcx: &Cx) -> rustls::RunState {
    fictionet::run::tls_state(fcx, std::time::SystemTime::now())
}

/// The run state of a connection serving `config`, with its session store.
fn serving_state(fcx: &Cx, config: &SelectedConfig) -> rustls::RunState {
    let mut shared = run_state(fcx);
    if let Some(sessions) = &config.sessions {
        shared.server_sessions = Box::new(sessions.clone());
    }
    shared
}

/// A connection whose TLS handshake is cut short by a cancel ends as
/// cancelled, not as a broken connection.
#[test]
fn a_cancel_during_the_tls_handshake_is_a_cancel() {
    fictionet_test_support::world::world(Duration::from_secs(60), |fcx| async move {
        let (config, _roots) = tls_pair(&fcx, &["a.test"]);
        let (server, _su, client, _cu) = two_machines(&fcx);
        let mut listener = server.listen(443)?;
        let (tx, rx) = tokio::sync::oneshot::channel();
        fcx.spawn(move |fcx| async move {
            let conn = fcx.run(listener.accept(&fcx)).await?;
            let _ = fcx
                .region(|region_fcx| async move {
                    let stopper = region_fcx.clone();
                    region_fcx.spawn(move |fcx| async move {
                        fcx.sleep(Duration::from_millis(50)).await?;
                        stopper.cancel();
                        Ok(())
                    });
                    let tls = Chain::new(
                        TlsLayer::new(config.config.clone(), serving_state(&region_fcx, &config)),
                        Mail::secure(ConnInfo::default()),
                    );
                    let served = region_fcx.run(fictionet::run::stream(
                        &region_fcx,
                        conn,
                        &ConnInfo::default(),
                        tls,
                        Budget::unlimited(),
                        StreamLimits::default(),
                        |_| {},
                    ))
                    .await;
                    let _ = tx.send(format!("{:?}", served.map(|_| ())));
                    Ok(())
                })
                .await;
            Ok(())
        });
        // The client connects and never says hello.
        let _conn = fcx.run(client
            .connect(&fcx, SocketAddr::new(SERVER.into(), 443)))
            .await?;
        let result = fcx
            .race(Some(fcx.now() + Duration::from_secs(10)), rx)
            .await??;
        // Not a closed connection, nor a broken one: the one cancel.
        assert_eq!(result, "Err(Cancelled)");
        Ok(())
    });
}

#[test]
fn net_routes_tls_by_name_to_each_service() {
    /// Answers each line in upper case.
    #[derive(fictionet_buf::Audit)]
    struct Upper;
    impl LineApp for Upper {
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Next = Infallible;
        type Error = Infallible;
        fn line(
            &mut self,
            line: Result<Vec<u8>, LineError>,
            out: &mut LineOut<'_, Self>,
        ) -> Result<(), Infallible> {
            out.write(&line.unwrap_or_default().to_ascii_uppercase());
            out.write(b"\n");
            Ok(())
        }
    }
    let result = block_on(fictionet::lab(
        fictionet::Seed::from_u64(1),
        move |fcx| async move {
            let (ca, leaf) = certs::issue(&fcx, "Test CA", &["a.test", "b.test"])?;
            let mut roots = rustls::RootCertStore::empty();
            roots.add(ca.cert_der())?;
            let roots = Arc::new(roots);
            let config = leaf.certified_key();
            let (attacher, attachments) = fictionet::attachments();
            let (ca, cb) = (config.clone(), config.clone());
            let addr = Ipv4Addr::new(10, 40, 0, 2);
            Net::new(fictionet_extras::network::cdn_pools())
                .ipv4_only()
                .add_host(
                    fictionet::stdlib::world::net::Host::new("tls")
                        .at(addr)
                        .tls_stack(
                            6514,
                            "a.test",
                            move |_| ca.clone(),
                            fictionet::stdlib::layer::Discard,
                            |_| Echo::stack(),
                        )
                        .tls_stack(
                            6514,
                            "b.test",
                            move |_| cb.clone(),
                            fictionet::stdlib::layer::Discard,
                            |_| Lined::new(Upper),
                        ),
                )
                .start(&fcx, attachments)?;
            let s = machine(&fcx, attacher.attach("agent")?, ME);
            let to = SocketAddr::new(addr.into(), 6514);
            let start = std::time::SystemTime::now();
            let mut a = s.tls(&fcx, to, "a.test", Some(&roots), start).await?;
            let mut buf = [0u8; 64];
            let n = fcx.until_cancelled(a.read(&mut buf)).await?;
            assert_eq!(&buf[..n], b"hello\n");
            let mut b = s.tls(&fcx, to, "b.test", Some(&roots), start).await?;
            fcx.until_cancelled(b.write_all(b"shout\n")).await?;
            let n = fcx.until_cancelled(b.read(&mut buf)).await?;
            assert_eq!(&buf[..n], b"SHOUT\n");
            assert!(
                s.tls(&fcx, to, "c.test", Some(&roots), start)
                    .await
                    .is_err()
            );
            Err::<(), fictionet::Error>(Done.into())
        },
    ));
    assert!(result.unwrap_err().downcast_ref::<Done>().is_some());
}

// ---------------------------------------------------------------------------
// STARTTLS

/// A server config for `mail.test`, and a client config that trusts it.
fn mail_configs(fcx: &Cx) -> (SelectedConfig, Arc<rustls::ClientConfig>) {
    let (config, roots) = tls_pair(fcx, &["mail.test"]);
    let client = fictionet_test_support::sandbox::client_config(Some(&roots), &[]);
    (config, client.unwrap())
}

fn mail_client(fcx: &Cx, config: Arc<rustls::ClientConfig>) -> RustlsClient {
    RustlsClient::with(config, "mail.test", run_state(fcx)).unwrap()
}

/// The client's ciphertext waiting to go out.
fn ciphertext(client: &mut rustls::ClientConnection) -> Vec<u8> {
    let mut bytes = Vec::new();
    while client.wants_write() {
        client.write_tls(&mut bytes).unwrap();
    }
    bytes
}

/// Gives the client the server's ciphertext and returns the plaintext it
/// decrypts.
fn decrypt(client: &mut RustlsClient, mut bytes: &[u8]) -> Vec<u8> {
    let mut plaintext = Vec::new();
    while !bytes.is_empty() {
        assert!(client.read_tls(&mut bytes).unwrap() > 0);
        client.process_new_packets().unwrap();
        if let Err(e) = client.reader().read_to_end(&mut plaintext) {
            assert_eq!(e.kind(), ErrorKind::WouldBlock);
        }
    }
    plaintext
}

/// The plaintext session of connection 1, offering STARTTLS and
/// subscribing to fills in `book`.
fn starttls(fcx: &Cx, config: &SelectedConfig, book: Book) -> Harness<Starttls> {
    let conn = ConnInfo {
        id: Some(1),
        ..ConnInfo::default()
    };
    let mail = Mail::plain(
        conn,
        config.config.clone(),
        serving_state(fcx, config),
        Duration::from_secs(10),
    )
    .subscribing(book);
    Harness::new(fictionet::Seed::from_u64(0), Switch::new(mail))
        .with_worker(fictionet::TaskWorks::new(fcx))
}

/// The calls a test makes of a STARTTLS harness that it holds across the
/// run's waits. An async block cannot prove the harness itself `Send`: the
/// session over TLS is made by a closure over a borrowed TLS layer, and
/// the compiler loses that borrow's lifetime in the block's state.
trait Steps: Send {
    fn push(&mut self, bytes: &[u8]) -> fictionet::Result;
    fn settle(&mut self) -> fictionet::Result;
    fn take_output(&mut self) -> Vec<u8>;
}

impl Steps for Harness<Starttls> {
    fn push(&mut self, bytes: &[u8]) -> fictionet::Result {
        Ok(Harness::push(self, bytes)?)
    }

    fn settle(&mut self) -> fictionet::Result {
        Ok(Harness::settle(self)?)
    }

    fn take_output(&mut self) -> Vec<u8> {
        Harness::take_output(self)
    }
}

/// Fills sent to a session that subscribed before STARTTLS still reach it
/// after: the subscription goes across with the session, and wakes the
/// session over TLS.
#[test]
fn a_subscription_made_before_starttls_wakes_the_session_after_it() {
    block_on(lab(fictionet::Seed::from_u64(4), |fcx| async move {
        let (config, client_config) = mail_configs(&fcx);
        let book = Book::default();
        let mut h: Box<dyn Steps> = Box::new(starttls(&fcx, &config, book.clone()));
        h.settle()?;
        h.take_output();
        h.push(b"SUB\r\n")?;
        assert_eq!(h.take_output(), b"250 subscribed\r\n");
        fill(&book, "7@100");
        fcx.idle().await?;
        h.settle()?;
        assert_eq!(h.take_output(), b"250 fill 7@100\r\n");
        h.push(b"STARTTLS\r\n")?;
        assert_eq!(h.take_output(), b"220 go ahead\r\n");
        let mut client = mail_client(&fcx, client_config);
        for _ in 0..16 {
            h.push(&ciphertext(&mut client))?;
            decrypt(&mut client, &h.take_output());
        }
        assert!(!client.is_handshaking());
        // The session over TLS starts its wait on the inbox.
        fcx.idle().await?;
        // The client sends nothing: the fill alone wakes the session.
        fill(&book, "5@99");
        fcx.idle().await?;
        h.settle()?;
        assert_eq!(decrypt(&mut client, &h.take_output()), b"250 fill 5@99\r\n");
        Ok(())
    }))
    .unwrap();
}

#[test]
fn starttls_hands_the_session_to_tls_once_its_go_ahead_is_written() {
    block_on(lab(fictionet::Seed::from_u64(1), |fcx| async move {
        let (config, client_config) = mail_configs(&fcx);
        let mut h = starttls(&fcx, &config, Book::default());
        h.settle()?;
        assert_eq!(h.take_output(), b"220 mail ready\r\n");
        // While the go-ahead is not written, plaintext stays in charge.
        h.withhold();
        h.push(b"STARTTLS\r\n")?;
        assert!(h.layer().first().is_some());
        h.allow_all()?;
        assert_eq!(h.take_output(), b"220 go ahead\r\n");
        assert!(h.layer().then().is_some());
        let mut client = mail_client(&fcx, client_config);
        for _ in 0..16 {
            h.push(&ciphertext(&mut client))?;
            decrypt(&mut client, &h.take_output());
        }
        assert!(!client.is_handshaking());
        client.writer().write_all(b"EHLO\r\n")?;
        h.push(&ciphertext(&mut client))?;
        assert_eq!(
            decrypt(&mut client, &h.take_output()),
            b"250 hello tls=true sni=mail.test\r\n"
        );
        // The session over TLS is the one from before STARTTLS, carried
        // across it with what TLS settled.
        let session = h.layer().then().and_then(Secure::upper).unwrap();
        assert_eq!(session.conn.id, Some(1));
        // STARTTLS again is refused, and the session goes on.
        client.writer().write_all(b"STARTTLS\r\nEHLO\r\n")?;
        h.push(&ciphertext(&mut client))?;
        assert_eq!(
            decrypt(&mut client, &h.take_output()),
            b"500 what\r\n250 hello tls=true sni=mail.test\r\n"
        );
        Ok(())
    }))
    .unwrap();
}

/// What a client pipelines after STARTTLS, before the go-ahead could reach
/// it, is not a command, and does not reach the session over TLS.
#[test]
fn plaintext_pipelined_after_starttls_is_never_read() {
    block_on(lab(fictionet::Seed::from_u64(2), |fcx| async move {
        let (config, client_config) = mail_configs(&fcx);
        let mut h = starttls(&fcx, &config, Book::default());
        h.settle()?;
        h.take_output();
        h.withhold();
        // In the same segment as STARTTLS, and after it while the go-ahead
        // waits to be written.
        h.push(b"STARTTLS\r\nEHLO\r\n")?;
        h.push(b"EHLO\r\n")?;
        h.allow_all()?;
        assert_eq!(h.take_output(), b"220 go ahead\r\n");
        let mut client = mail_client(&fcx, client_config);
        for _ in 0..16 {
            h.push(&ciphertext(&mut client))?;
            decrypt(&mut client, &h.take_output());
        }
        assert!(!client.is_handshaking());
        // The session over TLS answers only what came over TLS.
        client.writer().write_all(b"EHLO\r\n")?;
        h.push(&ciphertext(&mut client))?;
        assert_eq!(
            decrypt(&mut client, &h.take_output()),
            b"250 hello tls=true sni=mail.test\r\n"
        );
        Ok(())
    }))
    .unwrap();
}

/// A careless session that keeps what the client pipelined after STARTTLS
/// still cannot pass it to TLS, whether it hands it over or stops taking
/// input and leaves it below: the switch drops it. Plaintext reaching TLS
/// would fail the handshake.
#[test]
fn a_careless_session_cannot_pass_pipelined_plaintext_to_tls() {
    let cases: [(Careless, &[&[u8]]); 3] = [
        (Careless::HandsOver, &[b"STARTTLS\r\nEHLO\r\n", b"EHLO\r\n"]),
        // The rest of the chunk handed back, then a chunk refused whole.
        (Careless::Refuses, &[b"STARTTLS\r\nEHLO\r\n"]),
        (Careless::Refuses, &[b"STARTTLS\r\n", b"EHLO\r\n"]),
    ];
    for (careless, pushes) in cases {
        block_on(lab(fictionet::Seed::from_u64(5), move |fcx| async move {
            let (config, client_config) = mail_configs(&fcx);
            let mut mail = Mail::plain(
                ConnInfo::default(),
                config.config.clone(),
                serving_state(&fcx, &config),
                Duration::from_secs(10),
            );
            mail.careless = Some(careless);
            let mut h = Harness::new(fictionet::Seed::from_u64(0), Starttls::new(mail))
                .with_worker(fictionet::TaskWorks::new(&fcx));
            h.settle()?;
            h.take_output();
            h.withhold();
            for bytes in pushes {
                h.push(bytes)?;
            }
            h.allow_all()?;
            assert_eq!(h.take_output(), b"220 go ahead\r\n");
            assert!(h.layer().then().is_some());
            let mut client = mail_client(&fcx, client_config);
            for _ in 0..16 {
                h.push(&ciphertext(&mut client))?;
                decrypt(&mut client, &h.take_output());
            }
            assert!(!client.is_handshaking());
            client.writer().write_all(b"EHLO\r\n")?;
            h.push(&ciphertext(&mut client))?;
            assert_eq!(
                decrypt(&mut client, &h.take_output()),
                b"250 hello tls=true sni=mail.test\r\n"
            );
            Ok(())
        }))
        .unwrap();
    }
}

/// After the go-ahead, bytes that are not a TLS handshake end the
/// connection with the TLS layer's failure.
#[test]
fn a_failed_starttls_handshake_ends_the_connection() {
    block_on(lab(fictionet::Seed::from_u64(3), |fcx| async move {
        let (config, _client_config) = mail_configs(&fcx);
        let mut h = starttls(&fcx, &config, Book::default());
        h.push(b"STARTTLS\r\n")?;
        assert!(h.layer().then().is_some());
        let failed = h.push(b"EHLO\r\nEHLO\r\nEHLO\r\n");
        assert!(
            matches!(failed, Err(Side::Upper(Side::Lower(_)))),
            "{failed:?}"
        );
        Ok(())
    }))
    .unwrap();
}

#[test]
fn net_performs_starttls_for_a_session_that_asks() {
    let result = block_on(fictionet::lab(
        fictionet::Seed::from_u64(1),
        move |fcx| async move {
            let (config, roots) = tls_pair(&fcx, &["mail.test"]);
            let world = fcx.clone();
            let (attacher, attachments) = fictionet::attachments();
            let addr = Ipv4Addr::new(10, 40, 0, 25);
            let handshake = fictionet::stdlib::world::net::Limits::default().handshake;
            Net::new(fictionet_extras::network::cdn_pools())
                .ipv4_only()
                .host("mail", |h| {
                    h.at(addr).dns_name("mail.test").tcp_stack(
                        25,
                        fictionet::stdlib::layer::Discard,
                        move |conn: &ConnInfo| {
                            Starttls::new(Mail::plain(
                                conn.clone(),
                                config.config.clone(),
                                serving_state(&world, &config),
                                handshake,
                            ))
                        },
                    )
                })
                .start(&fcx, attachments)?;
            let s = machine(&fcx, attacher.attach("agent")?, ME);
            let mut tcp = fcx.run(s
                .tcp
                .connect(&fcx, SocketAddr::new(addr.into(), 25)))
                .await?;
            assert_eq!(read_some(&fcx, &mut tcp, 16).await, b"220 mail ready\r\n");
            fcx.until_cancelled(tcp.write_all(b"STARTTLS\r\n")).await?;
            assert_eq!(read_some(&fcx, &mut tcp, 14).await, b"220 go ahead\r\n");
            let mut tls = TlsClient::new(
                &fcx,
                tcp,
                &roots,
                "mail.test",
                &[],
                std::time::SystemTime::now(),
            )?;
            tls.handshake(&fcx).await?;
            fcx.until_cancelled(tls.write_all(b"EHLO\r\n")).await?;
            let mut buf = [0u8; 128];
            let n = fcx.until_cancelled(tls.read(&mut buf)).await?;
            assert_eq!(&buf[..n], b"250 hello tls=true sni=mail.test\r\n");
            Err::<(), fictionet::Error>(Done.into())
        },
    ));
    assert!(result.unwrap_err().downcast_ref::<Done>().is_some());
}

/// A STARTTLS handshake has the handshake limit the session was given:
/// here the network's.
#[test]
fn net_limits_a_starttls_handshake() {
    fictionet_test_support::world::world(Duration::from_secs(60), move |fcx| async move {
        let (config, _roots) = tls_pair(&fcx, &["mail.test"]);
        let world = fcx.clone();
        let (attacher, attachments) = fictionet::attachments();
        let addr = Ipv4Addr::new(10, 40, 0, 25);
        let limits = fictionet::stdlib::world::net::Limits {
            handshake: Duration::from_millis(200),
            ..Default::default()
        };
        Net::new(fictionet_extras::network::cdn_pools())
            .ipv4_only()
            .limits(limits)
            .host("mail", |h| {
                h.at(addr).tcp_stack(
                    25,
                    fictionet::stdlib::layer::Discard,
                    move |conn: &ConnInfo| {
                        Starttls::new(Mail::plain(
                            conn.clone(),
                            config.config.clone(),
                            serving_state(&world, &config),
                            limits.handshake,
                        ))
                    },
                )
            })
            .start(&fcx, attachments)?;
        let s = machine(&fcx, attacher.attach("agent")?, ME);
        let mut conn = fcx.run(s
            .tcp
            .connect(&fcx, SocketAddr::new(addr.into(), 25)))
            .await?;
        assert_eq!(read_some(&fcx, &mut conn, 16).await, b"220 mail ready\r\n");
        fcx.until_cancelled(conn.write_all(b"STARTTLS\r\n")).await?;
        assert_eq!(read_some(&fcx, &mut conn, 14).await, b"220 go ahead\r\n");
        // The client never starts its handshake.
        let started = fcx.now();
        assert_eq!(fcx.until_cancelled(conn.read(&mut [0; 1])).await?, 0);
        assert_eq!(
            fcx.now().since_start() - started.since_start(),
            Duration::from_millis(200)
        );
        Ok(())
    });
}
