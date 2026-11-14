use fictionet::stdlib::{
    codec::Wire,
    protocols::{
        dns::rr::{RData, RecordType},
        http1,
        x509::{Time, Validity},
    },
    services::ca::Ca,
    web,
};
use fictionet_test_support::sandbox;
use std::net::{Ipv4Addr, SocketAddr};
use std::sync::Arc;
use std::time::{Duration, UNIX_EPOCH};

#[test]
fn sandbox_looks_up_connects_and_requests_with_optional_roots() {
    let result = fictionet::block_on(fictionet::lab(
        fictionet::Seed::from_u64(9),
        |fcx| async move {
            let start = UNIX_EPOCH + Duration::from_secs(1_800_000_000);
            let ca = Ca::new(&fcx, "Lab CA")?;
            let leaf = ca.issue(
                &fcx,
                &["site.test"],
                Validity {
                    not_before: Time::from_unix(1_700_000_000)?,
                    not_after: Time::from_unix(1_900_000_000)?,
                },
            )?;
            let mut roots = rustls::RootCertStore::empty();
            roots.add(ca.cert_der())?;
            let roots = Arc::new(roots);
            let config = leaf.certified_key();
            let (attacher, attachments) = fictionet::attachments();
            web::Sites::new(fictionet_extras::network::cdn_pools(), move |name| {
                (name == "site.test").then(|| {
                    web::SiteConfig::handler(fictionet_extras::httpd::tower(
                        axum::Router::new().fallback(|| async { "hello" }),
                    ))
                    .tls(config.clone())
                })
            })
            .start(&fcx, attachments)?;
            let machine =
                sandbox::machine(&fcx, attacher.attach("client")?, Ipv4Addr::new(10, 0, 0, 2));
            let answer = machine
                .lookup(
                    &fcx,
                    Ipv4Addr::new(10, 0, 0, 1).into(),
                    "site.test",
                    RecordType::A,
                )
                .await?;
            let address = answer
                .answers
                .iter()
                .find_map(|r| match r.data {
                    RData::A(a) => Some(a.0),
                    _ => None,
                })
                .unwrap();
            let to = SocketAddr::new(address.into(), 443);
            let mut conn = machine
                .tls(&fcx, to, "site.test", Some(&roots), start)
                .await?;
            let request = http1::Request::parse(b"GET / HTTP/1.1\r\nHost: site.test\r\n\r\n")?;
            let response = sandbox::request(&fcx, &mut conn, &request).await?;
            assert_eq!(response.head.status, 200);
            assert_eq!(response.body, b"hello");
            let empty = Arc::new(rustls::RootCertStore::empty());
            assert!(
                machine
                    .tls(&fcx, to, "site.test", Some(&empty), start)
                    .await
                    .is_err()
            );
            let mut conn = machine.tls(&fcx, to, "site.test", None, start).await?;
            assert_eq!(
                sandbox::request(&fcx, &mut conn, &request).await?.body,
                b"hello"
            );
            Err(fictionet::Error::msg("finished"))
        },
    ));
    assert_eq!(result.unwrap_err().to_string(), "finished");
}

/// A sandbox whose budget has no room for the site's TLS handshake sends
/// one ClientHello. The world must not stall on it: the handshake waits
/// for memory, the world's clock moves on, and the connection's own
/// handshake timer ends it.
#[test]
fn a_client_hello_past_the_sandbox_budget_does_not_stall_the_world() {
    use fictionet::stdlib::network::ConnectionExt;
    use fictionet::stdlib::world::net::Limits;
    use std::io::Write;
    fictionet_test_support::world::world(Duration::from_secs(60), |fcx| async move {
        let start = UNIX_EPOCH + Duration::from_secs(1_800_000_000);
        let ca = Ca::new(&fcx, "Lab CA")?;
        let leaf = ca.issue(
            &fcx,
            &["site.test"],
            Validity {
                not_before: Time::from_unix(1_700_000_000)?,
                not_after: Time::from_unix(1_900_000_000)?,
            },
        )?;
        let config = leaf.certified_key();
        let handshake = Duration::from_secs(2);
        let (attacher, attachments) = fictionet::attachments();
        web::Sites::new(fictionet_extras::network::cdn_pools(), move |name| {
            (name == "site.test").then(|| {
                web::SiteConfig::handler(fictionet_extras::httpd::tower(
                    axum::Router::new().fallback(|| async { "hello" }),
                ))
                .tls(config.clone())
            })
        })
        .into_net()
        .limits(Limits {
            handshake,
            sandbox_budget: 64 << 10,
            ..Limits::default()
        })
        .start(&fcx, attachments)?;
        let machine =
            sandbox::machine(&fcx, attacher.attach("client")?, Ipv4Addr::new(10, 0, 0, 2));
        let answer = machine
            .lookup(
                &fcx,
                Ipv4Addr::new(10, 0, 0, 1).into(),
                "site.test",
                RecordType::A,
            )
            .await?;
        let address = answer
            .answers
            .iter()
            .find_map(|r| match r.data {
                RData::A(a) => Some(a.0),
                _ => None,
            })
            .expect("an address for the site");
        let mut roots = rustls::RootCertStore::empty();
        roots.add(ca.cert_der())?;
        let mut shared = fictionet::run::tls_state(&fcx, start);
        let client = fictionet::stdlib::services::tls::client_config_builder()
            .with_safe_default_protocol_versions()?
            .with_root_certificates(roots)
            .with_no_client_auth();
        let mut tls = rustls::ClientConnection::new(
            Arc::new(client),
            "site.test".try_into().expect("a server name"),
            &mut shared,
        )?;
        let mut hello = Vec::new();
        tls.write_tls(&mut hello)?;
        let mut conn = fcx.run(machine
            .tcp
            .connect(&fcx, SocketAddr::new(address.into(), 443)))
            .await?;
        let sent = fcx.now();
        fcx.until_cancelled(conn.write_all(&hello)).await?;
        // The world answers, refuses, or waits; whichever, its clock moves
        // on, and the handshake timer ends the connection.
        let mut answer = Vec::new();
        let ended = fcx
            .race(Some(sent + 10 * handshake), async {
                let mut buf = [0; 4096];
                loop {
                    match fcx.until_cancelled(conn.read(&mut buf)).await {
                        Ok(0) | Err(_) => break,
                        Ok(n) => answer.write_all(&buf[..n]).expect("a Vec takes bytes"),
                    }
                }
            })
            .await;
        assert!(ended.is_ok(), "the connection outlived its handshake timer");
        assert!(
            fcx.now() >= sent + handshake,
            "the connection ended before its handshake timer, at {:?}",
            fcx.now().since_start() - sent.since_start()
        );
        Ok(())
    });
}

#[test]
fn installing_cloned_servers_keeps_virtual_hosts_separate() {
    use fictionet::stdlib::{
        web::httpd,
        world::net::{Host, Net},
    };
    fictionet::block_on(fictionet::lab(
        fictionet::Seed::from_u64(10),
        |fcx| async move {
            let server = httpd::Server::new(fictionet_test_support::handler(
                |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>,
                 _: http::Request<bytes::Bytes>| {
                    http::Response::new("hello".into())
                },
            ));
            let (attacher, attachments) = fictionet::attachments();
            Net::new(fictionet_extras::network::cdn_pools())
                .add_host(
                    server.clone().served_by(
                        Host::new("one")
                            .dns_name("one.test")
                            .at(Ipv4Addr::new(203, 0, 113, 1)),
                    ),
                )
                .add_host(
                    server.served_by(
                        Host::new("two")
                            .dns_name("two.test")
                            .at(Ipv4Addr::new(203, 0, 113, 2)),
                    ),
                )
                .start(&fcx, attachments)?;
            let machine =
                sandbox::machine(&fcx, attacher.attach("client")?, Ipv4Addr::new(10, 0, 0, 2));
            for (last, name, status) in [
                (1, "one.test", 200),
                (1, "two.test", 421),
                (2, "two.test", 200),
                (2, "one.test", 421),
            ] {
                let to = SocketAddr::new(Ipv4Addr::new(203, 0, 113, last).into(), 80);
                let mut conn = fcx.run(machine.tcp.connect(&fcx, to)).await?;
                let request = http1::Request::parse(
                    format!("GET / HTTP/1.1\r\nHost: {name}\r\n\r\n").as_bytes(),
                )?;
                assert_eq!(
                    sandbox::request(&fcx, &mut conn, &request)
                        .await?
                        .head
                        .status,
                    status
                );
            }
            fcx.cancel();
            Ok(())
        },
    ))
    .unwrap();
}
