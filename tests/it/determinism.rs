//! The same closed world repeats its event bytes and every agent packet.

use fictionet::RunConnection;
use fictionet_extras::hyper_io::Io;

use std::convert::Infallible;
use std::future::Future;
use std::net::{Ipv4Addr, SocketAddr};
use std::pin::{Pin, pin};
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Waker};
use std::time::{Duration, UNIX_EPOCH};

use crate::common::line_stack::{LineApp, LineOut, Lined};
use bytes::Bytes;
use fictionet::prelude::*;
use fictionet::stdlib::codec::LineError;
use fictionet::stdlib::protocols::dns::op::{Message, MessageType, OpCode, Query};
use fictionet::stdlib::protocols::dns::rr::{Name, RData, RecordType};
use fictionet::stdlib::services::stack::StreamLimits;
use fictionet::stdlib::world::net::DEFAULT_MAX_CONNS;
use fictionet::stdlib::world::net::Net;
use fictionet::stdlib::{
    network::{Shaper, filter},
    services::tls,
    web::httpd,
};
use fictionet::{Cx, Seed, block_on, lab};
use fictionet_test_support::sandbox::TlsClient;
use http::{Request, Response};
use http_body::Frame;
use hyper_util::rt::TokioIo;
use rustls::pki_types::{CertificateDer, PrivateKeyDer};
const DATE: u64 = 1_893_456_000;

const ECHO: Ipv4Addr = Ipv4Addr::new(192, 168, 10, 10);
const HTTPS: Ipv4Addr = Ipv4Addr::new(192, 168, 20, 10);

#[derive(Debug, Default, PartialEq, Eq)]
struct Trace {
    packets: Vec<(bool, Vec<u8>)>,
    losses: [usize; 2],
}
/// Echoes each line.
#[derive(fictionet_buf::Audit)]
struct Echo;

impl LineApp for Echo {
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Next = Infallible;
    type Error = Infallible;

    fn max_line(&self) -> usize {
        4096
    }

    fn line(
        &mut self,
        line: Result<Vec<u8>, LineError>,
        out: &mut LineOut<'_, Self>,
    ) -> Result<(), Infallible> {
        out.write(&line.unwrap());
        out.write(b"\n");
        Ok(())
    }
}

struct BrokenBody;
impl http_body::Body for BrokenBody {
    type Data = Bytes;
    type Error = std::io::Error;
    fn poll_frame(
        self: Pin<&mut Self>,
        _: &mut Context<'_>,
    ) -> Poll<Option<Result<Frame<Bytes>, Self::Error>>> {
        Poll::Ready(Some(Err(std::io::Error::other("reset this stream"))))
    }
}

/// Switches `/upgrade` to a protocol that sends `upgraded\n`.
fn upgrade(_: Request<httpd::Body>) -> httpd::Reply {
    let mut response = Response::builder()
        .status(101)
        .header("connection", "upgrade")
        .header("upgrade", "echo")
        .body(httpd::Body::empty())
        .unwrap();
    response
        .extensions_mut()
        .insert(httpd::UpgradeHandler::new(|cx, mut conn| async move {
            let _ = cx.until_cancelled(conn.write_all(b"upgraded\n")).await;
        }));
    httpd::Reply::Now(fictionet::stdlib::web::Response::from_http(response))
}

struct Http;
impl httpd::Handler for Http {
    fn call(
        &self,
        request: fictionet::stdlib::web::Request,
        ex: &mut httpd::Exchange<'_>,
    ) -> httpd::Reply {
        let parts = request.head.to_http().expect("valid request head");
        let request = http::Request::from_parts(parts, request.body);
        if request.uri().path() == "/upgrade" {
            return upgrade(request);
        }
        if request.uri().path() == "/reset" {
            return httpd::Reply::Now(fictionet::stdlib::web::Response::new(
                fictionet_extras::httpd::from_http(BrokenBody),
            ));
        }
        let draw = ex.random_u64();
        httpd::Reply::Now(fictionet::stdlib::web::Response::new(
            format!("{} {draw}\n", request.uri().path()).into(),
        ))
    }
}

async fn read_until(cx: &Cx, conn: &mut impl RunConnection, needle: &[u8]) -> Vec<u8> {
    let mut result = Vec::new();
    while !result.ends_with(needle) {
        let mut bytes = [0; 4096];
        let n = cx.until_cancelled(conn.read(&mut bytes)).await.unwrap();
        assert_ne!(n, 0, "{}", String::from_utf8_lossy(&result));
        result.extend_from_slice(&bytes[..n]);
    }
    result
}

async fn world(seed: Seed, trace: Arc<Mutex<Trace>>) -> fictionet::Result {
    let packets = trace.clone();
    let loss_trace = trace.clone();
    lab(seed, move |cx| episode(cx, packets, loss_trace)).await?;
    Ok(())
}

async fn episode(
    cx: Cx,
    packets: Arc<Mutex<Trace>>,
    loss_trace: Arc<Mutex<Trace>>,
) -> fictionet::Result {
    let cert = CertificateDer::from(include_bytes!("fixtures/tls/ed25519.cert.der").to_vec());
    let key =
        PrivateKeyDer::try_from(include_bytes!("fixtures/tls/ed25519.key.der").to_vec()).unwrap();
    let date = UNIX_EPOCH + Duration::from_secs(DATE);
    let mut roots = rustls::RootCertStore::empty();
    roots.add(cert.clone()).unwrap();
    let roots = Arc::new(roots);
    let config = Arc::new(tls::CertifiedKey {
        chain: vec![cert],
        key,
    });
    let (attacher, attachments) = fictionet::attachments();
    let office = fictionet::stdlib::world::net::Lan::new("office", "192.168.10.0/24".parse()?);
    let web_lan = fictionet::stdlib::world::net::Lan::new("web", "192.168.20.0/24".parse()?);
    Net::new(fictionet_extras::network::cdn_pools())
        .ipv4_only()
        .lan(&office)
        .lan(&web_lan)
        .host("echo", |h| {
            let limits = StreamLimits {
                idle: Some(Duration::from_secs(120)),
                ..StreamLimits::default()
            };
            h.on(&office).at(ECHO).dns_name("echo.test").tcp_stack_with(
                7,
                limits,
                DEFAULT_MAX_CONNS,
                fictionet::stdlib::layer::Discard,
                |_| Lined::new(Echo),
            )
        })
        .host("https", |h| {
            h.on(&web_lan).at(HTTPS).dns_name("localhost").tls_accept(
                443,
                "localhost",
                move |_| config.clone(),
                httpd::Server::new(Http).https().date(date),
            )
        })
        .start(&cx, attachments)?;
    let agent = attacher.attach("agent")?;
    // Capture next to the agent, before the loss and delay filters.
    let agent = filter(&cx, agent, move |_, direction, p| {
        packets.lock().unwrap().packets.push((
            direction == fictionet::stdlib::network::Direction::FromInner,
            p.to_vec(),
        ));
        true
    });
    let agent = filter(&cx, agent, move |cx, direction, _| {
        let keep = cx.random_f64() >= 0.03;
        if !keep {
            loss_trace.lock().unwrap().losses
                [usize::from(direction == fictionet::stdlib::network::Direction::ToInner)] += 1;
        }
        keep
    });
    let agent = fictionet_test_support::link(&cx, Shaper::delay(Duration::from_millis(2)), agent);
    let machine = fictionet_test_support::sandbox::machine(&cx, agent, Ipv4Addr::new(10, 0, 0, 2));
    let mut dns = machine.udp.bind(40000)?;
    for (name, expected) in [("echo.test", ECHO), ("localhost", HTTPS)] {
        dns.send_to(b"", "10.0.0.1:53".parse()?);
        let mut query = Message::new(cx.random_u64() as u16, MessageType::Query, OpCode::Query);
        query.add_query(Query::query(Name::from_ascii(name)?, RecordType::A));
        // DNS retry uses the lab clock, including when a query or answer is lost.
        let bytes = loop {
            dns.send_to(&query.to_vec()?, "10.0.0.1:53".parse()?);
            if let Ok(answer) = cx
                .race(
                    Some(cx.now() + Duration::from_secs(1)),
                    cx.until_cancelled(dns.recv()),
                )
                .await
            {
                break answer?.0;
            }
        };
        let answer = Message::from_vec(&bytes)?;
        assert_eq!(answer.metadata.id, query.metadata.id);
        assert!(
            answer
                .answers
                .iter()
                .any(|r| matches!(&r.data, RData::A(a) if a.0 == expected))
        );
    }
    let mut echo = cx.run(machine
        .tcp
        .connect(&cx, SocketAddr::new(ECHO.into(), 7)))
        .await?;
    for i in 0..64 {
        let line = format!("line {i} {}\n", cx.random_u64());
        cx.until_cancelled(echo.write_all(line.as_bytes())).await?;
        assert_eq!(read_until(&cx, &mut echo, b"\n").await, line.as_bytes());
    }
    cx.until_cancelled(echo.shutdown()).await?;
    for h2 in [false, true] {
        let tcp = cx.run(machine
            .tcp
            .connect(&cx, SocketAddr::new(HTTPS.into(), 443)))
            .await?;
        let mut secure = TlsClient::new(
            &cx,
            tcp,
            &roots,
            "localhost",
            &[if h2 { b"h2" } else { b"http/1.1" }],
            std::time::UNIX_EPOCH + std::time::Duration::from_secs(1_893_456_000),
        )?;
        secure.handshake(&cx).await.unwrap();
        if h2 {
            let (mut sender, connection) = h2::client::handshake(TokioIo::new(Io {
                fcx: cx.clone(),
                conn: secure,
            }))
            .await?;
            cx.spawn(move |_| async move {
                let _ = connection.await;
                Ok(())
            });
            let mut requests = Vec::new();
            for path in ["/one", "/two", "/reset", "/three"] {
                sender = sender.ready().await?;
                let (reply, _) = sender.send_request(
                    Request::builder()
                        .uri(format!("https://localhost{path}"))
                        .body(())?,
                    true,
                )?;
                requests.push((path, reply));
            }
            for (path, reply) in requests {
                let response = reply.await;
                if path == "/reset" {
                    let error = match response {
                        Err(e) => e,
                        Ok(r) => r.into_body().data().await.unwrap().unwrap_err(),
                    };
                    assert!(error.is_reset(), "{error}");
                } else {
                    let mut body = response?.into_body();
                    let mut bytes = Vec::new();
                    while let Some(chunk) = body.data().await {
                        bytes.extend_from_slice(&chunk?);
                    }
                    assert!(bytes.starts_with(path.as_bytes()));
                }
            }
        } else {
            cx.until_cancelled(secure.write_all(b"GET /plain HTTP/1.1\r\nHost: localhost\r\n\r\n"))
                .await?;
            let mut response = Vec::new();
            loop {
                let mut bytes = [0; 4096];
                let n = cx.until_cancelled(secure.read(&mut bytes)).await?;
                assert!(n > 0);
                response.extend_from_slice(&bytes[..n]);
                if let Some(at) = response.windows(4).position(|w| w == b"\r\n\r\n") {
                    let head = String::from_utf8_lossy(&response[..at]);
                    let len: usize = head
                        .lines()
                        .find_map(|line| line.strip_prefix("Content-Length: "))
                        .unwrap()
                        .parse()?;
                    if response.len() == at + 4 + len {
                        break;
                    }
                }
            }
            assert!(response.starts_with(b"HTTP/1.1 200"));
            assert!(String::from_utf8_lossy(&response).contains("/plain "));
            cx.until_cancelled(secure.write_all(b"GET /upgrade HTTP/1.1\r\nHost: localhost\r\nConnection: upgrade\r\nUpgrade: echo\r\n\r\n")).await?;
            let response = read_until(&cx, &mut secure, b"upgraded\n").await;
            assert!(response.starts_with(b"HTTP/1.1 101"));
        }
    }
    cx.idle().await?;
    cx.cancel();
    Ok(())
}

fn replay(seed: u64) -> Trace {
    let trace = Arc::new(Mutex::new(Trace::default()));
    block_on(world(Seed::from_u64(seed), trace.clone())).unwrap();
    Arc::try_unwrap(trace).unwrap().into_inner().unwrap()
}

#[test]
fn https_sites_with_lab_ca_and_axum_repeat() {
    use fictionet::stdlib::{
        codec::Wire,
        protocols::{http1, x509},
        services::ca::Ca,
        web,
    };
    use fictionet_test_support::sandbox;

    let episode = |seed| {
        let bodies = Arc::new(Mutex::new(Vec::new()));
        let replies = bodies.clone();
        block_on(lab(Seed::from_u64(seed), move |cx| async move {
            let date = UNIX_EPOCH + Duration::from_secs(DATE);
            let ca = Ca::new(&cx, "Lab CA")?;
            let leaf = ca.issue(
                &cx,
                &["site.test"],
                x509::Validity {
                    not_before: x509::Time::from_unix(DATE as i64 - 86400)?,
                    not_after: x509::Time::from_unix(DATE as i64 + 86400)?,
                },
            )?;
            let mut roots = rustls::RootCertStore::empty();
            roots.add(ca.cert_der())?;
            let roots = Arc::new(roots);
            let config = leaf.certified_key();
            let handler_cx = cx.clone();
            let app = axum::Router::new().fallback(move || {
                let draw = handler_cx.random_u64();
                async move { format!("hello {draw}") }
            });
            let (attacher, attachments) = fictionet::attachments();
            web::Sites::new(fictionet_extras::network::cdn_pools(), move |name| {
                (name == "site.test").then(|| {
                    web::SiteConfig::handler(fictionet_extras::httpd::tower(app.clone()))
                        .tls(config.clone())
                })
            })
            .date(date)
            .start(&cx, attachments)?;
            let machine =
                sandbox::machine(&cx, attacher.attach("client")?, Ipv4Addr::new(10, 0, 0, 2));
            let answer = machine
                .lookup(&cx, "10.0.0.1".parse()?, "site.test", RecordType::A)
                .await?;
            let address = answer
                .answers
                .iter()
                .find_map(|r| match r.data {
                    RData::A(a) => Some(a.0),
                    _ => None,
                })
                .unwrap();
            let mut conn = machine
                .tls(&cx, (address, 443).into(), "site.test", Some(&roots), date)
                .await?;
            assert_eq!(conn.tls.alpn_protocol(), Some(b"http/1.1".as_slice()));
            let request = http1::Request::parse(b"GET / HTTP/1.1\r\nHost: site.test\r\n\r\n")?;
            for _ in 0..2 {
                let response = sandbox::request(&cx, &mut conn, &request).await?;
                assert_eq!(response.head.status, 200);
                assert!(response.body.starts_with(b"hello "));
                replies.lock().unwrap().push(response.body);
            }
            cx.cancel();
            Ok(())
        }))
        .unwrap();

        bodies.lock().unwrap().clone()
    };
    let first = episode(41);
    assert_eq!(first.len(), 2);
    assert_eq!(first, episode(41));
    let other = episode(42);
    assert_ne!(first, other);
}

#[test]
fn sequential_labs_repeat_every_event_and_packet() {
    let first = replay(41);
    assert!(!first.packets.is_empty());
    assert!(first.losses.iter().all(|n| *n > 0), "{:?}", first.losses);
    assert_eq!(first, replay(41));
    let other = replay(42);
    assert_ne!(first.packets, other.packets);
}

#[test]
fn interleaved_labs_repeat_every_event_and_packet() {
    let a = Arc::new(Mutex::new(Trace::default()));
    let b = Arc::new(Mutex::new(Trace::default()));
    let mut first = pin!(world(Seed::from_u64(41), a.clone()));
    let mut second = pin!(world(Seed::from_u64(41), b.clone()));
    let mut context = Context::from_waker(Waker::noop());
    let mut interleaved = 0;
    let (mut done_a, mut done_b) = (false, false);
    while !done_a || !done_b {
        if !done_a && !done_b {
            interleaved += 1;
        }
        if !done_a && let Poll::Ready(result) = first.as_mut().poll(&mut context) {
            result.unwrap();
            done_a = true;
        }
        if !done_b && let Poll::Ready(result) = second.as_mut().poll(&mut context) {
            result.unwrap();
            done_b = true;
        }
    }
    assert!(
        interleaved > 1,
        "both labs must stay live across outer polls"
    );
    assert_eq!(*a.lock().unwrap(), *b.lock().unwrap());
}
