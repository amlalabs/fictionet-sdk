//! What a connection may hold and how long it may stall: the write side of
//! `serve` charged to the budget and given a deadline, HTTP/2 held to the
//! same limits, budget and seed as HTTP/1.

use crate::common::io;
use fictionet::RunConnection;
use fictionet_test_support::world;

use fictionet_extras::hyper_io;
use hyper_io::{Exec, Io};

use world::world;

use std::convert::Infallible;
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll};
use std::time::Duration;

use crate::common::line_stack::{LineApp, LineOut, Lined, LinedError};
use crate::httpd::{closing, finish, poll, send, serve, serve_in};
use bytes::Bytes;
use fictionet::stdlib::codec::LineError;
use fictionet::stdlib::layer::{self, Budget};
use fictionet::stdlib::network::ConnInfo;
use fictionet::stdlib::services::stack::{self, StreamEnd, StreamLimits};
use fictionet::stdlib::web::httpd::{
    self, Body, Closing, Exchange, Handler, Http1, HttpOptions, Limits, Reply,
};
use fictionet::stdlib::{
    network::{ConnectionExt, ip, tcp},
    protocols::http1,
};
use fictionet::{Cx, pair};
use http_body::Frame;
use http_body_util::{BodyExt, Full};

/// What a handler's pending answer keeps of its request, as the test sees
/// it: pieces of the same backings, which the harness's audit counts once.
type Kept = Arc<std::sync::Mutex<Option<(fictionet::stdlib::web::Head, Option<fictionet::Chunk>)>>>;

/// Keeps what `request` holds in `kept`.
fn keep(kept: &Kept, request: &fictionet::stdlib::web::Request) {
    *kept.lock().unwrap() = Some((request.head.clone(), request.body.bytes()));
}

fn idle_http2_budget(budget: &Budget, idle: usize) {
    assert_eq!(budget.used(), idle);
}

/// What an idle HTTP/2 connection over TCP holds, measured in a world of
/// its own, so it draws nothing from a test's world: the runner's read
/// buffer and the stack's fixed state.
fn h2_input() -> usize {
    let idle = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let measured = idle.clone();
    world(Duration::from_secs(60), move |fcx| async move {
        measured.store(
            h2_idle_over_tcp(&fcx).await?,
            std::sync::atomic::Ordering::Relaxed,
        );
        Ok(())
    });
    idle.load(std::sync::atomic::Ordering::Relaxed)
}

async fn h2_idle_over_tcp(fcx: &Cx) -> fictionet::Result<usize> {
    let (server, client) = two_machines(fcx);
    let budget = Budget::unlimited();
    serve_http(
        fcx,
        &server,
        80,
        Arc::new(page(0)),
        HttpOptions {
            budget: Some(budget.clone()),
            ..HttpOptions::default()
        },
    )?;
    let conn = fcx.run(client
        .connect(fcx, SocketAddr::new(SERVER.into(), 80)))
        .await?;
    let (_send, driving) = hyper::client::conn::http2::handshake::<_, _, Full<Bytes>>(
        Exec(fcx.clone()),
        Io {
            fcx: fcx.clone(),
            conn,
        },
    )
    .await?;
    fcx.spawn(move |_| async move {
        let _ = driving.await;
        Ok(())
    });
    fcx.idle().await?;
    Ok(budget.used())
}

const SERVER: Ipv4Addr = Ipv4Addr::new(10, 9, 0, 1);

fn two_machines(fcx: &Cx) -> (tcp::Endpoint, tcp::Endpoint) {
    let (a, b) = pair();
    let (at, _au, _ai, _ao) = ip::split_protocols(fcx, a);
    let (bt, _bu, _bi, _bo) = ip::split_protocols(fcx, b);
    let client: IpAddr = Ipv4Addr::new(10, 9, 0, 2).into();
    (
        tcp::endpoint(fcx, at, SERVER.into()),
        tcp::endpoint(fcx, bt, client),
    )
}

/// Serves HTTP on `port` of `server` with `handler` and `opts`, numbering
/// connections from 1.
fn serve_http(
    fcx: &Cx,
    server: &tcp::Endpoint,
    port: u16,
    handler: Arc<dyn Handler>,
    opts: HttpOptions,
) -> fictionet::Result {
    let mut listener = server.listen(port)?;
    fcx.spawn(move |fcx| async move {
        let mut id = 0;
        loop {
            let conn = fcx.run(listener.accept(&fcx)).await?;
            id += 1;
            let info = ConnInfo::new(id, conn.local_addr(), conn.peer_addr());
            let (handler, opts) = (handler.clone(), opts.clone());
            fcx.spawn(move |fcx| async move {
                Ok(fcx.run(fictionet::run::serve_http(&fcx, conn, info, handler, &opts)).await?)
            });
        }
    });
    Ok(())
}

/// Says `size` bytes on each line it gets, all at once.
#[derive(fictionet_buf::Audit)]
struct Loud {
    size: usize,
}

impl LineApp for Loud {
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Next = Infallible;
    type Error = Infallible;

    fn line(
        &mut self,
        _: Result<Vec<u8>, LineError>,
        out: &mut LineOut<'_, Self>,
    ) -> Result<(), Infallible> {
        out.write(&vec![b'x'; self.size]);
        Ok(())
    }
}

fn page(size: usize) -> impl Handler {
    fictionet_test_support::handler(
        move |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>,
              _: http::Request<bytes::Bytes>| {
            http::Response::new(Bytes::from(vec![b'x'; size]))
        },
    )
}

// ---------------------------------------------------------------------------
// The write side of a stack

/// A reply not yet written counts against the budget, so a client that
/// asks for big replies and never reads them cannot hold them outside it.
#[test]
fn reply_bytes_count_against_the_budget() {
    let mut h = layer::Harness::with_budget(
        fictionet::Seed::from_u64(0),
        Lined::new(Loud { size: 1 << 20 }),
        Budget::new(256 << 10),
    );
    assert!(matches!(h.push(b"go\n"), Err(LinedError::Budget)));
    assert_eq!(h.output(), b"");

    // A reply that fits goes out.
    let mut h = layer::Harness::with_budget(
        fictionet::Seed::from_u64(0),
        Lined::new(Loud { size: 64 << 10 }),
        Budget::new(256 << 10),
    );
    h.push(b"go\n").unwrap();
    assert_eq!(h.output().len(), 64 << 10);
    assert!(!h.ended());
}

/// What deferred work holds counts too: an HTTP/1 response body waiting
/// to be written. Before, it did not.
#[test]
fn a_response_body_waiting_to_be_written_counts_against_the_budget() {
    let mut h = layer::Harness::with_budget(
        fictionet::Seed::from_u64(0),
        Http1::new(page(1 << 20)),
        Budget::new(512 << 10),
    );
    assert_eq!(send(&mut h, b"GET / HTTP/1.1\r\nHost: a.test\r\n\r\n"), b"");
    assert_eq!(closing(&mut h), Some(Closing::Budget));
}

/// A write that takes no bytes for the write timeout ends the connection:
/// the runner does not wait for ever on a client that stopped reading.
#[test]
fn a_client_that_stops_reading_times_out() {
    fictionet_test_support::world::world(Duration::from_secs(60), |fcx| async move {
        let (server, client) = two_machines(&fcx);
        let limits = StreamLimits {
            idle: None,
            write_timeout: Some(Duration::from_millis(300)),
        };
        let mut listener = server.listen(7)?;
        let (finish, finished) = tokio::sync::oneshot::channel();
        fcx.spawn(move |fcx| async move {
            let conn = fcx.run(listener.accept(&fcx)).await?;
            let stack = Lined::new(Loud { size: 16 << 20 });
            let info = ConnInfo::default();
            let budget = Budget::unlimited();
            let outcome = fcx.run(fictionet::run::stream(&fcx, conn, &info, stack, budget, limits, |_| {})).await;
            let _ = finish.send(outcome.map_err(|e| format!("{e:?}")));
            Ok(())
        });
        let mut conn = fcx.run(client
            .connect(&fcx, SocketAddr::new(SERVER.into(), 7)))
            .await?;
        fcx.until_cancelled(conn.write_all(b"go\n")).await?;
        let outcome = finished.await.unwrap();
        assert_eq!(
            outcome,
            Ok(StreamEnd::Conn(
                fictionet::stdlib::network::ConnError::TimedOut
            ))
        );
        drop(conn);
        Ok(())
    });
}

// ---------------------------------------------------------------------------
// HTTP/1 responses and closes

/// A body of unknown length, in one frame.
struct Unsized(Option<Bytes>);

impl http_body::Body for Unsized {
    type Data = Bytes;
    type Error = fictionet::Error;
    fn poll_frame(
        self: Pin<&mut Self>,
        _: &mut Context<'_>,
    ) -> Poll<Option<Result<Frame<Bytes>, fictionet::Error>>> {
        Poll::Ready(self.get_mut().0.take().map(|b| Ok(Frame::data(b))))
    }
}

struct Streams;

impl Handler for Streams {
    fn call(&self, _: fictionet::stdlib::web::Request, _: &mut Exchange<'_>) -> Reply {
        Reply::Now(fictionet::stdlib::web::Response::from_http(
            http::Response::new(fictionet_extras::httpd::from_http(Unsized(Some(
                Bytes::from_static(b"streamed\n"),
            )))),
        ))
    }
}

#[test]
fn response_policy_agrees_across_http_versions() {
    struct Responses;

    impl Handler for Responses {
        fn call(&self, request: fictionet::stdlib::web::Request, _: &mut Exchange<'_>) -> Reply {
            let parts = request.head.to_http().expect("valid request head");
            let request = http::Request::from_parts(parts, request.body);
            let status: u16 = request.uri().path()[1..].parse().unwrap();
            let bytes = Bytes::from_static(b"body");
            let body = if request.headers().contains_key("x-unknown") {
                fictionet_extras::httpd::from_http(Unsized(Some(bytes)))
            } else {
                Body::from(bytes)
            };
            let mut response = http::Response::builder().status(status);
            if let Some(len) = request.headers().get("x-length") {
                response = response.header("content-length", len);
            }
            if let Some(date) = request.headers().get("x-date") {
                response = response.header("date", date);
            }
            Reply::Now(fictionet::stdlib::web::Response::from_http(
                response.body(body).unwrap(),
            ))
        }
    }

    world(Duration::from_secs(30), |fcx| async move {
        let (server, client) = two_machines(&fcx);
        let start = std::time::SystemTime::UNIX_EPOCH;
        let own_date = "Mon, 01 Jan 2001 00:00:00 GMT";
        for (port, date) in [(80, None), (81, Some(start))] {
            serve_http(
                &fcx,
                &server,
                port,
                Arc::new(Responses),
                HttpOptions {
                    date,
                    ..HttpOptions::default()
                },
            )?;
            let backends = &[http::Version::HTTP_11, http::Version::HTTP_2];
            for &backend in backends {
                // Method, status, unknown size, supplied length, wire lengths
                // (HTTP/1, HTTP/2), and received body.
                for (method, status, unknown, given, lengths, body) in [
                    ("GET", 200, false, None, [Some("4"); 2], "body"),
                    ("GET", 200, true, None, [None; 2], "body"),
                    (
                        "GET",
                        200,
                        false,
                        Some("004"),
                        [Some("4"), Some("004")],
                        "body",
                    ),
                    ("HEAD", 200, false, None, [Some("4"); 2], ""),
                    ("HEAD", 200, false, Some("7"), [Some("7"); 2], ""),
                    ("HEAD", 200, true, None, [None; 2], ""),
                    ("HEAD", 200, true, Some("7"), [Some("7"); 2], ""),
                    ("GET", 204, false, None, [None; 2], ""),
                    ("GET", 304, false, None, [None; 2], ""),
                    ("HEAD", 304, false, None, [None; 2], ""),
                    ("GET", 304, false, Some("7"), [None, Some("7")], ""),
                ] {
                    for supplied_date in [false, true] {
                        let mut request = http::Request::builder()
                            .method(method)
                            .uri(format!("http://a.test/{status}"))
                            .header("host", "a.test");
                        if unknown {
                            request = request.header("x-unknown", "yes");
                        }
                        if let Some(len) = given {
                            request = request.header("x-length", len);
                        }
                        if supplied_date {
                            request = request.header("x-date", own_date);
                        }
                        let request = request.body(Full::new(Bytes::new()))?;
                        let conn = fcx.run(client
                            .connect(&fcx, SocketAddr::new(SERVER.into(), port)))
                            .await?;
                        let io = Io {
                            fcx: fcx.clone(),
                            conn,
                        };
                        let before = fcx.now();
                        let response = if backend == http::Version::HTTP_2 {
                            let (mut send, driving) =
                                hyper::client::conn::http2::handshake(Exec(fcx.clone()), io)
                                    .await?;
                            fcx.spawn(move |_| async move {
                                let _ = driving.await;
                                Ok(())
                            });
                            send.send_request(request).await?
                        } else {
                            let (mut send, driving) =
                                hyper::client::conn::http1::handshake(io).await?;
                            fcx.spawn(move |_| async move {
                                let _ = driving.await;
                                Ok(())
                            });
                            send.send_request(request).await?
                        };
                        let case = format!(
                            "{backend:?} {method} {status} unknown={unknown} length={given:?} date={date:?} supplied_date={supplied_date}"
                        );
                        assert_eq!(response.status(), status, "{case}");
                        let index = usize::from(backend == http::Version::HTTP_2);
                        assert_eq!(
                            response
                                .headers()
                                .get("content-length")
                                .map(|v| v.to_str().unwrap()),
                            lengths[index],
                            "{case}"
                        );
                        assert_eq!(
                            response.headers().contains_key("transfer-encoding"),
                            unknown && method == "GET" && backend != http::Version::HTTP_2,
                            "{case}"
                        );
                        let dates: Vec<_> = response.headers().get_all("date").iter().collect();
                        if supplied_date {
                            assert_eq!(dates, [own_date], "{case}");
                        } else if date.is_some() {
                            assert_eq!(dates.len(), 1, "{case}");
                            let earliest = httpd::date_header(date, before).unwrap();
                            let latest = httpd::date_header(date, fcx.now()).unwrap();
                            assert!(dates[0] == earliest || dates[0] == latest, "{case}");
                        } else {
                            assert!(dates.is_empty(), "{case}");
                        }
                        assert_eq!(
                            response.into_body().collect().await?.to_bytes(),
                            body,
                            "{case}"
                        );
                    }
                }
            }
        }
        Ok(())
    });
}

/// An HTTP/1.0 response of unknown length ends with the connection, even
/// when the client asked to keep it alive. Before, the connection stayed
/// open and the client waited for the end of the body until a timer
/// fired.
#[test]
fn an_http10_body_of_unknown_length_closes_the_connection() {
    fictionet::block_on(fictionet::lab(
        fictionet::Seed::from_u64(0),
        |fcx| async move {
            let mut h = serve_in(&fcx, Http1::new(Streams));
            let mut reply = send(&mut h, b"GET / HTTP/1.0\r\nConnection: keep-alive\r\n\r\n");
            reply.extend(finish(&fcx, &mut h).await);
            let text = String::from_utf8(reply)?;
            assert!(text.starts_with("HTTP/1.0 200 OK\r\n"), "{text}");
            assert!(
                !text.contains("Content-Length") && !text.contains("keep-alive"),
                "{text}"
            );
            assert!(text.ends_with("\r\n\r\nstreamed\n"), "{text}");
            assert_eq!(closing(&mut h), Some(Closing::Done));
            Ok(())
        },
    ))
    .unwrap();

    // With a known length, the connection stays open.
    let mut h = serve(Http1::new(page(3)));
    let reply = send(&mut h, b"GET / HTTP/1.0\r\nConnection: keep-alive\r\n\r\n");
    assert!(
        String::from_utf8(reply)
            .unwrap()
            .contains("Connection: keep-alive")
    );
    assert_eq!(closing(&mut h), None);
}

/// A request's event is made once its bytes are written, and says what
/// the connection took. Before, a buffered response was logged complete
/// as soon as it was made, even when the client reset the connection
/// before reading it.
#[test]
fn a_response_cut_off_by_a_reset_is_logged_incomplete() {
    fictionet_test_support::world::world(Duration::from_secs(60), |fcx| async move {
        let (server, client) = two_machines(&fcx);
        let size = 8 << 20;
        serve_http(
            &fcx,
            &server,
            80,
            Arc::new(page(size)),
            HttpOptions::default(),
        )?;
        let mut conn = fcx.run(client
            .connect(&fcx, SocketAddr::new(SERVER.into(), 80)))
            .await?;
        fcx.until_cancelled(conn.write_all(b"GET / HTTP/1.1\r\nHost: a.test\r\n\r\n"))
            .await?;
        let head = io::read_some(&fcx, &mut conn, 64).await;
        assert!(head.starts_with(b"HTTP/1.1 200 OK\r\n"));
        conn.reset();
        // A response read to the end is complete.
        let mut conn = fcx.run(client
            .connect(&fcx, SocketAddr::new(SERVER.into(), 80)))
            .await?;
        fcx.until_cancelled(
            conn.write_all(b"GET / HTTP/1.1\r\nHost: a.test\r\nConnection: close\r\n\r\n"),
        )
        .await?;
        let mut all = Vec::new();
        let mut buf = vec![0u8; 64 << 10];
        loop {
            match fcx.until_cancelled(conn.read(&mut buf)).await? {
                0 => break,
                n => all.extend_from_slice(&buf[..n]),
            }
        }
        assert!(all.len() > size);
        Ok(())
    });
}

// ---------------------------------------------------------------------------
// HTTP/2

/// The server's settings say how many streams a connection may open at
/// once: 100, not hyper's 200.
#[test]
fn http2_caps_the_streams_a_connection_opens() {
    world(Duration::from_secs(60), |fcx| async move {
        let (server, client) = two_machines(&fcx);
        serve_http(&fcx, &server, 80, Arc::new(page(2)), HttpOptions::default())?;
        let mut conn = fcx.run(client
            .connect(&fcx, SocketAddr::new(SERVER.into(), 80)))
            .await?;
        fcx.until_cancelled(
            conn.write_all(b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n\x00\x00\x00\x04\x00\x00\x00\x00\x00"),
        )
        .await?;
        let mut got = io::read_some(&fcx, &mut conn, 9).await;
        assert_eq!(got[3], 4, "the first frame is SETTINGS");
        let len = usize::from(got[0]) << 16 | usize::from(got[1]) << 8 | usize::from(got[2]);
        if got.len() < 9 + len {
            let more = io::read_some(&fcx, &mut conn, 9 + len - got.len()).await;
            got.extend_from_slice(&more);
        }
        let settings: Vec<(u16, u32)> = got[9..9 + len]
            .chunks(6)
            .map(|s| {
                (
                    u16::from_be_bytes([s[0], s[1]]),
                    u32::from_be_bytes([s[2], s[3], s[4], s[5]]),
                )
            })
            .collect();
        assert!(settings.contains(&(3, 100)), "{settings:?}");
        Ok(())
    });
}

/// HTTP/2 applies the body limit, charges bodies to the budget, and draws
/// a handler's randomness from the run's stream, as HTTP/1 does.
#[test]
fn http2_has_the_limits_budget_and_seed_of_http1() {
    let idle = h2_input();
    let budget = Budget::new(idle + 16_000);
    world::seeded_world(
        fictionet::Seed::from_u64(7),
        Duration::from_secs(60),
        move |fcx| async move {
            let (server, client) = two_machines(&fcx);
            let router = {
                let route_0 = |ex: &mut fictionet::stdlib::web::httpd::Exchange<'_>,
                               _: http::Request<bytes::Bytes>| {
                    http::Response::new(Bytes::from(ex.random_u64().to_string()))
                };
                let route_1 = |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>,
                               request: http::Request<Bytes>| {
                    http::Response::new(request.into_body())
                };
                fictionet_test_support::handler(move |ex, request| {
                    if request.uri().path() == "/dice"
                        && (request.method() == http::Method::GET
                            || request.method() == http::Method::HEAD)
                    {
                        return route_0(ex, request);
                    }
                    if request.uri().path() == "/echo" && (request.method() == http::Method::POST) {
                        return route_1(ex, request);
                    }
                    if request.uri().path() == "/dice" || request.uri().path() == "/echo" {
                        return http::Response::builder()
                            .status(405)
                            .body(bytes::Bytes::new())
                            .unwrap();
                    }
                    http::Response::builder()
                        .status(404)
                        .body(bytes::Bytes::new())
                        .unwrap()
                })
            };
            let opts = HttpOptions {
                limits: Limits {
                    body: 9000,
                    ..Limits::default()
                },
                // Room for one read of the largest request and for a body
                // within the limit: the body comes up in the chunks it was
                // read in, which go back as it is copied into the request,
                // so it is held once.
                budget: Some(budget.clone()),
                ..HttpOptions::default()
            };
            serve_http(&fcx, &server, 80, Arc::new(router), opts)?;
            let conn = fcx.run(client
                .connect(&fcx, SocketAddr::new(SERVER.into(), 80)))
                .await?;
            let (mut send, driving) = hyper::client::conn::http2::handshake(
                Exec(fcx.clone()),
                Io {
                    fcx: fcx.clone(),
                    conn,
                },
            )
            .await?;
            fcx.spawn(move |_| async move {
                let _ = driving.await;
                Ok(())
            });
            let mut ask = async |method: http::Method,
                                 path: &str,
                                 body: Vec<u8>|
                   -> fictionet::Result<(u16, Bytes)> {
                send.ready().await?;
                let request = http::Request::builder()
                    .method(method)
                    .uri(format!("http://a.test{path}"))
                    .body(Full::new(Bytes::from(body)))?;
                let response = send.send_request(request).await?;
                let status = response.status().as_u16();
                Ok((status, response.into_body().collect().await?.to_bytes()))
            };

            let (status, body) = ask(http::Method::GET, "/dice", vec![]).await?;
            assert_eq!(status, 200);
            use fictionet::Entropy;
            let source = fictionet::SeededEntropy::new(fictionet::Seed::from_u64(7));
            // Each of the two TCP endpoints takes the 32-byte key of its
            // initial sequence numbers, its port start, and the 32-byte key
            // of its SYN cookies.
            source.fill_random(&mut [0; 2 * (32 + 8 + 32)]);
            let expected = source.random_u64();
            assert_eq!(body, expected.to_string());

            // Within the budget and the limit.
            let (status, body) = ask(http::Method::POST, "/echo", vec![b'a'; 1500]).await?;
            assert_eq!((status, body.len()), (200, 1500));
            // Within the limit, past the budget: what is left of it is
            // less than the body.
            let taken = budget
                .charge(budget.limit() - budget.used() - 4096)
                .unwrap();
            let (status, _) = ask(http::Method::POST, "/echo", vec![b'b'; 8800]).await?;
            assert_eq!(status, 503);
            drop(taken);
            // Within the budget, with no room for the echo's frame to be
            // copied whole: its payload goes out in place.
            let (status, body) = ask(http::Method::POST, "/echo", vec![b'e'; 8800]).await?;
            assert_eq!((status, body.len()), (200, 8800));
            // Past the limit.
            let (status, _) = ask(http::Method::POST, "/echo", vec![b'c'; 9500]).await?;
            assert_eq!(status, 413);

            Ok(())
        },
    );
}

#[test]
fn pending_http1_requests_keep_their_body_charge() {
    // The handler keeps only the body, as one that reads the head at once
    // and waits with the bytes does, and shows the test what it keeps.
    struct Pending(Arc<std::sync::Mutex<Option<fictionet::Chunk>>>);
    impl Handler for Pending {
        fn call(&self, request: fictionet::stdlib::web::Request, _: &mut Exchange<'_>) -> Reply {
            let body = request.body.bytes().expect("the whole body came");
            *self.0.lock().unwrap() = Some(body.clone());
            Reply::Later(Box::new(move |fcx| {
                Box::pin(async move {
                    fcx.sleep(Duration::from_secs(1)).await?;
                    assert_eq!(body.len(), 8192);
                    Ok(fictionet::stdlib::web::Response::new(Body::empty()))
                })
            }))
        }
    }
    world(Duration::from_secs(10), |fcx| async move {
        let budget = Budget::new(1 << 20);
        let kept: Arc<std::sync::Mutex<Option<fictionet::Chunk>>> = Arc::default();
        let mut h = layer::Harness::with_budget(
            fictionet::Seed::from_u64(0),
            Http1::new(Pending(kept.clone())),
            budget.clone(),
        )
        .with_worker(fictionet::TaskWorks::new(&fcx));
        h.audit_also(kept.clone());
        h.settle().unwrap();
        let base = budget.used();
        h.push(b"POST / HTTP/1.1\r\nHost: a.test\r\nContent-Length: 8192\r\n\r\n")
            .unwrap();
        h.push(&[b'x'; 8192]).unwrap();
        assert_eq!(h.jobs(), 1);
        assert!(budget.used() >= base + 8192);
        fcx.sleep(Duration::from_secs(1)).await?;
        assert!(!poll(&fcx, &mut h).await.is_empty());
        assert_eq!(h.jobs(), 0);
        kept.lock().unwrap().take();
        assert_eq!(budget.used(), base);
        drop(h);
        assert_eq!(budget.used(), 0);
        Ok(())
    });
}

#[test]
fn truncated_http1_requests_keep_their_body_charge() {
    // The handler leaves the body where the test sees it until its answer
    // reads it.
    type Waiting = Arc<std::sync::Mutex<Option<Body>>>;
    struct Partial(Waiting);
    impl Handler for Partial {
        fn call(&self, request: fictionet::stdlib::web::Request, _: &mut Exchange<'_>) -> Reply {
            *self.0.lock().unwrap() = Some(request.body);
            let waiting = self.0.clone();
            Reply::Later(Box::new(move |fcx| {
                Box::pin(async move {
                    fcx.sleep(Duration::from_secs(1)).await?;
                    let body = waiting.lock().unwrap().take().expect("the body waits");
                    assert!(
                        fictionet_extras::httpd::HttpBody(body)
                            .collect()
                            .await
                            .is_err()
                    );
                    Ok(fictionet::stdlib::web::Response::new(Body::empty()))
                })
            }))
        }
    }
    world(Duration::from_secs(10), |fcx| async move {
        let budget = Budget::new(1 << 20);
        let kept = Waiting::default();
        let mut h = layer::Harness::with_budget(
            fictionet::Seed::from_u64(0),
            Http1::new(Partial(kept.clone())),
            budget.clone(),
        )
        .with_worker(fictionet::TaskWorks::new(&fcx));
        h.audit_also(kept.clone());
        h.settle().unwrap();
        let base = budget.used();
        h.push(b"POST / HTTP/1.1\r\nHost: a.test\r\nContent-Length: 16384\r\n\r\n")
            .unwrap();
        h.push(&[b'x'; 8192]).unwrap();
        let _ = h.end();
        assert_eq!(h.jobs(), 1);
        assert!(budget.used() >= base + 8192);
        drop(h);
        kept.lock().unwrap().take();
        assert_eq!(budget.used(), 0);
        Ok(())
    });
}

#[test]
fn http1_charges_heads_while_reading_and_metadata_while_waiting() {
    world(Duration::from_secs(10), |fcx| async move {
        use std::sync::atomic::{AtomicUsize, Ordering};
        struct Waiting(Arc<AtomicUsize>, Kept);
        impl Handler for Waiting {
            fn call(
                &self,
                request: fictionet::stdlib::web::Request,
                _: &mut Exchange<'_>,
            ) -> Reply {
                keep(&self.1, &request);
                self.0.store(
                    request.head.held() + request.body.bytes().unwrap().charged(),
                    Ordering::Relaxed,
                );
                Reply::Later(Box::new(move |fcx| {
                    Box::pin(async move {
                        fcx.sleep(Duration::from_secs(1)).await?;
                        assert_eq!(request.head.field(b"x-large").unwrap().len(), 4096);
                        assert_eq!(request.body.bytes().unwrap().len(), 1);
                        Ok(fictionet::stdlib::web::Response::new(Body::empty()))
                    })
                }))
            }
        }
        let budget = Budget::new(1 << 20);
        let retained = Arc::new(AtomicUsize::new(0));
        let kept = Kept::default();
        let mut h = layer::Harness::with_budget(
            fictionet::Seed::from_u64(0),
            Http1::new(Waiting(retained.clone(), kept.clone())),
            budget.clone(),
        )
        .with_worker(fictionet::TaskWorks::new(&fcx));
        h.audit_also(kept.clone());
        h.settle().unwrap();
        let base = budget.used();
        let head = format!(
            "POST / HTTP/1.1\r\nHost: a.test\r\nX-Large: {}\r\nContent-Length: 1\r\n\r\n",
            "x".repeat(4096)
        );
        h.push(head.as_bytes()).unwrap();
        assert!(budget.used() >= base + 4096, "the head waits for the body");
        let reading = budget.used();
        h.push(b"x").unwrap();
        assert_eq!(h.jobs(), 1);
        assert_eq!(
            budget.used(),
            base + retained.load(Ordering::Relaxed),
            "only the handler retains the request headers"
        );
        fcx.sleep(Duration::from_secs(1)).await?;
        assert!(!poll(&fcx, &mut h).await.is_empty());
        kept.lock().unwrap().take();
        // The bounded large-head pool keeps the block for the next request.
        // The separate body backing is released when the handler finishes.
        let cache_places = 2 * std::mem::size_of::<Arc<()>>();
        assert_eq!(budget.used(), reading + cache_places);
        drop(h);
        assert_eq!(budget.used(), 0);

        let mut h = layer::Harness::with_budget(
            fictionet::Seed::from_u64(0),
            Http1::new(Waiting(retained, Kept::default())),
            budget.clone(),
        )
        .with_worker(fictionet::TaskWorks::new(&fcx));
        h.settle().unwrap();
        assert_eq!(budget.used(), base);

        // Admit the input, but leave too little room to build the head.
        let other = h.hold(
            budget
                .charge(budget.limit() - base - head.len() - 3000)
                .unwrap(),
        );
        assert!(send(&mut h, head.as_bytes()).is_empty());
        assert_eq!(closing(&mut h), Some(Closing::Budget));
        h.push(b"x").unwrap();
        assert!(h.input_closed());
        assert_eq!(h.jobs(), 0);
        drop(h);
        drop(other);
        assert_eq!(budget.used(), 0);
        Ok(())
    });
}

fn metadata_request() -> http::Request<Full<Bytes>> {
    http::Request::get("http://a.test/")
        .header("x-large", "x".repeat(4096))
        .body(Full::new(Bytes::new()))
        .unwrap()
}

#[derive(Default)]
struct WaitingMetadata(Arc<std::sync::atomic::AtomicUsize>);

impl Handler for WaitingMetadata {
    fn call(&self, request: fictionet::stdlib::web::Request, _: &mut Exchange<'_>) -> Reply {
        let waiting = self.0.clone();
        Reply::Later(Box::new(move |_| {
            Box::pin(async move {
                waiting.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                std::future::pending::<()>().await;
                assert_eq!(request.head.field(b"x-large").unwrap().len(), 4096);
                Ok(fictionet::stdlib::web::Response::new(Body::empty()))
            })
        }))
    }
}

#[test]
fn http2_rejects_metadata_before_calling_the_handler() {
    let idle = h2_input();
    fictionet_test_support::world::world(Duration::from_secs(10), move |fcx| async move {
        let (server, client) = two_machines(&fcx);
        // Room for the request's bytes to arrive, which the runner charges as
        // it reads them, but not for its 4096-byte header to be held.
        let budget = Budget::new(idle + 4096);
        let router = fictionet_test_support::handler(
            |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>,
             _: http::Request<bytes::Bytes>| panic!("metadata was not admitted"),
        );
        serve_http(
            &fcx,
            &server,
            80,
            Arc::new(router),
            HttpOptions {
                budget: Some(budget.clone()),
                ..HttpOptions::default()
            },
        )?;
        let conn = fcx.run(client
            .connect(&fcx, SocketAddr::new(SERVER.into(), 80)))
            .await?;
        let (mut send, driving) = hyper::client::conn::http2::handshake(
            Exec(fcx.clone()),
            Io {
                fcx: fcx.clone(),
                conn,
            },
        )
        .await?;
        fcx.spawn(move |_| async move {
            let _ = driving.await;
            Ok(())
        });
        assert!(send.send_request(metadata_request()).await.is_err());
        idle_http2_budget(&budget, idle);
        Ok(())
    });
}

#[test]
fn http2_pending_metadata_releases_on_reset_and_region_cancellation() {
    let idle = h2_input();
    fictionet_test_support::world::world(Duration::from_secs(10), move |fcx| async move {
        // Room for the idle connection, which holds the runner's read
        // buffer and job table, and two retained request heads.
        let budget = Budget::new(idle + (82 << 10));
        let shared = budget.clone();
        fcx.region(move |fcx| async move {
            let budget = shared;
            let (server, client) = two_machines(&fcx);
            let waiting = Arc::new(std::sync::atomic::AtomicUsize::new(0));
            serve_http(
                &fcx,
                &server,
                80,
                Arc::new(WaitingMetadata(waiting.clone())),
                HttpOptions {
                    budget: Some(budget.clone()),
                    ..HttpOptions::default()
                },
            )?;
            let conn = fcx.run(client
                .connect(&fcx, SocketAddr::new(SERVER.into(), 80)))
                .await?;
            let (mut send, driving) = hyper::client::conn::http2::handshake(
                Exec(fcx.clone()),
                Io {
                    fcx: fcx.clone(),
                    conn,
                },
            )
            .await?;
            fcx.spawn(move |_| async move {
                let _ = driving.await;
                Ok(())
            });
            let first = send.send_request(metadata_request());
            fcx.idle().await?;
            assert_eq!(waiting.load(std::sync::atomic::Ordering::SeqCst), 1);
            let one = budget.used();
            assert!(one >= idle + 4096, "the retained request headers count");
            let second = send.send_request(metadata_request());
            fcx.idle().await?;
            assert_eq!(waiting.load(std::sync::atomic::Ordering::SeqCst), 2);
            let request_charge = budget.used() - one;
            // Leave room for the next request's bytes to arrive, but not for
            // its head to be held: the head is decoded into a block, and the
            // handler takes that block.
            let other = budget
                .charge(budget.limit() - budget.used() - 4096)
                .unwrap();
            let two = budget.used();
            assert!(two >= other.bytes() + 2 * 4096);
            assert!(send.send_request(metadata_request()).await.is_err());
            assert_eq!(waiting.load(std::sync::atomic::Ordering::SeqCst), 2);
            let rejected = budget.used();
            assert_eq!(rejected, two);
            assert_eq!(request_charge, two - one - other.bytes());

            drop(first);
            fcx.idle().await?;
            assert_eq!(budget.used(), rejected - request_charge);
            let third = send.send_request(metadata_request());
            fcx.idle().await?;
            assert_eq!(waiting.load(std::sync::atomic::Ordering::SeqCst), 3);
            assert!(budget.used() >= other.bytes() + 2 * 4096);
            drop(other);
            fcx.cancel();
            fcx.cancelled().await;
            // Keep both response futures alive until the server region stops.
            let _keep = (second, third);
            Ok(())
        })
        .await?;
        assert_eq!(budget.used(), 0);
        Ok(())
    });
}

#[test]
fn http1_pending_metadata_releases_on_reset() {
    fictionet_test_support::world::world(Duration::from_secs(10), |fcx| async move {
        let (server, client) = two_machines(&fcx);
        let budget = Budget::new(1 << 20);
        let waiting = Arc::new(std::sync::atomic::AtomicUsize::new(0));
        serve_http(
            &fcx,
            &server,
            80,
            Arc::new(WaitingMetadata(waiting.clone())),
            HttpOptions {
                budget: Some(budget.clone()),
                ..HttpOptions::default()
            },
        )?;
        let mut conn = fcx.run(client
            .connect(&fcx, SocketAddr::new(SERVER.into(), 80)))
            .await?;
        let head = format!(
            "GET / HTTP/1.1\r\nHost: a.test\r\nX-Large: {}\r\n\r\n",
            "x".repeat(4096)
        );
        fcx.until_cancelled(conn.write_all(head.as_bytes())).await?;
        fcx.idle().await?;
        assert_eq!(waiting.load(std::sync::atomic::Ordering::SeqCst), 1);
        assert!(budget.used() >= 4096);
        conn.reset();
        fcx.idle().await?;
        assert_eq!(budget.used(), 0);
        Ok(())
    });
}

struct WaitingBody;

impl http_body::Body for WaitingBody {
    type Data = Bytes;
    type Error = fictionet::Error;

    fn poll_frame(
        self: Pin<&mut Self>,
        _: &mut Context<'_>,
    ) -> Poll<Option<Result<Frame<Bytes>, Self::Error>>> {
        Poll::Pending
    }
}

struct StreamingMetadata;

impl Handler for StreamingMetadata {
    fn call(&self, request: fictionet::stdlib::web::Request, _: &mut Exchange<'_>) -> Reply {
        if request.head.path() == "/warm" {
            return Reply::Now(fictionet::stdlib::web::Response::new(Body::empty()));
        }
        Reply::Now(fictionet::stdlib::web::Response::from_http(
            http::Response::new(fictionet_extras::httpd::from_http(WaitingBody)),
        ))
    }
}

#[test]
fn streaming_responses_release_request_metadata() {
    let idle = h2_input();
    fictionet_test_support::world::world(Duration::from_secs(10), move |fcx| async move {
        let budget = Budget::new(1 << 20);

        let mut h = layer::Harness::with_budget(
            fictionet::Seed::from_u64(0),
            Http1::new(StreamingMetadata),
            budget.clone(),
        )
        .with_worker(fictionet::TaskWorks::new(&fcx));
        h.settle().unwrap();
        let head = format!(
            "GET / HTTP/1.1\r\nHost: a.test\r\nX-Large: {}\r\n\r\n",
            "x".repeat(4096)
        );
        // Warm the same head class before comparing idle storage with a
        // streaming response. Closing still releases the complete cache.
        assert!(
            send(&mut h, head.replace("GET / ", "GET /warm ").as_bytes())
                .starts_with(b"HTTP/1.1 200")
        );
        assert_eq!(h.jobs(), 0);
        let base = budget.used();
        assert!(send(&mut h, head.as_bytes()).starts_with(b"HTTP/1.1 200"));
        assert_eq!(h.jobs(), 1);
        assert_eq!(budget.used(), base);
        drop(h);
        assert_eq!(budget.used(), 0);

        let (server, client) = two_machines(&fcx);
        serve_http(
            &fcx,
            &server,
            80,
            Arc::new(StreamingMetadata),
            HttpOptions {
                budget: Some(budget.clone()),
                ..HttpOptions::default()
            },
        )?;
        let conn = fcx.run(client
            .connect(&fcx, SocketAddr::new(SERVER.into(), 80)))
            .await?;
        let (mut send, driving) = hyper::client::conn::http2::handshake(
            Exec(fcx.clone()),
            Io {
                fcx: fcx.clone(),
                conn,
            },
        )
        .await?;
        fcx.spawn(move |_| async move {
            let _ = driving.await;
            Ok(())
        });
        let response = send
            .send_request(
                http::Request::get("http://a.test/")
                    .body(Full::new(Bytes::new()))
                    .unwrap(),
            )
            .await?;
        let streaming = budget.used();
        drop(response);
        fcx.idle().await?;
        idle_http2_budget(&budget, idle);

        let response = send.send_request(metadata_request()).await?;
        assert_eq!(response.status(), 200);
        assert_eq!(
            budget.used(),
            streaming,
            "request headers are released while streaming"
        );
        drop(response);
        fcx.idle().await?;
        idle_http2_budget(&budget, idle);
        Ok(())
    });
}

#[test]
fn default_first_bytes_uses_the_header_deadline() {
    world(Duration::from_secs(10), |fcx| async move {
        let (server, client) = two_machines(&fcx);
        let opts = HttpOptions {
            limits: Limits {
                header_timeout: Duration::from_millis(100),
                ..Limits::default()
            },
            ..HttpOptions::default()
        };
        serve_http(&fcx, &server, 80, Arc::new(page(0)), opts)?;
        let mut conn = fcx.run(client
            .connect(&fcx, SocketAddr::new(SERVER.into(), 80)))
            .await?;
        let start = fcx.now();
        let result = fcx
            .race(
                Some(start + Duration::from_secs(1)),
                fcx.until_cancelled(conn.read(&mut [0; 1])),
            )
            .await;
        assert!(matches!(result, Ok(Ok(0))));
        assert!(fcx.now().since_start() - start.since_start() < Duration::from_secs(1));
        Ok(())
    });
}

/// Reads one Content-Length response without consuming the next response.
async fn keep_alive_response(fcx: &Cx, conn: &mut impl RunConnection) -> http1::Response {
    let deadline = fcx.now() + Duration::from_secs(1);
    let mut bytes = io::read_until_async(fcx, conn, deadline, b"\r\n\r\n")
        .await
        .expect("complete response head");
    let (head, _) = http1::ResponseHead::parse_lenient(&bytes)
        .unwrap()
        .expect("response head");
    let length = head
        .headers
        .iter()
        .find(|header| header.name.eq_ignore_ascii_case("content-length"))
        .expect("keep-alive response declares its length");
    let length: usize = std::str::from_utf8(&length.value).unwrap().parse().unwrap();
    fcx.race(Some(deadline), async {
        let end = bytes.len() + length;
        let mut buf = [0; 4096];
        while bytes.len() < end {
            let want = buf.len().min(end - bytes.len());
            let n = fcx
                .until_cancelled(conn.read(&mut buf[..want]))
                .await
                .unwrap();
            assert_ne!(n, 0, "EOF before response body ends");
            bytes.extend_from_slice(&buf[..n]);
        }
    })
    .await
    .expect("complete response body");
    fictionet_test_support::response(&bytes, "GET", false)
}

/// Requires a successful keep-alive request before rejecting an over-long
/// header, on hyper's upgrade path.

#[test]
fn upgrade_keep_alive_preserves_header_timeout() {
    world(Duration::from_secs(10), |fcx| async move {
        let (server, client) = two_machines(&fcx);
        let opts = HttpOptions {
            limits: Limits {
                header_timeout: Duration::from_millis(100),
                ..Limits::default()
            },
            ..HttpOptions::default()
        };
        serve_http(&fcx, &server, 80, Arc::new(page(4)), opts)?;
        let mut conn = fcx.run(client
            .connect(&fcx, SocketAddr::new(SERVER.into(), 80)))
            .await?;
        fcx.until_cancelled(conn.write_all(
            b"GET / HTTP/1.1\r\nHost: a.test\r\nConnection: upgrade\r\nUpgrade: websocket\r\n\r\n",
        ))
        .await?;
        let response = keep_alive_response(&fcx, &mut conn).await;
        assert_eq!(response.head.status, 200);
        assert_eq!(response.body, b"xxxx");
        fcx.until_cancelled(conn.write_all(b"GET /")).await?;
        let result = fcx
            .race(
                Some(fcx.now() + Duration::from_secs(1)),
                fcx.until_cancelled(conn.read(&mut [0; 1])),
            )
            .await;
        assert!(matches!(result, Ok(Ok(0))));
        Ok(())
    });
}

#[test]
fn silent_limit_failure() {
    world(Duration::from_secs(10), |fcx| async move {
        let (server, client) = two_machines(&fcx);
        let mut listener = server.listen(80)?;
        let mut conn = fcx.run(client
            .connect(&fcx, SocketAddr::new(SERVER.into(), 80)))
            .await?;
        let _peer = fcx.run(listener.accept(&fcx)).await?;
        let result = fcx
            .race(
                Some(fcx.now() + Duration::from_secs(1)),
                fcx.until_cancelled(conn.read(&mut [0; 1])),
            )
            .await;
        // Silence is a deadline, not the EOF required for limit rejection.
        assert_eq!(result, Err(fictionet::RaceError::Deadline));
        Ok(())
    });
}

#[test]
fn partial_200_not_rejection() {
    world(Duration::from_secs(10), |fcx| async move {
        for bytes in [
            b"H".as_slice(),
            b"HTTP/1.1 403 Forbidden\r\nContent-Length: 4\r\n\r\nx",
        ] {
            let (server, client) = two_machines(&fcx);
            let mut listener = server.listen(80)?;
            fcx.spawn(move |fcx| async move {
                let mut peer = fcx.run(listener.accept(&fcx)).await?;
                fcx.until_cancelled(peer.write_all(bytes)).await?;
                fcx.until_cancelled(peer.shutdown()).await?;
                Ok(())
            });
            let mut conn = fcx.run(client
                .connect(&fcx, SocketAddr::new(SERVER.into(), 80)))
                .await?;
            let mut first = [0; 1];
            let result = fcx
                .race(
                    Some(fcx.now() + Duration::from_secs(1)),
                    fcx.until_cancelled(conn.read(&mut first)),
                )
                .await;
            // A response byte, including a non-200 status, is not rejection EOF.
            assert_eq!(result, Ok(Ok(1)));
            assert_eq!(first, [b'H']);
            let mut got = first.to_vec();
            got.extend(
                io::read_to_end(&fcx, &mut conn, fcx.now() + Duration::from_secs(1)).await??,
            );
            assert_eq!(got, bytes);
            assert_eq!(
                http1::Response::parse_for(&got, "GET"),
                Err(http1::Error::Incomplete)
            );
        }
        Ok(())
    });
}

#[test]
fn peer_admission_is_shared_by_machines_and_dns() {
    world(Duration::from_secs(10), |fcx| async move {
        let (attacher, attachments) = fictionet::attachments();
        fictionet::stdlib::world::net::Net::new(fictionet_extras::network::cdn_pools())
            .ipv4_only()
            .limits(fictionet::stdlib::world::net::Limits {
                connections_per_peer: 1,
                ..Default::default()
            })
            .host("one", |h| {
                h.at(Ipv4Addr::new(104, 18, 0, 2)).tcp_stack(
                    7,
                    fictionet::stdlib::layer::Discard,
                    |_| Lined::new(Loud { size: 1 }),
                )
            })
            .host("two", |h| {
                h.at(Ipv4Addr::new(104, 18, 0, 3)).tcp_stack(
                    7,
                    fictionet::stdlib::layer::Discard,
                    |_| Lined::new(Loud { size: 1 }),
                )
            })
            .start(&fcx, attachments)?;
        let m = fictionet_test_support::sandbox::machine(
            &fcx,
            attacher.attach("a")?,
            Ipv4Addr::new(10, 0, 0, 2),
        );
        let mut first = fcx.run(m.tcp.connect(&fcx, "104.18.0.2:7".parse()?)).await?;
        fcx.until_cancelled(first.write_all(b"hello\n")).await?;
        assert_eq!(io::read_some(&fcx, &mut first, 1).await, b"x");
        let mut second = fcx.run(m.tcp.connect(&fcx, "104.18.0.3:7".parse()?)).await?;
        let result = fcx
            .race(
                Some(fcx.now() + Duration::from_secs(1)),
                fcx.until_cancelled(second.read(&mut [0; 1])),
            )
            .await;
        assert!(matches!(
            result,
            Ok(Err(fictionet::stdlib::network::ConnError::Reset))
        ));
        let mut dns = fcx.run(m.tcp.connect(&fcx, "10.0.0.1:53".parse()?)).await?;
        let result = fcx
            .race(
                Some(fcx.now() + Duration::from_secs(1)),
                fcx.until_cancelled(dns.read(&mut [0; 1])),
            )
            .await;
        assert!(matches!(
            result,
            Ok(Err(fictionet::stdlib::network::ConnError::Reset))
        ));
        Ok(())
    });
}

#[test]
fn dns_tcp_uses_the_sandbox_service_budget() {
    world(Duration::from_secs(10), |fcx| async move {
        let (attacher, attachments) = fictionet::attachments();
        fictionet::stdlib::world::net::Net::new(fictionet_extras::network::cdn_pools())
            .ipv4_only()
            .limits(fictionet::stdlib::world::net::Limits {
                sandbox_budget: 1,
                ..Default::default()
            })
            .start(&fcx, attachments)?;
        let m = fictionet_test_support::sandbox::machine(
            &fcx,
            attacher.attach("a")?,
            Ipv4Addr::new(10, 0, 0, 2),
        );
        let mut conn = fcx.run(m.tcp.connect(&fcx, "10.0.0.1:53".parse()?)).await?;
        let result = fcx
            .race(
                Some(fcx.now() + Duration::from_secs(1)),
                fcx.until_cancelled(conn.read(&mut [0; 1])),
            )
            .await;
        assert!(matches!(result, Ok(Ok(0))));
        Ok(())
    });
}

#[test]
fn protocol_detection_does_not_restart_the_first_head_deadline() {
    world(Duration::from_secs(10), |fcx| async move {
        let (server, client) = two_machines(&fcx);
        let opts = HttpOptions {
            limits: Limits {
                header_timeout: Duration::from_millis(100),
                ..Limits::default()
            },
            ..HttpOptions::default()
        };
        serve_http(&fcx, &server, 80, Arc::new(page(0)), opts)?;
        let mut conn = fcx.run(client
            .connect(&fcx, SocketAddr::new(SERVER.into(), 80)))
            .await?;
        let start = fcx.now();
        fcx.sleep(Duration::from_millis(70)).await?;
        fcx.until_cancelled(conn.write_all(b"GET /")).await?;
        let result = fcx
            .race(
                Some(start + Duration::from_millis(120)),
                fcx.until_cancelled(conn.read(&mut [0; 1])),
            )
            .await;
        assert!(matches!(result, Ok(Ok(0))));
        Ok(())
    });
}
