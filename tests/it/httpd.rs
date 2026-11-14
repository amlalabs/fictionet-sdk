use std::pin::Pin;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll};
use std::time::Duration;

use bytes::Bytes;
use fictionet::stdlib::codec::Fail;
use fictionet::stdlib::layer::Harness;
use fictionet::stdlib::network::ConnInfo;
use fictionet::stdlib::protocols::http1::{RejectedRequest, RequestError};
use fictionet::stdlib::web::httpd::{self, Closing, Http1, Http1Report};

use fictionet_test_support::world;
use world::world;

// ---------------------------------------------------------------------------
// HTTP/1 as a layer

#[test]
fn sharing_charged_bytes_keeps_only_nonempty_storage() {
    use crate::common::alloc::allocations;
    use fictionet::stdlib::layer::{Budget, ChargedBytes};
    let budget = Budget::unlimited();
    for capacity in [0, 1, 1024] {
        let buffer = ChargedBytes::with_capacity(&budget, capacity).unwrap();
        let (_, model) = allocations(Bytes::new);
        let (bytes, actual) = allocations(|| Bytes::from(buffer));
        assert!(bytes.is_empty());
        assert!(
            actual <= model,
            "empty storage needs no shared owner: {actual} > {model}"
        );
        assert_eq!(budget.used(), 0);
    }
    let buffer = ChargedBytes::copy_of(&budget, b"retained").unwrap();
    let bytes = Bytes::from(buffer);
    let retained = bytes.clone();
    drop(bytes);
    assert!(budget.used() >= retained.len());
    assert_eq!(&retained[..], b"retained");
    drop(retained);
    assert_eq!(budget.used(), 0);
}

pub(crate) type H = Harness<Http1>;

/// Serves with `http1`, with no world: for handlers that answer at once.
pub(crate) fn serve(http1: Http1) -> H {
    Harness::new(fictionet::Seed::from_u64(0), http1)
}

/// Serves with `http1`, its work done as tasks of the run of `fcx`.
pub(crate) fn serve_in(fcx: &fictionet::Cx, http1: Http1) -> H {
    Harness::new(fictionet::Seed::from_u64(0), http1).with_worker(fictionet::TaskWorks::new(fcx))
}

/// Lets the run move until the work the harness holds is done, and gives
/// what the client got meanwhile.
pub(crate) async fn finish(fcx: &fictionet::Cx, h: &mut H) -> Vec<u8> {
    let before = h.output().len();
    while h.jobs() > 0 {
        fcx.idle().await.unwrap();
        h.settle().unwrap();
    }
    h.output()[before..].to_vec()
}

/// What the client gets after sending `bytes`.
pub(crate) fn send(h: &mut H, bytes: &[u8]) -> Vec<u8> {
    let before = h.output().len();
    h.push(bytes).unwrap();
    h.output()[before..].to_vec()
}

/// What the client gets once the run has moved and the harness has
/// collected the work that finished.
pub(crate) async fn poll(fcx: &fictionet::Cx, h: &mut H) -> Vec<u8> {
    let before = h.output().len();
    fcx.idle().await.unwrap();
    h.settle().unwrap();
    h.output()[before..].to_vec()
}

/// What the client gets while `d` passes.
fn advance(h: &mut H, d: Duration) -> Vec<u8> {
    let before = h.output().len();
    h.advance(d).unwrap();
    h.output()[before..].to_vec()
}

/// Why the connection closed, if it has.
pub(crate) fn closing(h: &mut H) -> Option<Closing> {
    h.driver()
        .observations()
        .iter()
        .find_map(|report| match report {
            Http1Report::Closing(closing) => Some(*closing),
            _ => None,
        })
}

/// Whether the request bytes failed to decode.
fn failed(h: &mut H) -> bool {
    h.driver()
        .observations()
        .iter()
        .any(|report| matches!(report, Http1Report::Failed(_)))
}

/// The request head the decoder refused, if it refused one.
fn rejected(h: &mut H) -> Option<RejectedRequest> {
    h.driver()
        .observations()
        .iter()
        .find_map(|report| match report {
            Http1Report::Failed(Fail::Protocol(RequestError::Rejected(rejected))) => {
                Some((**rejected).clone())
            }
            _ => None,
        })
}

fn http_text(h: &H) -> String {
    String::from_utf8_lossy(h.output()).into_owned()
}
struct StreamPieces(std::vec::IntoIter<&'static [u8]>);

impl http_body::Body for StreamPieces {
    type Data = Bytes;
    type Error = std::convert::Infallible;

    fn poll_frame(
        mut self: Pin<&mut Self>,
        _cx: &mut Context<'_>,
    ) -> Poll<Option<Result<http_body::Frame<Bytes>, std::convert::Infallible>>> {
        Poll::Ready(
            self.0
                .next()
                .map(|data| Ok(http_body::Frame::data(Bytes::from_static(data)))),
        )
    }
}

struct StreamHandler;

impl httpd::Handler for StreamHandler {
    fn call(
        &self,
        request: fictionet::stdlib::web::Request,
        _ex: &mut httpd::Exchange<'_>,
    ) -> httpd::Reply {
        let parts = request.head.to_http().expect("valid request head");
        let request = http::Request::from_parts(parts, request.body);
        let pieces: Vec<&'static [u8]> = match request.uri().path() {
            "/empty" => vec![],
            "/empty-frame" => vec![b"hello", b"", b" world"],
            _ => vec![b"hello", b" world"],
        };
        httpd::Reply::Now(fictionet::stdlib::web::Response::from_http(
            http::Response::new(fictionet_extras::httpd::from_http(StreamPieces(
                pieces.into_iter(),
            ))),
        ))
    }
}

#[test]
fn http1_streams_chunks_once_and_keeps_alive() {
    let answer = "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n6\r\n world\r\n0\r\n\r\n";
    fictionet::block_on(fictionet::lab(
        fictionet::Seed::from_u64(0),
        |fcx| async move {
            for path in ["/", "/empty-frame", "/empty"] {
                let expected = if path == "/empty" {
                    "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n"
                } else {
                    answer
                };

                let mut h = serve_in(&fcx, Http1::new(StreamHandler));
                let request = format!("GET {path} HTTP/1.1\r\nHost: a.test\r\n\r\n");
                h.push(request.as_bytes())?;
                finish(&fcx, &mut h).await;
                assert_eq!(http_text(&h), expected);
                assert!(!h.ended());
                h.push(request.as_bytes())?;
                finish(&fcx, &mut h).await;
                assert_eq!(http_text(&h), expected.repeat(2));
                assert!(!h.ended());
            }
            Ok(())
        },
    ))
    .unwrap();
}

#[test]
fn http1_answers_routes_head_errors_and_keep_alive() {
    let router = {
        let route_0 = |ex: &mut fictionet::stdlib::web::httpd::Exchange<'_>,
                       _: http::Request<bytes::Bytes>| {
            assert_eq!(ex.conn().id, Some(1));
            http::Response::new(Bytes::from("hi\n"))
        };
        let route_1 = |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>,
                       r: http::Request<Bytes>| {
            http::Response::new(r.into_body())
        };
        let route_2 = |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>,
                       r: http::Request<bytes::Bytes>| {
            http::Response::new(Bytes::from(r.uri().path().to_owned()))
        };
        fictionet_test_support::handler(move |ex, request| {
            if request.uri().path() == "/hi"
                && (request.method() == http::Method::GET || request.method() == http::Method::HEAD)
            {
                return route_0(ex, request);
            }
            if request.uri().path() == "/echo" && (request.method() == http::Method::POST) {
                return route_1(ex, request);
            }
            if (request.uri().path() == "/files" || request.uri().path().starts_with("/files/"))
                && (request.method() == http::Method::GET || request.method() == http::Method::HEAD)
            {
                return route_2(ex, request);
            }
            if request.uri().path() == "/hi"
                || request.uri().path() == "/echo"
                || (request.uri().path() == "/files" || request.uri().path().starts_with("/files/"))
            {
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

    let conn = ConnInfo {
        id: Some(1),
        ..ConnInfo::default()
    };
    let mut h = serve(Http1::new(router).conn(conn));
    // Two pipelined requests, then HEAD, then an unknown path and method.
    h.push(b"GET /hi HTTP/1.1\r\nHost: a.test\r\n\r\nPOST /echo HTTP/1.1\r\nHost: a.test\r\nContent-Length: 4\r\n\r\nping").unwrap();
    h.push(b"HEAD /hi HTTP/1.1\r\nHost: a.test\r\n\r\n")
        .unwrap();
    h.push(b"GET /files/a/b HTTP/1.1\r\nHost: a.test\r\n\r\n")
        .unwrap();
    h.push(
        b"GET /nope HTTP/1.1\r\nHost: a.test\r\n\r\nDELETE /hi HTTP/1.1\r\nHost: a.test\r\n\r\n",
    )
    .unwrap();
    let text = http_text(&h);
    let answers: Vec<&str> = text.split("HTTP/1.1 ").skip(1).collect();
    assert_eq!(answers.len(), 6, "{text}");
    assert!(
        answers[0].starts_with("200 OK\r\n")
            && answers[0].ends_with("Content-Length: 3\r\n\r\nhi\n"),
        "{}",
        answers[0]
    );
    assert!(answers[1].ends_with("\r\n\r\nping"));
    // HEAD: the length a GET would have, and no body.
    assert!(
        answers[2].ends_with("Content-Length: 3\r\n\r\n"),
        "{}",
        answers[2]
    );
    assert!(answers[3].ends_with("\r\n\r\n/files/a/b"));
    assert!(answers[4].starts_with("404 Not Found"));
    assert!(answers[5].starts_with("405 Method Not Allowed"));
    assert!(!h.ended());
}

#[test]
fn http1_response_policy_preserves_native_framing() {
    for (method, status, given, length, body) in [
        ("GET", 101, "7", None, ""),
        ("GET", 103, "7", None, ""),
        ("GET", 204, "7", None, ""),
        ("GET", 304, "7", None, ""),
        ("HEAD", 200, "invalid", Some("4"), ""),
        ("GET", 200, "7", Some("4"), "body"),
    ] {
        let router = fictionet_test_support::handler(
            move |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>,
                  _: http::Request<bytes::Bytes>| {
                http::Response::builder()
                    .status(status)
                    .header("content-length", given)
                    .body(Bytes::from_static(b"body"))
                    .unwrap()
            },
        );

        let mut h = serve(Http1::new(router));
        let request = format!("{method} / HTTP/1.1\r\nHost: a.test\r\n\r\n");
        let reply = String::from_utf8(send(&mut h, request.as_bytes())).unwrap();
        let (head, got) = reply.split_once("\r\n\r\n").unwrap();
        assert!(head.starts_with(&format!("HTTP/1.1 {status} ")), "{reply}");
        assert_eq!(got, body, "{reply}");
        assert_eq!(
            head.lines()
                .find_map(|line| line.strip_prefix("Content-Length: ")),
            length,
            "{reply}"
        );
        assert!(!head.contains("Transfer-Encoding"), "{reply}");
    }
}

/// A body of unknown length: `pieces`, one data frame each, in order.
pub(crate) fn streamed(pieces: &'static [&'static [u8]]) -> httpd::Body {
    struct Pieces(std::slice::Iter<'static, &'static [u8]>);

    impl http_body::Body for Pieces {
        type Data = Bytes;
        type Error = fictionet::Error;

        fn poll_frame(
            self: Pin<&mut Self>,
            _: &mut Context<'_>,
        ) -> Poll<Option<Result<http_body::Frame<Bytes>, fictionet::Error>>> {
            Poll::Ready(
                self.get_mut()
                    .0
                    .next()
                    .map(|piece| Ok(http_body::Frame::data(Bytes::from_static(piece)))),
            )
        }
    }

    fictionet_extras::httpd::from_http(Pieces(pieces.iter()))
}

/// Answers every request with `status`, `supplied` as its `Content-Length`
/// if any, and the body "body", held in full with its length known or
/// streamed without one.
pub(crate) fn framing_case(
    status: u16,
    supplied: Option<&'static str>,
    known: bool,
) -> Arc<impl httpd::Handler> {
    fictionet_test_support::reply_handler(move |_, _| {
        let mut response = http::Response::builder().status(status);
        if let Some(supplied) = supplied {
            response = response.header("content-length", supplied);
        }
        let body = if known {
            httpd::Body::from(Bytes::from_static(b"body"))
        } else {
            streamed(&[b"bo", b"dy"])
        };
        httpd::Reply::Now(fictionet::stdlib::web::Response::from_http(
            response.body(body).unwrap(),
        ))
    })
}

/// RFC 9110 sections 8.6, 9.3.2 and 9.3.6 and RFC 9112 section 6, for
/// every request version and method, response status, supplied
/// `Content-Length` and body the shared policy tells apart. The checks are
/// the theorems of verification/http/lean/Http/Framing.lean; each reply
/// must also read back under its request's method as the body the handler
/// wrote, or none.
#[test]
fn http1_framing_follows_the_rfcs_for_every_case() {
    fictionet::block_on(fictionet::lab(fictionet::Seed::from_u64(0), |fcx| async move {
    let mut lengths = std::collections::HashMap::new();
    for version in ["1.0", "1.1"] {
        for status in [103u16, 200, 204, 304, 404] {
            for supplied in [None, Some("7"), Some("x")] {
                for known in [true, false] {
                    for method in ["GET", "HEAD", "CONNECT"] {
                        let mut h = serve_in(&fcx, Http1::new(framing_case(status, supplied, known)));
                        let target = if method == "CONNECT" {
                            "a.test:443"
                        } else {
                            "/"
                        };
                        let request =
                            format!("{method} {target} HTTP/{version}\r\nHost: a.test\r\n\r\n");
                        let mut reply = send(&mut h, request.as_bytes());
                        reply.extend(finish(&fcx, &mut h).await);
                        let text = String::from_utf8_lossy(&reply).into_owned();
                        let case = format!(
                            "HTTP/{version} {method} answered {status} with content-length \
                             {supplied:?} and a body of {} length: {text:?}",
                            if known { "known" } else { "unknown" }
                        );
                        let head = text.split("\r\n\r\n").next().unwrap().to_owned();
                        let field = |name: &str| {
                            head.lines().skip(1).find_map(|line| {
                                let (n, v) = line.split_once(':')?;
                                n.eq_ignore_ascii_case(name).then(|| v.trim().to_owned())
                            })
                        };
                        let length = field("content-length");
                        let coding = field("transfer-encoding");
                        let informational = status < 200;
                        let tunnel = method == "CONNECT" && (200..300).contains(&status);
                        let bodiless = bodiless_status(status) || tunnel || method == "HEAD";
                        // RFC 9112 section 6.1: never both fields.
                        assert!(length.is_none() || coding.is_none(), "{case}");
                        // RFC 9112 section 6.1: an HTTP/1.0 client reads no chunked body.
                        assert!(version == "1.1" || coding.is_none(), "{case}");
                        // RFC 9110 section 8.6: no Content-Length on 1xx or 204.
                        assert!(
                            !(informational || status == 204) || length.is_none(),
                            "{case}"
                        );
                        // RFC 9110 section 9.3.6: a 2xx to CONNECT has no framing.
                        assert!(!tunnel || (length.is_none() && coding.is_none()), "{case}");
                        // RFC 9112 section 6.3: the reader finds the body the handler
                        // wrote, or none, and an HTTP/1.1 body is delimited.
                        let expected: &[u8] = if bodiless { b"" } else { b"body" };
                        let closes = version == "1.0" && !known && !bodiless;
                        let parsed = fictionet_test_support::response(&reply, method, closes);
                        assert_eq!(parsed.head.status, status, "{case}");
                        assert_eq!(parsed.body, expected, "{case}");
                        if let Some(n) = &length
                            && !bodiless
                        {
                            assert_eq!(n.parse::<usize>().unwrap(), expected.len(), "{case}");
                        }
                        // RFC 9112 section 6.3: an HTTP/1.0 body of unknown length
                        // ends with the connection.
                        if closes {
                            assert_eq!(closing(&mut h), Some(Closing::Done), "{case}");
                        }
                        // A handler that drops the HEAD body names the GET length
                        // itself, and the server passes it on.
                        if method == "HEAD" && supplied == Some("7") && !bodiless_status(status) {
                            assert_eq!(length.as_deref(), Some("7"), "{case}");
                        }
                        lengths.insert((version, status, supplied, known, method), length);
                    }
                }
            }
        }
    }
    // RFC 9110 section 9.3.2: HEAD's Content-Length is GET's when the
    // handler leaves the length to the server.
    for (&(version, status, supplied, known, method), length) in &lengths {
        if method == "HEAD" && supplied != Some("7") {
            let get = &lengths[&(version, status, supplied, known, "GET")];
            assert_eq!(
                length, get,
                "HTTP/{version} HEAD and GET answered {status} with content-length {supplied:?}"
            );
        }
    }
    Ok(())
    }))
    .unwrap();
}

/// Whether `status` never has a body (RFC 9110 sections 15.2, 15.3.5 and
/// 15.4.5).
pub(crate) fn bodiless_status(status: u16) -> bool {
    status < 200 || status == 204 || status == 304
}

/// Pending polls and empty frames do not terminate a chunked response.
/// The next response on the connection starts after the body's EOF.
/// Before, an HTTP/1.1 body of unknown length began with the zero-size
/// chunk, so the client saw an empty body and misread what followed.
#[test]
fn an_http11_body_of_unknown_length_ends_only_at_eof() {
    use fictionet::stdlib::web::httpd::{Body, Exchange, Handler, Reply};
    use http_body::Frame;

    struct Frames(std::vec::IntoIter<Option<&'static [u8]>>);

    impl http_body::Body for Frames {
        type Data = Bytes;
        type Error = fictionet::Error;

        fn poll_frame(
            self: Pin<&mut Self>,
            cx: &mut Context<'_>,
        ) -> Poll<Option<Result<Frame<Bytes>, fictionet::Error>>> {
            match self.get_mut().0.next() {
                Some(Some(data)) => Poll::Ready(Some(Ok(Frame::data(Bytes::from_static(data))))),
                Some(None) => {
                    cx.waker().wake_by_ref();
                    Poll::Pending
                }
                None => Poll::Ready(None),
            }
        }
    }

    struct Paced;

    impl Handler for Paced {
        fn call(&self, request: fictionet::stdlib::web::Request, _: &mut Exchange<'_>) -> Reply {
            let parts = request.head.to_http().expect("valid request head");
            let request = http::Request::from_parts(parts, request.body);
            let body = if request.uri().path() == "/next" {
                Body::from(Bytes::from_static(b"next\n"))
            } else {
                fictionet_extras::httpd::from_http(Frames(
                    vec![
                        None,
                        Some(b"".as_slice()),
                        Some(b"stream".as_slice()),
                        None,
                        Some(b"".as_slice()),
                        Some(b"ed\n".as_slice()),
                        Some(b"".as_slice()),
                        None,
                    ]
                    .into_iter(),
                ))
            };
            Reply::Now(fictionet::stdlib::web::Response::from_http(
                http::Response::new(body),
            ))
        }
    }

    fictionet::block_on(fictionet::lab(
        fictionet::Seed::from_u64(0),
        |fcx| async move {
            let mut h = serve_in(&fcx, Http1::new(Paced));
            let mut reply = send(&mut h, b"GET / HTTP/1.1\r\nHost: a.test\r\n\r\n");
            reply.extend(finish(&fcx, &mut h).await);
            let text = std::str::from_utf8(&reply).unwrap();
            let (head, body) = text.split_once("\r\n\r\n").unwrap();
            assert!(head.contains("Transfer-Encoding: chunked"), "{head}");
            assert_eq!(
                body, "6\r\nstream\r\n3\r\ned\n\r\n0\r\n\r\n",
                "wire: {text:?}"
            );
            assert_eq!(closing(&mut h), None);

            reply.extend(send(&mut h, b"GET /next HTTP/1.1\r\nHost: a.test\r\n\r\n"));
            reply.extend(finish(&fcx, &mut h).await);
            let mut responses = fictionet::stdlib::codec::Stream::new(
                fictionet::stdlib::protocols::http1::Responses::default(),
            );
            assert_eq!(responses.push(&reply), reply.len());
            let first = responses.next().unwrap().unwrap();
            assert_eq!(first.head.status, 200);
            assert_eq!(first.body, b"streamed\n");
            let second = responses.next().unwrap().unwrap();
            assert_eq!(second.head.status, 200);
            assert_eq!(second.body, b"next\n");
            assert!(responses.next().is_none());
            assert_eq!(closing(&mut h), None);
            Ok(())
        },
    ))
    .unwrap();
}

#[test]
fn http1_observation_does_not_spend_the_service_budget() {
    struct Answer(Arc<AtomicUsize>);
    impl httpd::Handler for Answer {
        fn call(
            &self,
            _: fictionet::stdlib::web::Request,
            _: &mut httpd::Exchange<'_>,
        ) -> httpd::Reply {
            self.0.fetch_add(1, Ordering::Relaxed);
            let mut response = fictionet::stdlib::web::Response::new(httpd::Body::empty());
            response.status = http::StatusCode::ACCEPTED;
            httpd::Reply::Now(response)
        }
    }
    let request = format!(
        "GET /many HTTP/1.1\r\nHost: site.test\r\n{}\r\n",
        "X: a\r\n".repeat(98)
    );
    for observed in [false, true] {
        let calls = Arc::new(AtomicUsize::new(0));
        let seen = Arc::new(Mutex::new(Vec::new()));
        let collect = seen.clone();
        let mut server = Http1::new(Answer(calls.clone()));
        if observed {
            server = server.observe(httpd::Observe::new(
                256 * 1024,
                move |observation| collect.lock().unwrap().push(observation),
                |_| panic!("unexpected observation loss"),
            ));
        }
        let mut h = Harness::with_budget(
            fictionet::Seed::from_u64(0),
            server,
            fictionet::Budget::new(4096),
        );
        h.push(request.as_bytes()).unwrap();
        assert_eq!(
            calls.load(Ordering::Relaxed),
            1,
            "handler ran with observation: {observed}"
        );
        let response =
            fictionet::stdlib::protocols::http1::Response::parse_for(h.output(), "GET").unwrap();
        assert_eq!(response.head.status, 202);
        if observed {
            let seen = seen.lock().unwrap();
            let observation = seen.first().expect("request was observed");
            assert_eq!(observation.request.method(), "GET");
            assert_eq!(observation.request.path(), "/many");
        }
    }
}

#[test]
fn http1_serves_every_request_when_observations_have_no_room() {
    struct Answer(Arc<AtomicUsize>);
    impl httpd::Handler for Answer {
        fn call(
            &self,
            _: fictionet::stdlib::web::Request,
            _: &mut httpd::Exchange<'_>,
        ) -> httpd::Reply {
            self.0.fetch_add(1, Ordering::Relaxed);
            let mut response = fictionet::stdlib::web::Response::new(httpd::Body::empty());
            response.status = http::StatusCode::ACCEPTED;
            httpd::Reply::Now(response)
        }
    }
    let calls = Arc::new(AtomicUsize::new(0));
    let losses = Arc::new(AtomicUsize::new(0));
    let reported = losses.clone();
    let observer = httpd::Observe::new(
        0,
        |_| panic!("an observation cannot fit"),
        move |loss| {
            assert!(matches!(loss.cause, httpd::ObservationLoss::Request));
            reported.fetch_add(1, Ordering::Relaxed);
        },
    );
    let mut h = serve(Http1::new(Answer(calls.clone())).observe(observer.clone()));
    for served in 1..=3 {
        h.push(b"GET / HTTP/1.1\r\nHost: site.test\r\n\r\n")
            .unwrap();
        let output = h.take_output();
        let response =
            fictionet::stdlib::protocols::http1::Response::parse_for(&output, "GET").unwrap();
        assert_eq!(response.head.status, 202);
        assert_eq!(calls.load(Ordering::Relaxed), served);
        assert_eq!(observer.dropped(), served as u64);
        assert_eq!(losses.load(Ordering::Relaxed), served);
        assert_eq!(observer.used(), 0);
    }
}

#[test]
fn virtual_hosts_preserve_urls_in_request_queries() {
    struct Capture(Arc<Mutex<Option<fictionet::stdlib::web::Head>>>);
    impl httpd::Handler for Capture {
        fn call(
            &self,
            request: fictionet::stdlib::web::Request,
            _: &mut httpd::Exchange<'_>,
        ) -> httpd::Reply {
            *self.0.lock().unwrap() = Some(request.head);
            httpd::Reply::Now(fictionet::stdlib::web::Response::new(httpd::Body::empty()))
        }
    }
    let seen = Arc::new(Mutex::new(None));
    let sites = httpd::VirtualHosts::new();
    sites.insert("site.test", httpd::VHost::new(Capture(seen.clone())));
    let mut h = serve(Http1::new(sites));
    // The handler keeps the head past the call: its holder is audited too.
    h.audit_also(seen.clone());
    h.push(b"GET /login?next=https://example.com/a HTTP/1.1\r\nHost: site.test\r\n\r\n")
        .unwrap();
    let seen = seen.lock().unwrap();
    let head = seen
        .as_ref()
        .expect("the site's handler received the request");
    assert_eq!(head.host(), Some(b"site.test".as_slice()));
    assert_eq!(head.path(), "/login");
    assert_eq!(head.query(), Some("next=https://example.com/a"));
}

#[test]
fn an_http11_request_with_no_host_gets_400_from_the_service() {
    let vhosts = httpd::VirtualHosts::new();

    let mut h = serve(Http1::new(vhosts));
    let _ = h.push(b"GET /x HTTP/1.1\r\nAccept: */*\r\n\r\n");
    assert!(
        http_text(&h).starts_with("HTTP/1.1 400 Bad Request"),
        "{}",
        http_text(&h)
    );
    assert!(h.ended());
}

#[test]
fn missing_host_preserves_body_limit_precedence_and_pipeline_boundaries() {
    for (fields, body, status) in [
        ("Content-Length: 5\r\n", "hello", 413),
        ("Content-Length: 20\r\n", "hello", 413),
        ("Content-Length: 20\r\n", "he", 400),
        ("Content-Length: 20\r\n", "", 400),
        (
            "Content-Length: 2\r\n",
            "heGET /next HTTP/1.1\r\nHost: a\r\n\r\n",
            400,
        ),
        (
            "Transfer-Encoding: chunked\r\n",
            "2\r\nhe\r\n3\r\nllo\r\n0\r\n\r\n",
            413,
        ),
        ("Transfer-Encoding: chunked\r\n", "2\r\nhe\r\n9\r\nllo", 413),
        ("Transfer-Encoding: chunked\r\n", "2\r\nhe\r\n9", 400),
        (
            "Transfer-Encoding: chunked\r\n",
            "2\r\nhe\r\n0\r\n\r\nGET /next HTTP/1.1\r\nHost: a\r\n\r\n",
            400,
        ),
        ("Content-Length: 1\r\nContent-Length: 2\r\n", "hello", 400),
    ] {
        let calls = Arc::new(AtomicUsize::new(0));
        let count = calls.clone();
        let handler = fictionet_test_support::handler(move |_, _| {
            count.fetch_add(1, Ordering::SeqCst);
            http::Response::new(Bytes::from("unexpected"))
        });
        let opts = httpd::Limits {
            body: 2,
            ..httpd::Limits::default()
        };
        let mut h = serve(Http1::with(handler, opts));
        let request = format!("POST /original HTTP/1.1\r\n{fields}\r\n{body}");
        h.push(request.as_bytes()).unwrap();
        let Some(rejected) = rejected(&mut h) else {
            panic!("expected the rejected request context");
        };
        assert_eq!(rejected.head.method(), "POST");
        assert_eq!(rejected.head.target(), "/original");
        assert_eq!(
            rejected.error,
            fictionet::stdlib::protocols::http1::Error::Host
        );
        let response = http_text(&h);
        assert!(
            response.starts_with(&format!("HTTP/1.1 {status} ")),
            "{request:?}: {response}"
        );
        assert_eq!(response.matches("HTTP/1.1 ").count(), 1);
        assert!(h.ended());
        assert_eq!(calls.load(Ordering::SeqCst), 0);
    }
}

#[test]
fn missing_host_preserves_head_response_semantics() {
    let handler =
        fictionet_test_support::handler(|_, _| panic!("rejected request reached handler"));
    let mut h = serve(Http1::new(handler));
    h.push(b"HEAD /original HTTP/1.1\r\n\r\n").unwrap();
    assert!(failed(&mut h));
    let response = http_text(&h);
    assert!(response.starts_with("HTTP/1.1 400 Bad Request"));
    assert!(response.ends_with("\r\n\r\n"));
    assert!(
        response
            .to_ascii_lowercase()
            .contains("content-length: 27\r\n")
    );
    assert!(h.ended());
}

#[test]
fn an_http11_absolute_request_with_no_host_gets_400_from_the_service() {
    let calls = Arc::new(AtomicUsize::new(0));
    let count = calls.clone();
    let vhosts = httpd::VirtualHosts::new();
    vhosts.insert(
        "a.test",
        httpd::VHost::new(fictionet_test_support::handler(
            move |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>,
                  _: http::Request<bytes::Bytes>| {
                count.fetch_add(1, Ordering::SeqCst);
                http::Response::new(Bytes::from("ok"))
            },
        )),
    );

    let mut h = serve(Http1::new(vhosts));
    h.push(b"GET http://a.test/ HTTP/1.1\r\n\r\n").unwrap();
    assert!(failed(&mut h));
    assert!(
        http_text(&h).starts_with("HTTP/1.1 400 Bad Request"),
        "{}",
        http_text(&h)
    );
    assert!(http_text(&h).ends_with("\r\n\r\nThe request names no host.\n"));
    assert!(h.ended());
    assert_eq!(calls.load(Ordering::SeqCst), 0);
}

#[test]
fn a_router_receives_no_host_requests_only_for_http10() {
    let calls = Arc::new(AtomicUsize::new(0));
    let count = calls.clone();
    let router = fictionet_test_support::handler(
        move |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>,
              _: http::Request<bytes::Bytes>| {
            count.fetch_add(1, Ordering::SeqCst);
            http::Response::new(Bytes::from("ok"))
        },
    );
    let mut h = serve(Http1::new(router.clone()));
    h.push(b"GET /x HTTP/1.1\r\n\r\n").unwrap();
    assert!(failed(&mut h));
    assert!(
        http_text(&h).starts_with("HTTP/1.1 400 Bad Request"),
        "{}",
        http_text(&h)
    );
    assert!(h.ended());
    assert_eq!(calls.load(Ordering::SeqCst), 0);

    let mut h = serve(Http1::new(router));
    h.push(b"GET /x HTTP/1.0\r\n\r\n").unwrap();
    assert!(http_text(&h).starts_with("HTTP/1.0 200 OK"));
    assert_eq!(calls.load(Ordering::SeqCst), 1);
}

#[test]
fn http1_closes_when_asked_and_on_http10() {
    let router = fictionet_test_support::handler(
        |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>, _: http::Request<bytes::Bytes>| {
            http::Response::new(Bytes::from("x"))
        },
    );
    let mut h = serve(Http1::new(router.clone()));
    h.push(b"GET / HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n")
        .unwrap();
    assert!(h.ended());
    assert!(http_text(&h).contains("Connection: close\r\n"));
    let mut h = serve(Http1::new(router.clone()));
    h.push(b"GET / HTTP/1.0\r\n\r\n").unwrap();
    assert!(h.ended());
    assert!(http_text(&h).starts_with("HTTP/1.0 200 OK"));
    // HTTP/1.0 with keep-alive stays open.
    let mut h = serve(Http1::new(router));
    h.push(b"GET / HTTP/1.0\r\nConnection: keep-alive\r\n\r\n")
        .unwrap();
    assert!(!h.ended());
    assert!(http_text(&h).contains("Connection: keep-alive\r\n"));
}

#[test]
fn http1_handler_connection_close() {
    for connection in ["close", "keep-alive, Close", "keep-alive, \tClose \t"] {
        let router = fictionet_test_support::handler(
            move |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>,
                  _: http::Request<bytes::Bytes>| {
                http::Response::builder()
                    .header("connection", connection)
                    .body(Bytes::from("first"))
                    .unwrap()
            },
        );
        let mut h = serve(Http1::new(router));
        h.push(b"GET / HTTP/1.1\r\nHost: a\r\n\r\n").unwrap();
        assert!(
            http_text(&h).contains("Connection: close\r\n"),
            "{connection}"
        );
        assert!(http_text(&h).ends_with("\r\n\r\nfirst"));
        assert!(h.ended());
    }
}

#[test]
fn http1_handler_connection_close_stops_pipeline() {
    let calls = Arc::new(AtomicUsize::new(0));
    let count = calls.clone();
    let router = fictionet_test_support::handler(
        move |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>,
              _: http::Request<bytes::Bytes>| {
            count.fetch_add(1, Ordering::SeqCst);
            http::Response::builder()
                .header("connection", "close")
                .body(Bytes::from("first"))
                .unwrap()
        },
    );
    let mut h = serve(Http1::new(router));
    h.push(b"GET / HTTP/1.1\r\nHost: a\r\n\r\nGET / HTTP/1.1\r\nHost: a\r\n\r\n")
        .unwrap();
    assert_eq!(http_text(&h).matches("HTTP/1.1 200 OK").count(), 1);
    assert_eq!(calls.load(Ordering::SeqCst), 1);
    assert!(http_text(&h).contains("Connection: close\r\n"));
    assert!(h.ended());
}

#[test]
fn http1_handler_connection_keep_alive_is_stripped() {
    let router = fictionet_test_support::handler(
        |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>, _: http::Request<bytes::Bytes>| {
            http::Response::builder()
                .header("connection", "keep-alive")
                .body(Bytes::from("ok"))
                .unwrap()
        },
    );
    let mut h = serve(Http1::new(router));
    h.push(b"GET / HTTP/1.1\r\nHost: a\r\n\r\n").unwrap();
    assert!(http_text(&h).starts_with("HTTP/1.1 200 OK\r\n"));
    assert!(!http_text(&h).contains("Connection:"));
    assert!(!h.ended());
}

/// Holds its answer for a minute, or until the client ends its side, and
/// keeps what it watched.
struct Holding(Arc<Mutex<Option<httpd::ClientEnd>>>);

impl httpd::Handler for Holding {
    fn call(
        &self,
        _: fictionet::stdlib::web::Request,
        ex: &mut httpd::Exchange<'_>,
    ) -> httpd::Reply {
        let end = ex.client_end();
        *self.0.lock().unwrap() = Some(end.clone());
        httpd::Reply::Later(Box::new(move |fcx| {
            Box::pin(async move {
                let held = fcx.race(Some(fcx.now() + Duration::from_secs(60)), fcx.run(end.ended()));
                let body = match held.await {
                    Ok(()) => "ended",
                    Err(_) => "held",
                };
                Ok(fictionet::stdlib::web::Response::new(httpd::Body::from(
                    body,
                )))
            })
        }))
    }
}

#[test]
fn a_held_answer_learns_when_the_client_ends_its_side() {
    // The waiting client sleeps 61 seconds of world time.
    world(Duration::from_secs(90), |fcx| async move {
        let request = b"GET / HTTP/1.1\r\nHost: a\r\n\r\n";
        let watched = Arc::new(Mutex::new(None));
        let ended = |watched: &Arc<Mutex<Option<httpd::ClientEnd>>>| {
            watched.lock().unwrap().as_ref().unwrap().is_ended()
        };

        // A client that waits gets the answer when it is due.
        let mut h = serve_in(&fcx, Http1::new(Holding(watched.clone())));
        h.push(request).unwrap();
        fcx.sleep(Duration::from_secs(30)).await?;
        h.settle().unwrap();
        assert!(h.output().is_empty());
        assert!(!ended(&watched));
        fcx.sleep(Duration::from_secs(31)).await?;
        h.settle().unwrap();
        assert!(http_text(&h).ends_with("held"), "{}", http_text(&h));

        // A client that ends its side is noticed at once.
        let mut h = serve_in(&fcx, Http1::new(Holding(watched.clone())));
        h.push(request).unwrap();
        let start = fcx.now();
        h.end().unwrap();
        assert!(ended(&watched));
        fcx.sleep(Duration::from_millis(1)).await?;
        h.settle().unwrap();
        assert!(http_text(&h).ends_with("ended"), "{}", http_text(&h));
        assert!(fcx.now() < start + Duration::from_secs(1));

        // A reset is noted before the work is dropped.
        let mut h = serve_in(&fcx, Http1::new(Holding(watched.clone())));
        h.push(request).unwrap();
        assert_eq!(h.jobs(), 1);
        let reset = h
            .driver()
            .deliver(fictionet::stdlib::layer::StreamEvent::Reset);
        assert!(matches!(reset, Ok(fictionet::stdlib::layer::Admit::Taken)));
        h.settle().unwrap();
        assert!(ended(&watched));
        assert_eq!(h.jobs(), 0);
        Ok(())
    });
}

#[test]
fn http1_handler_connection_close_async() {
    world(Duration::from_secs(10), |fcx| async move {
        let router = fictionet_test_support::async_handler(
            |_: fictionet::Cx, _: http::Request<bytes::Bytes>| async {
                http::Response::builder()
                    .header("connection", "close")
                    .body(Bytes::from("first"))
                    .unwrap()
            },
        );
        let mut h = serve_in(&fcx, Http1::new(router));
        h.push(b"GET / HTTP/1.1\r\nHost: a\r\n\r\nGET / HTTP/1.1\r\nHost: a\r\n\r\n")
            .unwrap();
        finish(&fcx, &mut h).await;
        assert!(http_text(&h).contains("Connection: close\r\n"));
        assert_eq!(http_text(&h).matches("HTTP/1.1 200 OK").count(), 1);
        assert!(http_text(&h).ends_with("\r\n\r\nfirst"));
        assert!(h.ended());
        Ok(())
    });
}

#[test]
fn http1_rejects_unsupported_transfer_codings_before_dispatch() {
    for (coding, status) in [
        ("gzip, chunked", "501 Not Implemented"),
        ("gzip", "400 Bad Request"),
    ] {
        let calls = Arc::new(AtomicUsize::new(0));
        let count = calls.clone();
        let router = fictionet_test_support::handler(
            move |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>,
                  _: http::Request<bytes::Bytes>| {
                count.fetch_add(1, Ordering::SeqCst);
                http::Response::new(Bytes::new())
            },
        );

        let mut h = serve(Http1::new(router));
        let request = format!(
            "POST /u HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: {coding}\r\n\r\n5\r\nhello\r\n0\r\n\r\n"
        );
        h.push(request.as_bytes()).unwrap();
        assert_eq!(calls.load(Ordering::SeqCst), 0, "{coding}");
        assert!(failed(&mut h));
        assert!(http_text(&h).starts_with(&format!("HTTP/1.1 {status}\r\n")));
        assert!(h.ended());
    }
}

#[test]
fn http1_answers_bytes_that_are_not_http_with_400_() {
    let mut h = serve(Http1::new(fictionet_test_support::handler(|_, _| {
        http::Response::builder()
            .status(404)
            .body(bytes::Bytes::new())
            .unwrap()
    })));
    h.push(b"\x16\x03\x01\x00\x05hello\r\n\r\n").unwrap();
    assert!(failed(&mut h));
    assert!(http_text(&h).starts_with("HTTP/1.1 400 Bad Request"));
    assert!(h.ended());
}

#[test]
fn http1_sends_100_continue_and_rejects_a_cut_off_body_before_the_router_callback() {
    let seen = Arc::new(Mutex::new(Vec::new()));
    let keep = seen.clone();
    let router = fictionet_test_support::handler(
        move |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>, r: http::Request<Bytes>| {
            keep.lock().unwrap().push(r.body().len());
            http::Response::new(Bytes::new())
        },
    );
    let mut h = serve(Http1::new(router));
    h.push(b"POST /u HTTP/1.1\r\nHost: a\r\nExpect: 100-continue\r\nContent-Length: 2\r\n\r\n")
        .unwrap();
    assert!(http_text(&h).starts_with("HTTP/1.1 100 Continue\r\n\r\n"));
    h.push(b"ok").unwrap();
    assert_eq!(*seen.lock().unwrap(), [2]);
    // A body cut off by the end of input never reaches the byte callback.
    h.push(b"POST /u HTTP/1.1\r\nHost: a\r\nContent-Length: 10\r\n\r\nabc")
        .unwrap();
    let _ = h.end();
    assert_eq!(*seen.lock().unwrap(), [2]);
    assert!(http_text(&h).contains("HTTP/1.1 400 Bad Request\r\n"));
    assert!(h.ended());
}

#[test]
fn http1_router_accepts_valid_empty_post_bodies() {
    let seen = Arc::new(AtomicUsize::new(0));
    let keep = seen.clone();
    let router = fictionet_test_support::handler(
        move |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>,
              request: http::Request<bytes::Bytes>| {
            assert!(request.body().is_empty());
            keep.fetch_add(1, Ordering::Relaxed);
            http::Response::new(Bytes::new())
        },
    );
    for body in [
        "\r\n",
        "Content-Length: 0\r\n\r\n",
        "Transfer-Encoding: chunked\r\n\r\n0\r\n\r\n",
    ] {
        let mut h = serve(Http1::new(router.clone()));
        h.push(format!("POST /u HTTP/1.1\r\nHost: a\r\n{body}").as_bytes())
            .unwrap();
        assert!(http_text(&h).starts_with("HTTP/1.1 200 OK\r\n"));
    }
    assert_eq!(seen.load(Ordering::Relaxed), 3);
}

#[test]
fn http1_custom_handler_receives_partial_body_then_error() {
    struct Partial(Arc<AtomicUsize>);
    impl httpd::Handler for Partial {
        fn call(
            &self,
            request: fictionet::stdlib::web::Request,
            _: &mut httpd::Exchange<'_>,
        ) -> httpd::Reply {
            let parts = request.head.to_http().expect("valid request head");
            let request = http::Request::from_parts(parts, request.body);
            self.0.fetch_add(1, Ordering::Relaxed);
            let mut body = request.into_body();
            assert!(body.bytes().is_none());
            let mut cx = Context::from_waker(std::task::Waker::noop());
            let Poll::Ready(Some(Ok(frame))) = body.poll_next(&mut cx) else {
                panic!("missing partial body");
            };
            assert_eq!(frame.as_ref(), b"abc");
            let Poll::Ready(Some(Err(error))) = body.poll_next(&mut cx) else {
                panic!("missing body error");
            };
            assert_eq!(error.to_string(), "the request body was cut off");
            assert!(matches!(body.poll_next(&mut cx), Poll::Ready(None)));
            httpd::Reply::Now(fictionet::stdlib::web::Response::from_http(
                http::Response::new(httpd::Body::empty()),
            ))
        }
    }
    let seen = Arc::new(AtomicUsize::new(0));
    let mut h = serve(Http1::new(Partial(seen.clone())));
    h.push(b"POST /u HTTP/1.1\r\nHost: a\r\nContent-Length: 10\r\n\r\nabc")
        .unwrap();
    let _ = h.end();
    assert_eq!(seen.load(Ordering::Relaxed), 1);
    assert!(http_text(&h).starts_with("HTTP/1.1 200 OK\r\n"));
    assert!(h.ended());
}

#[test]
fn http1_closes_after_its_header_timeout() {
    let mut h = serve(Http1::new(fictionet_test_support::handler(|_, _| {
        http::Response::builder()
            .status(404)
            .body(bytes::Bytes::new())
            .unwrap()
    })));
    h.settle().unwrap();
    assert_eq!(advance(&mut h, Duration::from_secs(29)), b"");
    assert!(!h.ended());
    h.advance(Duration::from_secs(2)).unwrap();
    assert!(h.ended());
}

#[test]
fn world_host_names_match_http_sites_and_tls_names() {
    use fictionet::stdlib::world::net::Sni;

    for (name, expected) in [
        ("a.test", "a.test"),
        ("A.TeSt.", "a.test"),
        ("A.TEST...", "a.test"),
        ("", ""),
        ("...", ""),
        (".A..TEST.", ".a..test"),
        (" A.TEST ", " a.test "),
        ("É.TEST.", "É.test"),
    ] {
        assert_eq!(fictionet::stdlib::world::net::normalize(name), expected);
        assert_eq!(Sni::from(name), Sni::Name(expected.to_owned()));
        let vhosts = httpd::VirtualHosts::new();
        vhosts.insert(
            name,
            httpd::VHost::new(fictionet_test_support::handler(|_, _| {
                http::Response::builder()
                    .status(404)
                    .body(bytes::Bytes::new())
                    .unwrap()
            })),
        );
        assert!(vhosts.get(expected.as_bytes()).is_some(), "{name:?}");
    }

    for authority in ["A.TeSt", "A.TEST.:80", "A.Test...:443"] {
        let head = fictionet::stdlib::web::Head::new(
            "GET",
            "/",
            fictionet::stdlib::protocols::http1::Version::Http11,
            [("host", authority)],
        );
        assert!(head.host().unwrap().eq_ignore_ascii_case(b"a.test"));
        let head = fictionet::stdlib::web::Head::new(
            "GET",
            &format!("https://{authority}/"),
            fictionet::stdlib::protocols::http1::Version::Http11,
            [] as [(&str, &str); 0],
        );
        assert!(head.host().unwrap().eq_ignore_ascii_case(b"a.test"));
    }
}

#[test]
fn virtual_hosts_pick_a_site_by_host() {
    let vhosts = httpd::VirtualHosts::new();
    vhosts.insert(
        "a.test",
        httpd::VHost::new(fictionet_test_support::handler(
            |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>,
             r: http::Request<bytes::Bytes>| {
                let t = r
                    .extensions()
                    .get::<fictionet::stdlib::web::Site>()
                    .cloned()
                    .unwrap();
                http::Response::new(Bytes::from(format!("a {} {}", t.name, t.port)))
            },
        )),
    );
    let mut secure = httpd::VHost::new(fictionet_test_support::handler(
        |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>, _: http::Request<bytes::Bytes>| {
            http::Response::new(Bytes::from("b"))
        },
    ));
    secure.https = true;
    vhosts.insert("b.test", secure);
    let conn = ConnInfo::new(
        1,
        "203.0.113.1:80".parse().unwrap(),
        "10.0.0.2:5000".parse().unwrap(),
    );

    let mut h = serve(Http1::new(vhosts).conn(conn));
    h.push(b"GET / HTTP/1.1\r\nHost: A.Test.\r\n\r\n").unwrap();
    h.push(b"GET /x?y HTTP/1.1\r\nHost: b.test\r\n\r\n")
        .unwrap();
    h.push(b"GET / HTTP/1.1\r\nHost: c.test\r\n\r\n").unwrap();
    h.push(b"GET / HTTP/1.0\r\n\r\n").unwrap();
    let text = http_text(&h);
    assert!(text.contains("\r\n\r\na a.test 80"), "{text}");
    assert!(
        text.contains("HTTP/1.1 301 Moved Permanently\r\n")
            && text.contains("Location: https://b.test/x?y\r\n")
    );
    assert!(text.contains("HTTP/1.1 421 Misdirected Request\r\n"));
    assert!(text.contains("HTTP/1.0 400 Bad Request\r\n"));
}

/// What the `serve_http1` fuzz target checks, over inputs made from
/// pieces of requests and random bytes: no panic, and the same replies
/// wherever the input is cut.
#[test]
fn http1_survives_mixed_and_random_input() {
    let pieces: [&[u8]; 12] = [
        b"GET / HTTP/1.1\r\nHost: a\r\n\r\n",
        b"POST /echo HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\n\r\nabc",
        b"POST /echo HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nxyz\r\n0\r\n\r\n",
        b"HEAD /files/x HTTP/1.1\r\nHost: a\r\n\r\n",
        b"GET / HTTP/1.0\r\n\r\n",
        b"\r\n",
        b"CONNECT a:443 HTTP/1.1\r\nHost: a:443\r\n\r\n",
        b"GET / HTTP/1.1\r\nHost: a\r\nExpect: 100-continue\r\nContent-Length: 1\r\n\r\nz",
        b"GET /\x00 HTTP/1.1\r\n\r\n",
        b"Content-Length: 99999999999999999999\r\n",
        b"POST /echo HTTP/1.1\r\nHost: a\r\nContent-Length: 1\r\nContent-Length: 2\r\n\r\n",
        b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n",
    ];
    let router = || {
        let route_0 =
            |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>,
             _: http::Request<bytes::Bytes>| http::Response::new(Bytes::from("home\n"));
        let route_1 = |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>,
                       r: http::Request<Bytes>| {
            http::Response::new(r.into_body())
        };
        let route_2 = |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>,
                       r: http::Request<bytes::Bytes>| {
            http::Response::new(Bytes::from(r.uri().path().to_owned()))
        };
        fictionet_test_support::handler(move |ex, request| {
            if request.uri().path() == "/"
                && (request.method() == http::Method::GET || request.method() == http::Method::HEAD)
            {
                return route_0(ex, request);
            }
            if request.uri().path() == "/echo" && (request.method() == http::Method::POST) {
                return route_1(ex, request);
            }
            if (request.uri().path() == "/files" || request.uri().path().starts_with("/files/"))
                && (request.method() == http::Method::GET || request.method() == http::Method::HEAD)
            {
                return route_2(ex, request);
            }
            if request.uri().path() == "/"
                || request.uri().path() == "/echo"
                || (request.uri().path() == "/files" || request.uri().path().starts_with("/files/"))
            {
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
    let run = |chunks: &[&[u8]]| {
        let mut h = serve(Http1::new(router()));
        for c in chunks {
            h.push(c).unwrap();
        }
        let _ = h.end();
        (h.output().to_vec(), h.ended())
    };
    let mut rng = fictionet::stdlib::codec::Lcg::new(42);
    for _ in 0..400 {
        let mut input = Vec::new();
        for _ in 0..rng.below(5) + 1 {
            if rng.coin() {
                input.extend_from_slice(pieces[rng.below(pieces.len() as u64) as usize]);
            } else {
                input.extend(rng.bytes(40));
            }
        }
        let whole = run(&[&input]);
        let at = rng.index(input.len() + 1);
        assert_eq!(
            run(&[&input[..at], &input[at..]]),
            whole,
            "cut at {at} of {:?}",
            String::from_utf8_lossy(&input)
        );
        assert!(whole.1);
    }
}

/// A body that trickles in is cut off by its own timer. Before, the head
/// timer was cancelled on the head and nothing replaced it.
#[test]
fn http1_closes_a_request_whose_body_never_finishes() {
    let mut h = serve(Http1::new(fictionet_test_support::handler(|_, _| {
        http::Response::builder()
            .status(404)
            .body(bytes::Bytes::new())
            .unwrap()
    })));
    h.push(b"POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 10\r\n\r\nabc")
        .unwrap();
    assert_eq!(advance(&mut h, Duration::from_secs(29)), b"");
    assert!(!h.ended());
    h.advance(Duration::from_secs(2)).unwrap();
    assert!(h.ended());
}

// ---------------------------------------------------------------------------

/// An oversized body is refused before dispatch.
#[test]
fn http1_oversized_body_returns_413_without_calling_handler() {
    let seen = Arc::new(Mutex::new(None));
    let s = seen.clone();
    let router = fictionet_test_support::handler(
        move |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>, r: http::Request<Bytes>| {
            *s.lock().unwrap() = Some(r.body().len());
            http::Response::new(Bytes::from("ok\n"))
        },
    );
    let limits = httpd::Limits {
        body: 10,
        ..Default::default()
    };
    let mut h = serve(Http1::with(Arc::new(router), limits));
    let _ = h.push(
        b"POST /up HTTP/1.1\r\nHost: a.test\r\nContent-Length: 20\r\n\r\n01234567890123456789",
    );
    let out = http_text(&h);
    assert!(out.starts_with("HTTP/1.1 413"), "expected 413, got {out:?}");
    assert_eq!(*seen.lock().unwrap(), None);
}

/// Header timeouts close the connection and record their cause.
#[test]
fn http1_header_timeout_closes_the_connection() {
    let mut h = serve(Http1::new(fictionet_test_support::handler(|_, _| {
        http::Response::builder()
            .status(404)
            .body(bytes::Bytes::new())
            .unwrap()
    })));
    h.settle().unwrap();
    let _ = h.push(b"GET / HTTP/1.1\r\n");
    let _ = h.advance(Duration::from_secs(31));
    assert!(h.ended());
}

#[test]
fn http1_idle_keep_alive_timeout_closes_without_an_error() {
    let router = fictionet_test_support::handler(
        |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>, _: http::Request<bytes::Bytes>| {
            http::Response::new(Bytes::from("ok"))
        },
    );

    let mut h = serve(Http1::new(router));
    let reply = send(&mut h, b"GET / HTTP/1.1\r\nHost: a.test\r\n\r\n");
    assert!(reply.starts_with(b"HTTP/1.1 200"));
    assert!(!h.ended());
    h.advance(Duration::from_secs(31)).unwrap();
    assert!(h.ended());
}

#[test]
fn http1_pipelined_partial_head_timeout_closes_the_connection() {
    let router = fictionet_test_support::handler(
        |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>, _: http::Request<bytes::Bytes>| {
            http::Response::new(Bytes::from("ok"))
        },
    );

    let mut h = serve(Http1::new(router));
    let reply = send(
        &mut h,
        b"GET / HTTP/1.1\r\nHost: a.test\r\n\r\nGET / HTTP/1.1\r\n",
    );
    assert!(reply.starts_with(b"HTTP/1.1 200"));
    assert!(!h.ended());
    h.advance(Duration::from_secs(31)).unwrap();
    assert!(h.ended());
}

/// A known path takes precedence over the fallback.

#[test]
fn http1_body_timeout_closes_the_connection() {
    let mut h = serve(Http1::new(fictionet_test_support::handler(|_, _| {
        http::Response::builder()
            .status(404)
            .body(bytes::Bytes::new())
            .unwrap()
    })));
    h.settle().unwrap();
    h.push(b"POST / HTTP/1.1\r\nHost: a.test\r\nContent-Length: 20\r\n\r\na")
        .unwrap();
    h.advance(Duration::from_secs(61)).unwrap();
    assert!(h.ended());
}

// ---------------------------------------------------------------------------
// HTTP/1 over a live connection

mod live {
    use super::*;

    use std::future::Future;
    use std::net::{IpAddr, Ipv4Addr, SocketAddr};

    use fictionet::Cx;
    use fictionet::RunConnection;
    use fictionet::stdlib::layer::Budget;
    use fictionet::stdlib::network::ConnError;
    use fictionet::stdlib::network::{ConnectionExt, ip, tcp};
    use fictionet::stdlib::services::stack::{self, StreamEnd, StreamLimits};

    const SERVER: Ipv4Addr = Ipv4Addr::new(10, 9, 1, 1);

    fn two_machines(fcx: &Cx) -> (tcp::Endpoint, tcp::Endpoint) {
        let (a, b) = fictionet::pair();
        let (at, _au, _ai, _ao) = ip::split_protocols(fcx, a);
        let (bt, _bu, _bi, _bo) = ip::split_protocols(fcx, b);
        let client: IpAddr = Ipv4Addr::new(10, 9, 1, 2).into();
        (
            tcp::endpoint(fcx, at, SERVER.into()),
            tcp::endpoint(fcx, bt, client),
        )
    }

    /// Answers CONNECT with 200 and an echo of the tunnel, and anything
    /// else with 404.
    fn tunnels() -> impl httpd::Handler {
        fictionet_test_support::reply_handler(|_, request| {
            if request.method() != http::Method::CONNECT {
                return httpd::Reply::Now(fictionet::stdlib::web::Response::from_http(
                    http::Response::builder()
                        .status(404)
                        .body(httpd::Body::empty())
                        .unwrap(),
                ));
            }
            let mut response = http::Response::new(httpd::Body::empty());
            response.extensions_mut().insert(httpd::UpgradeHandler::new(
                |fcx, mut conn| async move {
                    let mut buf = [0u8; 4096];
                    while let Ok(n) = fcx.until_cancelled(conn.read(&mut buf)).await {
                        if n == 0
                            || fcx
                                .until_cancelled(conn.write_all(&buf[..n]))
                                .await
                                .is_err()
                        {
                            break;
                        }
                    }
                },
            ));
            httpd::Reply::Now(fictionet::stdlib::web::Response::from_http(response))
        })
    }

    /// Serves `handler` on port 80 of `server`.
    fn serve_on(fcx: &Cx, server: &tcp::Endpoint, handler: Arc<dyn httpd::Handler>) {
        let mut listener = server.listen(80).unwrap();
        fcx.spawn(move |fcx| async move {
            loop {
                let conn = fcx.run(listener.accept(&fcx)).await?;
                let info = ConnInfo::new(1, conn.local_addr(), conn.peer_addr());
                let handler = handler.clone();
                fcx.spawn(move |fcx| async move {
                    Ok(fcx.run(fictionet::run::serve_http(
                        &fcx,
                        conn,
                        info,
                        handler,
                        &httpd::HttpOptions::default(),
                    ))
                    .await?)
                });
            }
        });
    }

    /// Reads from `conn` until `want` bytes have come.
    async fn read_exactly(
        fcx: &Cx,
        conn: &mut impl RunConnection,
        want: usize,
    ) -> fictionet::Result<Vec<u8>> {
        let mut got = Vec::new();
        let mut buf = vec![0u8; 16 * 1024];
        while got.len() < want {
            let n = fcx.until_cancelled(conn.read(&mut buf)).await?;
            assert!(n > 0, "the server closed after {} bytes", got.len());
            got.extend_from_slice(&buf[..n]);
        }
        Ok(got)
    }

    const ANSWER: &[u8] = b"HTTP/1.1 200 OK\r\n\r\n";

    /// The bytes a client sends right after its CONNECT, in the same
    /// segment, reach the tunnel once and first, and the tunnel's own
    /// bytes follow the answer with nothing between.
    #[test]
    fn a_connect_tunnel_gets_the_bytes_sent_with_its_request_once() {
        world(Duration::from_secs(30), |fcx| async move {
            let (server, client) = two_machines(&fcx);
            serve_on(&fcx, &server, Arc::new(tunnels()));
            let mut conn = fcx.run(client
                .connect(&fcx, SocketAddr::new(SERVER.into(), 80)))
                .await?;
            fcx.until_cancelled(
                conn.write_all(b"CONNECT a.test:443 HTTP/1.1\r\nHost: a.test:443\r\n\r\nping"),
            )
            .await?;
            let got = read_exactly(&fcx, &mut conn, ANSWER.len() + 4).await?;
            assert_eq!(&got[..ANSWER.len()], ANSWER);
            assert_eq!(&got[ANSWER.len()..], b"ping");
            fcx.until_cancelled(conn.write_all(b"pong")).await?;
            assert_eq!(read_exactly(&fcx, &mut conn, 4).await?, b"pong");
            fcx.until_cancelled(conn.shutdown()).await?;
            let mut rest = [0u8; 16];
            assert_eq!(fcx.until_cancelled(conn.read(&mut rest)).await?, 0);
            Ok(())
        });
    }

    /// A tunnel whose client sends far more than any buffer holds, and
    /// reads nothing for a while, still gets every byte back in order:
    /// each buffer on the way waits instead of dropping or reordering.
    #[test]
    fn a_connect_tunnel_under_backpressure_keeps_every_byte_in_order() {
        world(Duration::from_secs(60), |fcx| async move {
            let (server, client) = two_machines(&fcx);
            serve_on(&fcx, &server, Arc::new(tunnels()));
            let mut conn = fcx.run(client
                .connect(&fcx, SocketAddr::new(SERVER.into(), 80)))
                .await?;
            let payload: Vec<u8> = (0..(512u32 << 10)).map(|n| (n % 251) as u8).collect();
            let mut sent = b"CONNECT a.test:443 HTTP/1.1\r\nHost: a.test:443\r\n\r\n".to_vec();
            sent.extend_from_slice(&payload);
            let want = ANSWER.len() + payload.len();
            // Write all along, but read nothing until every buffer on the
            // way has had time to fill.
            let quiet = std::pin::pin!(fcx.sleep(Duration::from_secs(2)));
            let mut quiet = Some(quiet);
            let mut unsent = &sent[..];
            let mut got = Vec::new();
            let mut buf = vec![0u8; 16 * 1024];
            std::future::poll_fn(|cx| {
                while !unsent.is_empty() {
                    match Pin::new(&mut fcx.until_cancelled(conn.write(unsent))).poll(cx) {
                        Poll::Ready(Ok(n)) => unsent = &unsent[n..],
                        Poll::Ready(Err(e)) => return Poll::Ready(Err(e)),
                        Poll::Pending => break,
                    }
                }
                if let Some(waiting) = &mut quiet {
                    if waiting.as_mut().poll(cx).is_pending() {
                        return Poll::Pending;
                    }
                    quiet = None;
                }
                while got.len() < want {
                    let read = Pin::new(&mut fcx.until_cancelled(conn.read(&mut buf))).poll(cx);
                    match read {
                        Poll::Ready(Ok(0)) => {
                            return Poll::Ready(Err(fictionet::stdlib::network::ConnError::Closed));
                        }
                        Poll::Ready(Ok(n)) => got.extend_from_slice(&buf[..n]),
                        Poll::Ready(Err(e)) => return Poll::Ready(Err(e)),
                        Poll::Pending => return Poll::Pending,
                    }
                }
                if unsent.is_empty() {
                    Poll::Ready(Ok(()))
                } else {
                    Poll::Pending
                }
            })
            .await?;
            assert_eq!(&got[..ANSWER.len()], ANSWER);
            assert!(
                got[ANSWER.len()..] == payload[..],
                "the tunnel changed the bytes"
            );
            Ok(())
        });
    }

    /// Answers every request with `size` bytes.
    fn page(size: usize) -> impl httpd::Handler {
        fictionet_test_support::handler(move |_, _| {
            http::Response::new(Bytes::from(vec![b'x'; size]))
        })
    }

    /// A client that stops reading an answer ends the run once a write has
    /// taken nothing for the write timeout.
    #[test]
    fn a_client_that_stops_reading_an_answer_stalls_the_run() {
        world(Duration::from_secs(60), |fcx| async move {
            let (server, client) = two_machines(&fcx);
            let mut listener = server.listen(80)?;
            let (finish, finished) = tokio::sync::oneshot::channel();
            fcx.spawn(move |fcx| async move {
                let conn = fcx.run(listener.accept(&fcx)).await?;
                let limits = StreamLimits {
                    idle: None,
                    write_timeout: Some(Duration::from_millis(300)),
                };
                let info = ConnInfo::new(1, conn.local_addr(), conn.peer_addr());
                let http1 = Http1::new(page(16 << 20));
                let budget = Budget::unlimited();
                let outcome = fcx.run(fictionet::run::stream(&fcx, conn, &info, http1, budget, limits, |_| {})).await;
                let _ = finish.send(outcome);
                Ok(())
            });
            let mut conn = fcx.run(client
                .connect(&fcx, SocketAddr::new(SERVER.into(), 80)))
                .await?;
            fcx.until_cancelled(conn.write_all(b"GET / HTTP/1.1\r\nHost: a.test\r\n\r\n"))
                .await?;
            let outcome = finished.await.unwrap();
            assert!(
                matches!(outcome, Ok(StreamEnd::Conn(ConnError::TimedOut))),
                "{outcome:?}"
            );
            drop(conn);
            Ok(())
        });
    }
}
