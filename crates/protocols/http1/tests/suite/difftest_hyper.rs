//! hyper 1.12.0's HTTP/1 parse and decode tests (src/proto/h1/role.rs
//! test_decoder_request, test_decoder_response, the Connection and
//! request-line tests; src/proto/h1/decode.rs, the chunk-size, early-end
//! and trailer tests) as scenarios: the input, what hyper's test says hyper
//! decides, and what our decoder decides. hyper cannot run here (its parser
//! is internal to its connection), so its side is the assertion its own
//! test makes.
//!
//! Each row says what the decoder must decide. Where that is not what
//! hyper decides, the row carries the class of the difference and the RFC
//! text that settles it: (c) the RFC lets the two differ; (d) hyper takes
//! what the grammar rules out. A row with no class must agree with hyper.

use crate::drive;

use drive::{CONFIG, Seen, Small, read, same_at_every_cut};
use fictionet_proto_http1::http1::{After, Asked, BodyKind, Config, Limits, RequestError};

/// What a reader decided about a message head.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Decision {
    /// The head is taken, with a body framed so; `keep` says whether the
    /// connection persists after the message (hyper's `keep_alive`), when
    /// the test says.
    Framed(Kind, Keep),
    /// An interim (1xx) response: the final one follows.
    Interim,
    /// The head is refused.
    Refused,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    /// No content.
    Empty,
    Length(u64),
    Chunked,
    /// Content until the close.
    UntilClose,
    /// The connection becomes a tunnel or switches protocol after the head.
    Upgrade,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Keep {
    Persists,
    Closes,
    /// hyper's test does not say.
    Unsaid,
}

use Decision::*;
use Keep::*;
use Kind::*;

/// The decoder's decision on the first head of `seen`.
fn decision(seen: &[Seen]) -> Decision {
    match seen.first() {
        Some(Seen::Request { kind, close, .. }) => {
            Framed(kind_of(*kind), if *close { Closes } else { Persists })
        }
        Some(Seen::Response {
            status,
            kind,
            after,
            ..
        }) => {
            if (100..200).contains(status) && *status != 101 {
                assert_eq!(*after, After::Next, "an interim response is followed");
                return Interim;
            }
            Framed(
                kind_of(*kind),
                if *after == After::Next {
                    Persists
                } else {
                    Closes
                },
            )
        }
        Some(Seen::Rejected(..) | Seen::RejectedResponse(_)) => Refused,
        other => panic!("no head: {other:?}"),
    }
}

fn kind_of(kind: BodyKind) -> Kind {
    match kind {
        BodyKind::None | BodyKind::Length(0) => Empty,
        BodyKind::Length(n) => Length(n),
        BodyKind::Chunked => Chunked,
        BodyKind::UntilClose => UntilClose,
        BodyKind::Tunnel | BodyKind::Switched => Upgrade,
    }
}

/// Whether `ours` is what hyper decided, where its test says.
fn agrees(ours: Decision, hyper: Decision) -> bool {
    match (ours, hyper) {
        (Framed(a, ka), Framed(b, kb)) => a == b && (kb == Unsaid || ka == kb),
        _ => ours == hyper,
    }
}

struct Row {
    test: &'static str,
    wire: &'static str,
    hyper: Decision,
    ours: Decision,
    /// The class of the difference and the RFC text, when `ours` is not
    /// what hyper decided.
    apart: Option<&'static str>,
}

const fn row(test: &'static str, wire: &'static str, hyper: Decision) -> Row {
    Row {
        test,
        wire,
        hyper,
        ours: hyper,
        apart: None,
    }
}

const fn apart(
    test: &'static str,
    wire: &'static str,
    hyper: Decision,
    ours: Decision,
    why: &'static str,
) -> Row {
    Row {
        test,
        wire,
        hyper,
        ours,
        apart: Some(why),
    }
}

/// role.rs test_decoder_request, test_parse_request,
/// test_parse_request_errors, test_parse_*_multiple_spaces_in_request_line
/// and test_parse_request_multiple_connection_headers. Each request has a
/// Host field: hyper's tests leave it out, and a server refuses an
/// HTTP/1.1 request without it (RFC 9112 3.2), which would hide the rest.
const REQUESTS: &[Row] = &[
    row(
        "test_parse_request",
        "GET /echo HTTP/1.1\r\nHost: hyper.rs\r\n\r\n",
        Framed(Empty, Unsaid),
    ),
    row(
        "test_decoder_request: no length or transfer-encoding (GET)",
        "GET / HTTP/1.1\r\nHost: h\r\n\r\n",
        Framed(Empty, Unsaid),
    ),
    row(
        "test_decoder_request: no length or transfer-encoding (POST)",
        "POST / HTTP/1.1\r\nHost: h\r\n\r\n",
        Framed(Empty, Unsaid),
    ),
    row(
        "test_decoder_request: transfer-encoding: chunked",
        "POST / HTTP/1.1\r\nHost: h\r\ntransfer-encoding: chunked\r\n\r\n",
        Framed(Chunked, Unsaid),
    ),
    apart(
        "test_decoder_request: transfer-encoding: gzip, chunked",
        "POST / HTTP/1.1\r\nHost: h\r\ntransfer-encoding: gzip, chunked\r\n\r\n",
        Framed(Chunked, Unsaid),
        Refused,
        "(c) RFC 9112 6.1: a server that receives a transfer coding it does not understand SHOULD respond 501; the decoder implements chunked only. hyper hands gzip-coded content to the application.",
    ),
    apart(
        "test_decoder_request: transfer-encoding: gzip / transfer-encoding: chunked",
        "POST / HTTP/1.1\r\nHost: h\r\ntransfer-encoding: gzip\r\ntransfer-encoding: chunked\r\n\r\n",
        Framed(Chunked, Unsaid),
        Refused,
        "(c) RFC 9112 6.1, as above: the two lines are one list (RFC 9110 5.3).",
    ),
    row(
        "test_decoder_request: content-length: 10",
        "POST / HTTP/1.1\r\nHost: h\r\ncontent-length: 10\r\n\r\n",
        Framed(Length(10), Unsaid),
    ),
    apart(
        "test_decoder_request: content-length then transfer-encoding",
        "POST / HTTP/1.1\r\nHost: h\r\ncontent-length: 10\r\ntransfer-encoding: chunked\r\n\r\n",
        Framed(Chunked, Closes),
        Refused,
        "(c) RFC 9112 6.1: a server MAY reject a request with both Content-Length and Transfer-Encoding, or process it by Transfer-Encoding alone and close the connection after; the decoder rejects, hyper processes and closes.",
    ),
    apart(
        "test_decoder_request: transfer-encoding then content-length",
        "POST / HTTP/1.1\r\nHost: h\r\ntransfer-encoding: chunked\r\ncontent-length: 10\r\n\r\n",
        Framed(Chunked, Closes),
        Refused,
        "(c) RFC 9112 6.1, as above.",
    ),
    apart(
        "test_decoder_request: gzip, content-length, chunked",
        "POST / HTTP/1.1\r\nHost: h\r\ntransfer-encoding: gzip\r\ncontent-length: 10\r\ntransfer-encoding: chunked\r\n\r\n",
        Framed(Chunked, Closes),
        Refused,
        "(c) RFC 9112 6.1, as above.",
    ),
    apart(
        "test_decoder_request: keep-alive with content-length and transfer-encoding",
        "POST / HTTP/1.1\r\nHost: h\r\nconnection: keep-alive\r\ncontent-length: 10\r\ntransfer-encoding: chunked\r\n\r\n",
        Framed(Chunked, Closes),
        Refused,
        "(c) RFC 9112 6.1, as above.",
    ),
    apart(
        "test_decoder_request: content-length: 10 twice",
        "POST / HTTP/1.1\r\nHost: h\r\ncontent-length: 10\r\ncontent-length: 10\r\n\r\n",
        Framed(Length(10), Unsaid),
        Refused,
        "(c) RFC 9110 8.6, RFC 9112 6.3 item 5: a recipient of a Content-Length list of one repeated value MAY reject the message or replace the list with the value; the decoder rejects.",
    ),
    row(
        "test_decoder_request: content-length 10 and 11",
        "POST / HTTP/1.1\r\nHost: h\r\ncontent-length: 10\r\ncontent-length: 11\r\n\r\n",
        Refused,
    ),
    row(
        "test_decoder_request: content-length: +10",
        "POST / HTTP/1.1\r\nHost: h\r\ncontent-length: +10\r\n\r\n",
        Refused,
    ),
    row(
        "test_decoder_request: transfer-encoding: gzip",
        "POST / HTTP/1.1\r\nHost: h\r\ntransfer-encoding: gzip\r\n\r\n",
        Refused,
    ),
    row(
        "test_decoder_request: transfer-encoding: chunked, gzip",
        "POST / HTTP/1.1\r\nHost: h\r\ntransfer-encoding: chunked, gzip\r\n\r\n",
        Refused,
    ),
    row(
        "test_decoder_request: transfer-encoding: chunked / afterlol",
        "POST / HTTP/1.1\r\nHost: h\r\ntransfer-encoding: chunked\r\ntransfer-encoding: afterlol\r\n\r\n",
        Refused,
    ),
    row(
        "test_decoder_request: HTTP/1.0 content-length: 10",
        "POST / HTTP/1.0\r\ncontent-length: 10\r\n\r\n",
        Framed(Length(10), Unsaid),
    ),
    // test_decoder_request's HTTP/1.0 transfer-encoding: chunked is
    // finding 2, below.
    apart(
        "test_parse_request_errors",
        "GET htt:p// HTTP/1.1\r\nHost: hyper.rs\r\n\r\n",
        Refused,
        Framed(Empty, Persists),
        "(c) RFC 3986 3, RFC 9112 3.2.2: htt:p// is an absolute-URI (scheme htt, path-rootless p//), so an absolute-form target; what a server answers for a scheme it does not serve is its own choice of status (RFC 9110 7.4), not the message syntax's. hyper's Uri refuses it.",
    ),
    row(
        "test_parse_reject_request_with_multiple_spaces_in_request_line",
        "GET  /echo  HTTP/1.1\r\nHost: hyper.rs\r\n\r\n",
        Refused,
    ),
    row(
        "test_parse_request_multiple_connection_headers: close before keep-alive",
        "GET / HTTP/1.1\r\nHost: h\r\nconnection: close\r\nconnection: keep-alive\r\n\r\n",
        Framed(Empty, Closes),
    ),
    row(
        "test_parse_request_multiple_connection_headers: keep-alive before close",
        "GET / HTTP/1.1\r\nHost: h\r\nconnection: keep-alive\r\nconnection: close\r\n\r\n",
        Framed(Empty, Closes),
    ),
    row(
        "test_parse_request_multiple_connection_headers: 1.0 keep-alive and an unrelated token",
        "GET / HTTP/1.0\r\nconnection: keep-alive\r\nconnection: foo\r\n\r\n",
        Framed(Empty, Persists),
    ),
    row(
        "test_parse_request_multiple_connection_headers: 1.0 close after keep-alive",
        "GET / HTTP/1.0\r\nconnection: keep-alive\r\nconnection: close\r\n\r\n",
        Framed(Empty, Closes),
    ),
];

/// role.rs test_parse_response, test_decoder_response,
/// test_parse_response_h09_rejected,
/// test_parse_reject_response_with_spaces_before_colons and
/// test_parse_response_multiple_connection_headers. The request asked is
/// GET unless the test names another method.
const RESPONSES: &[(Asked, Row)] = &[
    (
        Asked::Other,
        row(
            "test_parse_response",
            "HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n",
            Framed(Empty, Persists),
        ),
    ),
    (
        Asked::Other,
        row(
            "test_decoder_response: no length or transfer-encoding",
            "HTTP/1.1 200 OK\r\n\r\n",
            Framed(UntilClose, Unsaid),
        ),
    ),
    (
        Asked::Other,
        row(
            "test_decoder_response: 204",
            "HTTP/1.1 204 No Content\r\n\r\n",
            Framed(Empty, Unsaid),
        ),
    ),
    (
        Asked::Other,
        row(
            "test_decoder_response: 304",
            "HTTP/1.1 304 Not Modified\r\n\r\n",
            Framed(Empty, Unsaid),
        ),
    ),
    (
        Asked::Other,
        row(
            "test_decoder_response: content-length: 8",
            "HTTP/1.1 200 OK\r\ncontent-length: 8\r\n\r\n",
            Framed(Length(8), Unsaid),
        ),
    ),
    (
        Asked::Other,
        apart(
            "test_decoder_response: content-length: 8 twice",
            "HTTP/1.1 200 OK\r\ncontent-length: 8\r\ncontent-length: 8\r\n\r\n",
            Framed(Length(8), Unsaid),
            Refused,
            "(c) RFC 9110 8.6, RFC 9112 6.3 item 5: a recipient MAY reject a Content-Length list of one repeated value or replace it with the value.",
        ),
    ),
    (
        Asked::Other,
        row(
            "test_decoder_response: content-length 8 and 9",
            "HTTP/1.1 200 OK\r\ncontent-length: 8\r\ncontent-length: 9\r\n\r\n",
            Refused,
        ),
    ),
    (
        Asked::Other,
        row(
            "test_decoder_response: content-length: +8",
            "HTTP/1.1 200 OK\r\ncontent-length: +8\r\n\r\n",
            Refused,
        ),
    ),
    (
        Asked::Other,
        row(
            "test_decoder_response: transfer-encoding: chunked",
            "HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n",
            Framed(Chunked, Unsaid),
        ),
    ),
    (
        Asked::Other,
        row(
            "test_decoder_response: transfer-encoding not chunked is close-delimited",
            "HTTP/1.1 200 OK\r\ntransfer-encoding: yolo\r\n\r\n",
            Framed(UntilClose, Unsaid),
        ),
    ),
    (
        Asked::Other,
        apart(
            "test_decoder_response: content-length and transfer-encoding",
            "HTTP/1.1 200 OK\r\ncontent-length: 10\r\ntransfer-encoding: chunked\r\n\r\n",
            Framed(Chunked, Unsaid),
            Refused,
            "(c) RFC 9112 6.3 item 3: Transfer-Encoding overrides Content-Length, and such a message ought to be handled as an error; the client refuses it, hyper reads it chunked.",
        ),
    ),
    (
        Asked::Head,
        row(
            "test_decoder_response: HEAD with content-length",
            "HTTP/1.1 200 OK\r\ncontent-length: 8\r\n\r\n",
            Framed(Empty, Unsaid),
        ),
    ),
    (
        Asked::Connect,
        row(
            "test_decoder_response: CONNECT 200",
            "HTTP/1.1 200 OK\r\n\r\n",
            Framed(Upgrade, Closes),
        ),
    ),
    (
        Asked::Connect,
        row(
            "test_decoder_response: CONNECT 400",
            "HTTP/1.1 400 Bad Request\r\n\r\n",
            Framed(UntilClose, Unsaid),
        ),
    ),
    (
        Asked::Other,
        row(
            "test_decoder_response: 100 Continue",
            "HTTP/1.1 100 Continue\r\n\r\n",
            Interim,
        ),
    ),
    (
        Asked::Other,
        row(
            "test_decoder_response: 103 Early Hints",
            "HTTP/1.1 103 Early Hints\r\n\r\n",
            Interim,
        ),
    ),
    (
        Asked::Other,
        row(
            "test_decoder_response: 101",
            "HTTP/1.1 101 Switching Protocols\r\n\r\n",
            Framed(Upgrade, Closes),
        ),
    ),
    (
        Asked::Other,
        row(
            "test_decoder_response: HTTP/1.0 200",
            "HTTP/1.0 200 OK\r\n\r\n",
            Framed(UntilClose, Unsaid),
        ),
    ),
    // test_decoder_response's HTTP/1.0 transfer-encoding: chunked is
    // finding 2, below.
    (
        Asked::Other,
        row(
            "test_decoder_response: 1.1 keep-alive is the default",
            "HTTP/1.1 200 OK\r\ncontent-length: 0\r\n\r\n",
            Framed(Empty, Persists),
        ),
    ),
    (
        Asked::Other,
        row(
            "test_decoder_response: connection: foo, close, bar",
            "HTTP/1.1 200 OK\r\ncontent-length: 0\r\nconnection: foo, close, bar\r\n\r\n",
            Framed(Empty, Closes),
        ),
    ),
    (
        Asked::Other,
        row(
            "test_decoder_response: 1.0 closes by default",
            "HTTP/1.0 200 OK\r\ncontent-length: 0\r\n\r\n",
            Framed(Empty, Closes),
        ),
    ),
    (
        Asked::Other,
        row(
            "test_decoder_response: 1.0 connection: foo, keep-alive, bar",
            "HTTP/1.0 200 OK\r\ncontent-length: 0\r\nconnection: foo, keep-alive, bar\r\n\r\n",
            Framed(Empty, Persists),
        ),
    ),
    (
        Asked::Other,
        row(
            "test_parse_response_multiple_connection_headers: close before keep-alive",
            "HTTP/1.1 200 OK\r\ncontent-length: 0\r\nconnection: close\r\nconnection: keep-alive\r\n\r\n",
            Framed(Empty, Closes),
        ),
    ),
    (
        Asked::Other,
        row(
            "test_parse_response_multiple_connection_headers: keep-alive before close",
            "HTTP/1.1 200 OK\r\ncontent-length: 0\r\nconnection: keep-alive\r\nconnection: close\r\n\r\n",
            Framed(Empty, Closes),
        ),
    ),
    (
        Asked::Other,
        row(
            "test_parse_response_multiple_connection_headers: 1.0 keep-alive and foo",
            "HTTP/1.0 200 OK\r\ncontent-length: 0\r\nconnection: keep-alive\r\nconnection: foo\r\n\r\n",
            Framed(Empty, Persists),
        ),
    ),
    (
        Asked::Other,
        row(
            "test_parse_response_multiple_connection_headers: 1.0 close after keep-alive",
            "HTTP/1.0 200 OK\r\ncontent-length: 0\r\nconnection: keep-alive\r\nconnection: close\r\n\r\n",
            Framed(Empty, Closes),
        ),
    ),
    (
        Asked::Other,
        row(
            "test_parse_response_h09_rejected",
            "Baguettes are super delicious, don't you agree?\r\n\r\n",
            Refused,
        ),
    ),
    (
        Asked::Other,
        row(
            "test_parse_reject_response_with_spaces_before_colons",
            "HTTP/1.1 200 OK\r\nAccess-Control-Allow-Credentials : true\r\n\r\n",
            Refused,
        ),
    ),
];

fn check(row: &Row, ours: Decision, failures: &mut Vec<String>) {
    let agreed = agrees(ours, row.hyper);
    let classified = row.apart.is_some() != agreed;
    if !agrees(ours, row.ours) || !classified {
        failures.push(format!(
            "{}\n  hyper {:?}\n  row   {:?} {:?}\n  ours  {ours:?}",
            row.test, row.hyper, row.ours, row.apart
        ));
    }
}

#[test]
fn hyper_requests_decide_as_hyper_or_as_listed() {
    let mut failures = Vec::new();
    for row in REQUESTS {
        let seen = same_at_every_cut(row.wire.as_bytes(), None, false);
        check(row, decision(&seen), &mut failures);
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn hyper_responses_decide_as_hyper_or_as_listed() {
    let mut failures = Vec::new();
    for (asked, row) in RESPONSES {
        let seen = same_at_every_cut(row.wire.as_bytes(), Some(&[*asked]), false);
        check(row, decision(&seen), &mut failures);
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// What a reader made of a chunked body.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Body {
    /// The content, and whether the body ended.
    Read(Vec<u8>, bool),
    /// The content read before the body broke.
    Broken(Vec<u8>),
}

fn body(seen: &[Seen]) -> Body {
    let mut content = Vec::new();
    for event in &seen[1..] {
        match event {
            Seen::Content(c) => content.extend_from_slice(c),
            Seen::End(_) => return Body::Read(content, true),
            Seen::Broken(_) => return Body::Broken(content),
            Seen::Stop(..) => {}
            other => panic!("{other:?}"),
        }
    }
    Body::Read(content, false)
}

/// What a server's decoder set up with `config` reports for `wire`, the
/// same at every cut.
fn server_with(config: Config, wire: &[u8]) -> Vec<Seen> {
    let run = |pieces: &[&[u8]]| {
        let mut decoder = Small::server(config).expect("limits that fit");
        read(&mut decoder, pieces, None, false)
    };
    let whole = run(&[wire]);
    for cut in 1..wire.len() {
        let (left, right) = wire.split_at(cut);
        assert_eq!(run(&[left, right]), whole, "cut at {cut}");
    }
    whole
}

const CHUNKED: &str = "POST / HTTP/1.1\r\nHost: h\r\nTransfer-Encoding: chunked\r\n\r\n";

/// decode.rs test_read_chunk_size: each chunk-size line, what hyper reads
/// from it (the size, or an error), and what the decoder must do; the row
/// has the RFC text where the two part ways. The decoder reads the line
/// in a request body, followed by as much content and the last chunk.
/// Each row: the line, hyper's size, the decoder's size (`None`: refused),
/// and the class and RFC text where they differ.
type ChunkRow = (&'static str, Option<u64>, Option<u64>, Option<&'static str>);

const CHUNK_SIZES: &[ChunkRow] = &[
    ("1\r\n", Some(1), Some(1), None),
    ("01\r\n", Some(1), Some(1), None),
    ("0\r\n", Some(0), Some(0), None),
    ("00\r\n", Some(0), Some(0), None),
    ("A\r\n", Some(10), Some(10), None),
    ("a\r\n", Some(10), Some(10), None),
    ("Ff\r\n", Some(255), Some(255), None),
    (
        "Ff   \r\n",
        Some(255),
        None,
        Some(
            "(d) RFC 9112 7.1: chunk = chunk-size [ chunk-ext ] CRLF, and chunk-ext starts with BWS \";\"; whitespace with no extension after it is outside the grammar. hyper skips it.",
        ),
    ),
    ("F\rF", None, None, None),
    ("\r\n\r\n", None, None, None),
    ("\r\n", None, None, None),
    ("X\r\n", None, None, None),
    ("1X\r\n", None, None, None),
    ("-\r\n", None, None, None),
    ("-1\r\n", None, None, None),
    ("1;extension\r\n", Some(1), Some(1), None),
    (
        "a;ext name=value\r\n",
        Some(10),
        None,
        Some(
            "(d) RFC 9112 7.1.1: chunk-ext-name is a token, followed by BWS \"=\" or the next \";\"; \"ext name\" is two tokens. hyper skips extensions without reading them.",
        ),
    ),
    ("1;extension;extension2\r\n", Some(1), Some(1), None),
    (
        "1;;;  ;\r\n",
        Some(1),
        None,
        Some(
            "(d) RFC 9112 7.1.1: each \";\" is followed by a chunk-ext-name, a token of at least one tchar. hyper skips extensions without reading them.",
        ),
    ),
    ("2; extension...\r\n", Some(2), Some(2), None),
    ("3   ; extension=123\r\n", Some(3), Some(3), None),
    (
        "3   ;\r\n",
        Some(3),
        None,
        Some("(d) RFC 9112 7.1.1: a \";\" with no chunk-ext-name after it, as above."),
    ),
    (
        "3   ;   \r\n",
        Some(3),
        None,
        Some("(d) RFC 9112 7.1.1: a \";\" with no chunk-ext-name after it, as above."),
    ),
    ("1 invalid extension\r\n", None, None, None),
    ("1 A\r\n", None, None, None),
    ("1;reject\nnewlines\r\n", None, None, None),
    ("f0000000000000003\r\n", None, None, None),
];

#[test]
fn hyper_chunk_sizes_decide_as_hyper_or_as_listed() {
    let mut failures = Vec::new();
    for (line, hyper, ours_expected, why) in CHUNK_SIZES {
        let mut wire = format!("{CHUNKED}{line}");
        if let Some(size) = ours_expected {
            let size = usize::try_from(*size).expect("a small size");
            if size > 0 {
                wire.push_str(&"x".repeat(size));
                wire.push_str("\r\n0\r\n");
            }
            wire.push_str("\r\n");
        }
        let seen = same_at_every_cut(wire.as_bytes(), None, false);
        let ours = match body(&seen) {
            Body::Read(content, true) => Some(content.len() as u64),
            Body::Read(..) => panic!("{line:?}: the body did not end: {seen:?}"),
            Body::Broken(_) => None,
        };
        let classified = why.is_some() == (hyper != ours_expected);
        if ours != *ours_expected || !classified {
            failures.push(format!(
                "{line:?}: hyper {hyper:?}, row {ours_expected:?} {why:?}, ours {ours:?}"
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// The early ends of decode.rs: a body cut short by the end of the stream
/// is an error for hyper, and for the decoder a body that never ends.
#[test]
fn a_body_cut_short_by_the_close_does_not_end() {
    for (head, body_octets, content) in [
        // test_read_sized_early_eof
        (
            "POST / HTTP/1.1\r\nHost: h\r\nContent-Length: 10\r\n\r\n",
            "foo bar",
            "foo bar",
        ),
        // test_read_chunked_early_eof
        (CHUNKED, "9\r\nfoo bar", "foo bar"),
        // "F" and "1;no CRLF" of test_read_chunk_size
        (CHUNKED, "F", ""),
        (CHUNKED, "1;no CRLF", ""),
    ] {
        let wire = format!("{head}{body_octets}");
        let seen = same_at_every_cut(wire.as_bytes(), None, true);
        match body(&seen) {
            Body::Read(read, false) | Body::Broken(read) => {
                assert_eq!(read, content.as_bytes(), "{body_octets:?}: {seen:?}");
            }
            Body::Read(_, true) => panic!("{body_octets:?} ended: {seen:?}"),
        }
        assert!(
            matches!(seen.last(), Some(Seen::Stop(After::Close, _))),
            "{body_octets:?}: {seen:?}"
        );
    }
}

/// The other chunked bodies of decode.rs.
#[test]
fn hyper_chunked_bodies_read_as_hyper_reads_them() {
    let cases: &[(&str, Body)] = &[
        // test_read_chunked_single_read: the last chunk's line is there,
        // the empty line that ends the trailer section is not.
        (
            "10\r\n1234567890abcdef\r\n0\r\n",
            Body::Read(b"1234567890abcdef".to_vec(), false),
        ),
        // test_read_chunked_after_eof
        (
            "10\r\n1234567890abcdef\r\n0\r\n\r\n",
            Body::Read(b"1234567890abcdef".to_vec(), true),
        ),
        // test_read_chunked_with_missing_zero_digit
        ("1\r\nZ\r\n\r\n\r\n", Body::Broken(b"Z".to_vec())),
        // test_read_chunked_trailer_with_missing_lf
        (
            "10\r\n1234567890abcdef\r\n0\r\nbad\r\r\n",
            Body::Broken(b"1234567890abcdef".to_vec()),
        ),
    ];
    for (octets, expected) in cases {
        let wire = format!("{CHUNKED}{octets}");
        let seen = same_at_every_cut(wire.as_bytes(), None, false);
        assert_eq!(&body(&seen), expected, "{octets:?}: {seen:?}");
    }
}

/// decode.rs test_decode_trailers and
/// test_decode_trailers_preserves_duplicate_values: the trailer fields as
/// they came, in order, duplicates kept.
#[test]
fn trailer_fields_are_kept_in_order_with_duplicates() {
    let cases: &[(&str, &[(&str, &str)])] = &[
        (
            "Expires: Wed, 21 Oct 2015 07:28:00 GMT\r\nX-Stream-Error: failed to decode\r\n\r\n",
            &[
                ("Expires", "Wed, 21 Oct 2015 07:28:00 GMT"),
                ("X-Stream-Error", "failed to decode"),
            ],
        ),
        (
            "X-Trace: first\r\nX-Trace: second\r\n\r\n",
            &[("X-Trace", "first"), ("X-Trace", "second")],
        ),
    ];
    for (trailers, expected) in cases {
        let wire = format!("{CHUNKED}3\r\nabc\r\n0\r\n{trailers}");
        // A trailer section larger than the shared driver's 64-octet limit.
        let config = Config {
            limits: Limits {
                max_trailer: 256,
                ..CONFIG.limits
            },
            ..CONFIG
        };
        let seen = server_with(config, wire.as_bytes());
        let end = seen
            .iter()
            .find_map(|s| match s {
                Seen::End(fields) => Some(fields.clone()),
                _ => None,
            })
            .unwrap_or_else(|| panic!("{trailers:?}: {seen:?}"));
        let expected: Vec<(Vec<u8>, Vec<u8>)> = expected
            .iter()
            .map(|(n, v)| (n.as_bytes().to_vec(), v.as_bytes().to_vec()))
            .collect();
        assert_eq!(end, expected);
    }
}

/// decode.rs test_trailer_max_headers_* and test_trailer_max_header_size_*:
/// a trailer section over the reader's limit is refused, and one at the
/// limit is read. The limit here is on the section's octets (RFC 9110 5.4
/// lets a recipient set it); hyper counts fields and octets.
#[test]
fn a_trailer_section_over_the_limit_is_refused_and_one_at_it_is_read() {
    let lines = |n: usize, width: usize| -> String {
        (0..n)
            .map(|i| format!("trailer{i}: {}\r\n", "x".repeat(width)))
            .collect()
    };
    let at_limit = lines(10, 2);
    // The section's octets with its empty line.
    let limit = at_limit.len() + 2;
    let config = Config {
        limits: Limits {
            max_trailer: limit,
            ..CONFIG.limits
        },
        ..CONFIG
    };
    for (trailers, over) in [
        (at_limit.clone(), false),
        (lines(11, 2), true),
        (format!("huge_trailer: {}\r\n", "x".repeat(limit)), true),
    ] {
        let wire = format!("{CHUNKED}10\r\n1234567890abcdef\r\n0\r\n{trailers}\r\n");
        let seen = server_with(config, wire.as_bytes());
        match body(&seen) {
            Body::Read(content, true) if !over => assert_eq!(content, b"1234567890abcdef"),
            Body::Broken(content) if over => {
                assert_eq!(content, b"1234567890abcdef");
                assert!(seen.contains(&Seen::Broken(RequestError::TrailerTooLarge)));
            }
            other => panic!("{over}: {other:?}: {seen:?}"),
        }
    }
}

/// RFC 9112 6.1: a server or client that receives an HTTP/1.0 message with
/// Transfer-Encoding "MUST treat the message as if the framing is faulty,
/// even if a Content-Length is present, and close the connection after
/// processing the message". Checks that `seen` holds one message, decided
/// and then stopped with the connection closing: nothing after it on the
/// connection is read as a message.
fn processed_then_closed(seen: &[Seen]) {
    let heads = seen
        .iter()
        .filter(|event| {
            matches!(
                event,
                Seen::Request { .. }
                    | Seen::Rejected(..)
                    | Seen::Response { .. }
                    | Seen::RejectedResponse(_)
            )
        })
        .count();
    assert_eq!(heads, 1, "one message: {seen:?}");
    assert_eq!(
        seen.last(),
        Some(&Seen::Stop(After::Close, 0)),
        "the connection closes after it: {seen:?}"
    );
}

/// What follows each HTTP/1.0 message below on its connection: a message
/// that would be read if the connection persisted.
const NEXT_REQUEST: &str = "GET /next HTTP/1.1\r\nHost: h\r\n\r\n";
const NEXT_RESPONSE: &str = "HTTP/1.1 204 No Content\r\n\r\n";

/// Finding 2, request side, settled by RFC 9112 6.1 (class (c)):
/// test_decoder_request's "1.0 doesn't understand chunked". hyper refuses
/// the request; 6.1 asks that the message be processed and the connection
/// closed after it. The decoder processes it, by its Transfer-Encoding, and
/// says the server closes after its response (`RequestHead::close`,
/// `closeRequired`): the server reads nothing after it as a request (the
/// HTTP/1 engine discards what follows a request it must close after). With
/// a Content-Length as well the decoder refuses the request, which 6.1 lets
/// a server do with both fields, and stops: the request after it is not
/// read.
#[test]
fn an_http_10_request_with_transfer_encoding_is_processed_and_the_connection_closes() {
    let wire = format!(
        "POST / HTTP/1.0\r\ntransfer-encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\n{NEXT_REQUEST}"
    );
    let seen = same_at_every_cut(wire.as_bytes(), None, false);
    assert_eq!(decision(&seen), Framed(Chunked, Closes), "{seen:?}");
    assert_eq!(body(&seen), Body::Read(b"abc".to_vec(), true), "{seen:?}");

    let wire = format!(
        "POST / HTTP/1.0\r\ntransfer-encoding: chunked\r\ncontent-length: 3\r\n\r\nabc{NEXT_REQUEST}"
    );
    let seen = same_at_every_cut(wire.as_bytes(), None, false);
    assert_eq!(decision(&seen), Refused, "{seen:?}");
    processed_then_closed(&seen);
}

/// Finding 2, response side, settled by RFC 9112 6.1 (class (c)):
/// test_decoder_response's "1.0 doesn't understand chunked". hyper refuses
/// the response; 6.1 asks that the message be processed and the connection
/// closed after it. The decoder reads the response, by its
/// Transfer-Encoding, and closes: the response after it is not read, even
/// with a request outstanding for it.
#[test]
fn an_http_10_response_with_transfer_encoding_is_processed_and_the_connection_closes() {
    let wire = format!(
        "HTTP/1.0 200 OK\r\ntransfer-encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\n{NEXT_RESPONSE}"
    );
    let asked = [Asked::Other, Asked::Other];
    let seen = same_at_every_cut(wire.as_bytes(), Some(&asked), false);
    assert_eq!(decision(&seen), Framed(Chunked, Closes), "{seen:?}");
    assert_eq!(body(&seen), Body::Read(b"abc".to_vec(), true), "{seen:?}");
    processed_then_closed(&seen);
}
