//! Ambiguous framing and malformed heads are refused for the reason the
//! spec gives (`RequestErrorAt`), wherever the stream is cut, and nothing
//! after a refused head is read as a request.

use crate::drive;

use drive::{LIMITS, Seen, same_at_every_cut, server};
use fictionet_proto_http1::http1::{After, Asked, BodyKind, Form, FramingError, RequestError};

/// A request to smuggle behind a head whose framing a lenient reader might
/// take differently.
const HIDDEN: &str = "GET /hidden HTTP/1.1\r\nHost: hidden\r\n\r\n";

fn refused(wire: &[u8]) -> (RequestError, Vec<u8>) {
    let seen = same_at_every_cut(wire, None, false);
    match seen.as_slice() {
        [Seen::Rejected(error, method), Seen::Stop(After::Close, _)] => (*error, method.clone()),
        other => panic!("{:?}: {other:?}", String::from_utf8_lossy(wire)),
    }
}

#[test]
fn ambiguous_or_malformed_framing_is_refused() {
    use FramingError::*;
    use RequestError::*;
    let cases = [
        // RFC 9112 6.3 item 5; RFC 9110 8.6.
        (
            "Content-Length: 1\r\nContent-Length: 2",
            Framing(InvalidContentLength),
        ),
        ("Content-Length: 1, 2", Framing(InvalidContentLength)),
        ("Content-Length: +1", Framing(InvalidContentLength)),
        ("Content-Length: 1 0", Framing(InvalidContentLength)),
        ("Content-Length: ", Framing(InvalidContentLength)),
        ("Content-Length: ,", Framing(InvalidContentLength)),
        ("Content-Length: 0x10", Framing(InvalidContentLength)),
        // One repeated value: the strict recipient refuses it.
        (
            "Content-Length: 0\r\nContent-Length: 0",
            Framing(RepeatedCl),
        ),
        ("Content-Length: 7, 007", Framing(RepeatedCl)),
        ("Content-Length: 3 ,\t3,", Framing(RepeatedCl)),
        (
            "Content-Length: 18446744073709551616, 018446744073709551616",
            Framing(RepeatedCl),
        ),
        // RFC 9112 6.1, 6.3 item 3.
        (
            "Transfer-Encoding: chunked\r\nContent-Length: 0",
            Framing(BothClTe),
        ),
        (
            "Content-Length: 0\r\nTransfer-Encoding: chunked",
            Framing(BothClTe),
        ),
        // RFC 9112 6.3 item 4.
        (
            "Transfer-Encoding: chunked, gzip",
            Framing(TeNotChunkedFinal),
        ),
        ("Transfer-Encoding: gzip", Framing(TeNotChunkedFinal)),
        ("Transfer-Encoding: ", Framing(TeNotChunkedFinal)),
        (
            "Transfer-Encoding: chunked\r\nTransfer-Encoding: identity",
            Framing(TeNotChunkedFinal),
        ),
        (
            "Transfer-Encoding: chunked;",
            Framing(InvalidTransferEncoding),
        ),
        (
            "Transfer-Encoding: chunked;q",
            Framing(InvalidTransferEncoding),
        ),
        (
            "Transfer-Encoding: chunked chunked",
            Framing(InvalidTransferEncoding),
        ),
        (
            "Transfer-Encoding: gzip;a=\"\r\nTransfer-Encoding: chunked",
            Framing(InvalidTransferEncoding),
        ),
        // RFC 9112 6.1, 7.1.
        ("Transfer-Encoding: gzip, chunked", UnknownCoding),
        ("Transfer-Encoding: chunked;foo=bar", ChunkedParams),
        // RFC 9112 5.1, 5.2, 2.2.
        ("Transfer-Encoding : chunked", WsBeforeColon),
        ("Content-Length: 0\r\n\tContent-Length: 8", ObsFold),
        ("X: a\rb", Malformed),
        ("X: a\0b", Malformed),
        ("X y: z", Malformed),
        (": z", Malformed),
        // RFC 9112 3.2.
        ("Host: duplicate", Host),
    ];
    for (fields, error) in cases {
        let wire = format!("POST / HTTP/1.1\r\nHost: example\r\n{fields}\r\n\r\n0\r\n\r\n{HIDDEN}");
        assert_eq!(
            refused(wire.as_bytes()),
            (error, b"POST".to_vec()),
            "{fields:?}"
        );
    }
    // The size of a refused Content-Length is beside the point: the content
    // is more than the reader takes (RFC 9110 15.5.14).
    let wire = format!(
        "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 18446744073709551616\r\n\r\n{HIDDEN}"
    );
    assert_eq!(refused(wire.as_bytes()).0, ContentTooLarge);
}

#[test]
fn a_quoted_string_may_cross_transfer_encoding_lines() {
    // The lines of one field are one value, joined by commas (RFC 9110
    // 5.3): a quoted parameter value can hold the joining comma.
    let wire = b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: br;a=\"x\r\nTransfer-Encoding: y\", chunked\r\n\r\n0\r\n\r\n";
    assert_eq!(refused(wire).0, RequestError::UnknownCoding);
}

#[test]
fn chunked_applied_twice_is_framed_by_the_last_coding() {
    let wire = b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked, chunked\r\n\r\n3\r\n0\r\n\r\n0\r\n\r\n";
    let seen = same_at_every_cut(wire, None, false);
    assert!(
        matches!(
            seen[0],
            Seen::Request {
                kind: BodyKind::Chunked,
                ..
            }
        ),
        "{seen:?}"
    );
    // The inner chunked coding is still on the content.
    assert_eq!(seen[1], Seen::Content(b"0\r\n".to_vec()));
    assert_eq!(seen[3], Seen::Stop(After::Next, wire.len()));
}

#[test]
fn malformed_request_lines_targets_and_hosts_are_refused() {
    use RequestError::*;
    let cases: [(&[u8], RequestError, &[u8]); 21] = [
        (b"GET / HTTP/1.1\r\n\r\n", Host, b"GET"),
        (b"GET / HTTP/1.1\r\nHost: [1::2::3]\r\n\r\n", Host, b"GET"),
        (b"GET / HTTP/1.1\r\nHost: a:b\r\n\r\n", Host, b"GET"),
        (b"GET / HTTP/1.1\r\nHost: a b\r\n\r\n", Host, b"GET"),
        (b"GET / HTTP/1.1\r\nHost: a/b\r\n\r\n", Host, b"GET"),
        (b"GET / HTTP/1.1\r\nHost: %zz\r\n\r\n", Host, b"GET"),
        (b"GET / HTTP/1.1\r\nHost: [v1.x\r\n\r\n", Host, b"GET"),
        (
            b"CONNECT /path HTTP/1.1\r\nHost: example\r\n\r\n",
            BadRequestLine,
            b"CONNECT",
        ),
        (
            b"CONNECT example HTTP/1.1\r\nHost: example\r\n\r\n",
            BadRequestLine,
            b"CONNECT",
        ),
        (
            b"CONNECT example: HTTP/1.1\r\nHost: example\r\n\r\n",
            ConnectPort,
            b"CONNECT",
        ),
        (
            b"CONNECT example:65536 HTTP/1.1\r\nHost: example\r\n\r\n",
            ConnectPort,
            b"CONNECT",
        ),
        (
            b"GET * HTTP/1.1\r\nHost: example\r\n\r\n",
            BadRequestLine,
            b"GET",
        ),
        (
            b"GET http:///path HTTP/1.1\r\nHost: example\r\n\r\n",
            HttpEmptyHost,
            b"GET",
        ),
        (
            b"GET HTTPS:path HTTP/1.1\r\nHost: example\r\n\r\n",
            HttpEmptyHost,
            b"GET",
        ),
        (
            b"GET http://u@h/ HTTP/1.1\r\nHost: h\r\n\r\n",
            Userinfo,
            b"GET",
        ),
        (
            b"GET /#fragment HTTP/1.1\r\nHost: example\r\n\r\n",
            BadRequestLine,
            b"GET",
        ),
        (
            b"GET /%4 HTTP/1.1\r\nHost: example\r\n\r\n",
            BadRequestLine,
            b"GET",
        ),
        (
            b"GET  / HTTP/1.1\r\nHost: example\r\n\r\n",
            BadRequestLine,
            b"",
        ),
        (
            b"GET / HTTP/1.1 \r\nHost: example\r\n\r\n",
            BadRequestLine,
            b"",
        ),
        (
            b"GET / http/1.1\r\nHost: example\r\n\r\n",
            BadRequestLine,
            b"",
        ),
        (
            b"GET / HTTP/2.0\r\nHost: example\r\n\r\n",
            VersionNotSupported,
            b"GET",
        ),
    ];
    for (wire, error, method) in cases {
        assert_eq!(
            refused(wire),
            (error, method.to_vec()),
            "{:?}",
            String::from_utf8_lossy(wire)
        );
    }
    // With a method other than CONNECT, "example:80" is an absolute-form
    // target: the scheme "example" and the path "80" (RFC 3986 3). It has
    // no authority, so the host information is empty (RFC 9112 3.2.2).
    let seen = same_at_every_cut(
        b"GET example:80 HTTP/1.1\r\nHost: example\r\n\r\n",
        None,
        false,
    );
    assert!(
        matches!(&seen[0], Seen::Request { form: Form::Absolute, host_info: Some(info), .. } if info.is_empty()),
        "{seen:?}"
    );
    // An LF with no CR ends no line, so no head can follow (RFC 9112 2.2).
    for wire in [
        &b"GET / HTTP/1.1\nHost: example\r\n\r\n"[..],
        b"GET / HTTP/1.1\r\nHost: example\n\r\n",
        b"GET / HTTP/1.1\r\nHost: example\r\n\n",
    ] {
        assert_eq!(
            refused(wire).0,
            Malformed,
            "{:?}",
            String::from_utf8_lossy(wire)
        );
    }
}

#[test]
fn a_malformed_chunked_body_is_broken_and_what_follows_is_not_read() {
    use RequestError::*;
    let head = "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n";
    let cases = [
        ("1\r\nxX\n0\r\n\r\n", BadChunked),
        ("1\nx\r\n0\r\n\r\n", BadChunked),
        ("g\r\n", BadChunked),
        ("\r\n", BadChunked),
        ("1;\r\nx\r\n0\r\n\r\n", BadChunked),
        ("1;foo=\"unterminated\r\nx\r\n0\r\n\r\n", BadChunked),
        ("1 x\r\nx\r\n0\r\n\r\n", BadChunked),
        ("0\r\nBad Trailer\r\n\r\n", BadChunked),
        ("0\r\nA : b\r\n\r\n", BadChunked),
        ("0\r\nA: b\r\n c\r\n\r\n", ObsFold),
        ("ffffffffffffffffff\r\n", ContentTooLarge),
        ("100001\r\n", ContentTooLarge),
    ];
    for (body, error) in cases {
        let wire = format!("{head}{body}{HIDDEN}");
        let seen = same_at_every_cut(wire.as_bytes(), None, false);
        let broken = seen
            .iter()
            .position(|event| matches!(event, Seen::Broken(_)));
        let Some(at) = broken else {
            panic!("{body:?}: {seen:?}");
        };
        assert_eq!(seen[at], Seen::Broken(error), "{body:?}");
        assert!(matches!(seen[at + 1], Seen::Stop(After::Close, _)));
        assert_eq!(seen.len(), at + 2, "{body:?}: {seen:?}");
    }
}

#[test]
fn the_size_limits_are_enforced_on_an_unfinished_head() {
    use RequestError::*;
    let long = |n: usize| "a".repeat(n);
    // RFC 9112 3: a target over the limit is answered 414, a method over it
    // 501, at the octet that passes the limit. The request-line has not
    // ended there, so no method is reported.
    let target = format!(
        "GET /{} HTTP/1.1\r\nHost: a\r\n\r\n",
        long(LIMITS.max_target)
    );
    assert_eq!(refused(target.as_bytes()), (TargetTooLong, Vec::new()));
    let method = format!(
        "{} / HTTP/1.1\r\nHost: a\r\n\r\n",
        long(LIMITS.max_method + 1)
    );
    assert_eq!(refused(method.as_bytes()).0, MethodTooLong);
    let endless = format!("GET /{}", long(4 * LIMITS.max_target));
    assert_eq!(refused(endless.as_bytes()), (TargetTooLong, Vec::new()));
    let endless = long(4 * LIMITS.max_target);
    assert_eq!(refused(endless.as_bytes()), (MethodTooLong, Vec::new()));
    // A first word over the method limit that is no token up to the octet
    // that passed it is no method: every request-line the octets can become
    // is invalid, a 400 that comes before the optional 501 (RFC 9112 2.2, 3;
    // `RequestErrorAt`). This was answered `MethodTooLong`.
    let no_token = format!(
        "{}<{} / HTTP/1.1\r\nHost: a\r\n\r\n",
        long(LIMITS.max_method - 1),
        long(4)
    );
    assert_eq!(refused(no_token.as_bytes()), (BadRequestLine, Vec::new()));
    let no_token = format!("{}\r{}", long(LIMITS.max_method), long(4));
    assert_eq!(refused(no_token.as_bytes()), (BadRequestLine, Vec::new()));
    // A token up to that octet settles it as a method too long, whatever
    // follows.
    let late = format!(
        "{}< / HTTP/1.1\r\nHost: a\r\n\r\n",
        long(LIMITS.max_method + 1)
    );
    assert_eq!(refused(late.as_bytes()).0, MethodTooLong);
    let endless = format!("GET / HTTP/1.1{}", long(4 * LIMITS.max_target));
    assert_eq!(refused(endless.as_bytes()), (BadRequestLine, Vec::new()));
    // RFC 9110 5.4: the header section, and each field line.
    let fields = format!("X: {}\r\n", long(40)).repeat(8);
    let section = format!("GET / HTTP/1.1\r\nHost: a\r\n{fields}\r\n");
    assert_eq!(
        refused(section.as_bytes()),
        (HeaderTooLarge, b"GET".to_vec())
    );
    let line = format!(
        "GET / HTTP/1.1\r\nHost: a\r\nX: {}",
        long(LIMITS.max_field_line)
    );
    assert_eq!(refused(line.as_bytes()), (HeaderTooLarge, b"GET".to_vec()));
    // An error with an exact status comes before the 4xx of the limit
    // (`ErrorExactStatus`).
    let both = format!("GET / HTTP/1.1\r\nHost : a\r\n{fields}\r\n");
    assert_eq!(refused(both.as_bytes()), (WsBeforeColon, b"GET".to_vec()));
    // A long second word is a target too long only after a method.
    let endless = format!("G@T /{}", long(4 * LIMITS.max_target));
    assert_eq!(refused(endless.as_bytes()), (BadRequestLine, Vec::new()));
    let endless = format!("GET /\ra{}", long(4 * LIMITS.max_target));
    assert_eq!(refused(endless.as_bytes()), (BadRequestLine, Vec::new()));
    // What the words rule out comes before an LF with no CR after them.
    let wire = format!("GET /{}\nHost: a\r\n\r\n", long(LIMITS.max_target));
    assert_eq!(refused(wire.as_bytes()), (TargetTooLong, Vec::new()));
    assert_eq!(
        refused(b"GET / HTTP/1.1xxxx\nHost: a\r\n\r\n"),
        (BadRequestLine, Vec::new())
    );
    // An LF with no CR before it that passes the header limit: the limit,
    // whatever the lines before it hold.
    let filler = format!("Y: {}\r\n", long(100)).repeat(2);
    let wire = format!("GET / HTTP/1.1\r\nHost : a\r\n{filler}X: {}\n", long(33));
    assert_eq!(wire.len() - 16, LIMITS.max_header + 1);
    assert_eq!(refused(wire.as_bytes()), (HeaderTooLarge, b"GET".to_vec()));
    // A head just within every limit is read.
    let value = long(LIMITS.max_field_line - 3);
    let within = format!(
        "GET /{} HTTP/1.1\r\nX: {value}\r\nHost: a\r\n{}\r\n",
        long(LIMITS.max_target - 1),
        format!("Y: {}\r\n", long(20)).repeat(4)
    );
    let section = within.len() - within.find("\r\n").expect("a request-line") - 2;
    assert!(section <= LIMITS.max_header);
    let seen = server(&[within.as_bytes()], false);
    assert!(matches!(seen[0], Seen::Request { .. }), "{seen:?}");
}

/// The longest response head a client reads: a status-line as long as the
/// longest request-line within the limits, its CRLF, and a header section
/// of `max_header` octets.
const MAX_RESPONSE: usize = LIMITS.max_method + LIMITS.max_target + 10 + 2 + LIMITS.max_header;

#[test]
fn a_client_gives_up_on_a_response_head_past_its_limit() {
    // A head that is not over after `MAX_RESPONSE` octets is dropped and
    // the connection closed (RFC 9112 9.5).
    let fields = format!("X: {}\r\n", "a".repeat(40)).repeat(8);
    for wire in [
        format!("HTTP/1.1 200 OK\r\n{fields}{fields}\r\n"),
        format!("HTTP/1.1 200 {}", "a".repeat(2 * MAX_RESPONSE)),
        format!("HTTP/1.1 204 {}\r\n\r\n", "a".repeat(MAX_RESPONSE - 16)),
    ] {
        let seen = same_at_every_cut(wire.as_bytes(), Some(&[Asked::Other]), false);
        assert_eq!(seen[0], Seen::RejectedResponse(None), "{seen:?}");
        assert!(matches!(seen[1], Seen::Stop(After::Close, _)));
    }
    // One within the limit is read, whatever the length of its lines.
    let wire = format!(
        "HTTP/1.1 204 {}\r\n\r\n",
        "a".repeat(LIMITS.max_header - 20)
    );
    let seen = same_at_every_cut(wire.as_bytes(), Some(&[Asked::Other]), false);
    assert!(
        matches!(seen[0], Seen::Response { status: 204, .. }),
        "{seen:?}"
    );
    // One that ends at the octet that passes the limit counted whole is
    // read too: its field section, all that the limit is on
    // (`ResponseWithin`), is within it, and the response is complete, so
    // the client may not drop it (RFC 9110 2.3). This was dropped.
    let wire = format!(
        "HTTP/1.1 204 {}\r\n\r\n",
        "a".repeat(LIMITS.max_header - 16)
    );
    assert_eq!(wire.len(), LIMITS.max_header + 1);
    let seen = same_at_every_cut(wire.as_bytes(), Some(&[Asked::Other]), false);
    assert!(
        matches!(seen[0], Seen::Response { status: 204, .. }),
        "{seen:?}"
    );
    // A header section of `max_header` octets after a status-line is read
    // too, whatever the status-line: the limit on the header section is
    // the client's own (RFC 9110 2.3, `ResponseWithin`). Both were dropped
    // while the limit counted the status-line against `max_header`.
    let line = |n: usize| format!("X: {}\r\n", "a".repeat(n - 5));
    let section = format!(
        "{}{}\r\n",
        line(100).repeat(2),
        line(LIMITS.max_header - 202)
    );
    assert_eq!(section.len(), LIMITS.max_header);
    let reason = "a".repeat(LIMITS.max_method + LIMITS.max_target - 3);
    for status_line in [
        "HTTP/1.1 200 OK".to_owned(),
        format!("HTTP/1.1 200 {reason}"),
    ] {
        let wire = format!("{status_line}\r\n{section}");
        assert!(wire.len() <= MAX_RESPONSE);
        let seen = same_at_every_cut(wire.as_bytes(), Some(&[Asked::Other]), false);
        assert!(
            matches!(seen[0], Seen::Response { status: 200, .. }),
            "{seen:?}"
        );
    }
    assert_eq!(
        format!("HTTP/1.1 200 {reason}\r\n{section}").len(),
        MAX_RESPONSE
    );
}

#[test]
fn a_trailer_section_is_refused_at_the_octet_that_rules_it_out() {
    use RequestError::*;
    let head = "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n";
    // None of these is followed by the end of its line, or of the section:
    // a body that can no longer end is not waited on (RFC 9112 7.1.2).
    let cases = [
        ("Bad Trailer", BadChunked),
        (":", BadChunked),
        (" x", BadChunked),
        ("A: b\r\nB\r", BadChunked),
        ("A: b\0", BadChunked),
        ("A: b\rc", BadChunked),
        ("A: b\r\n\tc\r\nD ", BadChunked),
    ];
    for (trailers, error) in cases {
        let wire = format!("{head}{trailers}");
        let seen = same_at_every_cut(wire.as_bytes(), None, false);
        assert_eq!(seen[1], Seen::Broken(error), "{trailers:?}: {seen:?}");
        assert!(matches!(seen[2], Seen::Stop(After::Close, _)));
    }
    // One that can still end is waited on.
    for trailers in ["A", "A:", "A: b\r", "A: b\r\n", "A: b\r\n c", "A: b\r\n\r"] {
        let wire = format!("{head}{trailers}");
        let seen = same_at_every_cut(wire.as_bytes(), None, false);
        assert_eq!(seen.len(), 1, "{trailers:?}: {seen:?}");
    }
    // An LF with no CR before it ends no line. For a server a limit passed
    // with it comes first; a client reports the malformed body.
    let over = format!("{head}A: {}\n", "b".repeat(LIMITS.max_trailer));
    let seen = same_at_every_cut(over.as_bytes(), None, false);
    assert_eq!(seen[1], Seen::Broken(TrailerTooLarge), "{seen:?}");
    let short = format!("{head}A: b\n");
    let seen = same_at_every_cut(short.as_bytes(), None, false);
    assert_eq!(seen[1], Seen::Broken(BadChunked), "{seen:?}");
    let response = "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nA: b\n";
    let seen = same_at_every_cut(response.as_bytes(), Some(&[Asked::Other]), false);
    assert_eq!(seen[1], Seen::Broken(BadChunked), "{seen:?}");
    // A line that passes its limit before it turns bad is too large, and
    // one that turns bad first is malformed, however the stream is cut.
    let long_then_bad = format!(
        "{head}A: b\r\nC: {}\0\r\n\r\n",
        "d".repeat(LIMITS.max_field_line)
    );
    let seen = same_at_every_cut(long_then_bad.as_bytes(), None, false);
    assert_eq!(seen[1], Seen::Broken(TrailerTooLarge), "{seen:?}");
    let bad_then_long = format!(
        "{head}A: b\r\nC \0{}\r\n\r\n",
        "d".repeat(LIMITS.max_field_line)
    );
    let seen = same_at_every_cut(bad_then_long.as_bytes(), None, false);
    assert_eq!(seen[1], Seen::Broken(BadChunked), "{seen:?}");
    // RFC 9110 5.4: a server answers a trailer section over its limit.
    let wire = format!("{head}A: {}", "b".repeat(LIMITS.max_trailer));
    let seen = same_at_every_cut(wire.as_bytes(), None, false);
    assert_eq!(seen[1], Seen::Broken(TrailerTooLarge), "{seen:?}");
}

#[test]
fn a_client_gives_up_on_a_body_it_cannot_hold_or_count() {
    let head = "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n";
    // Nothing shows these bodies malformed, so no event says they are: the
    // client closes (RFC 9112 9.5).
    for body in [
        format!("3\r\nabc\r\n0\r\nA: {}", "b".repeat(LIMITS.max_trailer)),
        "3\r\nabc\r\n10000000000000000\r\n".to_string(),
    ] {
        let wire = format!("{head}{body}");
        let seen = same_at_every_cut(wire.as_bytes(), Some(&[Asked::Other]), false);
        assert_eq!(seen[1], Seen::Content(b"abc".to_vec()), "{seen:?}");
        assert!(matches!(seen[2], Seen::Stop(After::Close, _)), "{seen:?}");
        assert_eq!(seen.len(), 3);
    }
    let wire = "HTTP/1.1 200 OK\r\nContent-Length: 18446744073709551616\r\n\r\n";
    let seen = same_at_every_cut(wire.as_bytes(), Some(&[Asked::Other]), false);
    assert_eq!(seen[0], Seen::RejectedResponse(None));
    // A coding that fails to decode is a different outcome.
    let wire = format!("{head}3\r\nabcX");
    let seen = same_at_every_cut(wire.as_bytes(), Some(&[Asked::Other]), false);
    assert_eq!(seen[2], Seen::Broken(RequestError::BadChunked), "{seen:?}");
}
