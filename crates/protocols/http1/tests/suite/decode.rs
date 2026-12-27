//! The decoder reports the same message however the stream is cut, and
//! what it reports is what the wire was built from.

use crate::drive;

use drive::{Fields, Seen, same_at_every_cut};
use fictionet_proto_http1::http1::{
    After, Asked, BodyKind, Config, Form, FramingError, Limits, RequestError, Version,
};

fn pairs(fields: &[(&str, &str)]) -> Fields {
    fields
        .iter()
        .map(|(name, value)| (name.as_bytes().to_vec(), value.as_bytes().to_vec()))
        .collect()
}

/// A head: the start-line, then each field as `name: value`, then the
/// empty line.
fn head(start: &str, fields: &[(&str, &str)]) -> Vec<u8> {
    let mut wire = format!("{start}\r\n");
    for (name, value) in fields {
        wire.push_str(&format!("{name}: {value}\r\n"));
    }
    wire.push_str("\r\n");
    wire.into_bytes()
}

/// The fields of the first head a report holds.
fn head_fields(seen: &[Seen]) -> Option<&Fields> {
    match seen.first() {
        Some(Seen::Request { fields, .. } | Seen::Response { fields, .. }) => Some(fields),
        _ => None,
    }
}

#[test]
fn a_request_head_is_delivered_as_its_parts() {
    type Case = (
        &'static str,
        &'static str,
        Form,
        &'static [(&'static str, &'static str)],
    );
    let cases: [Case; 6] = [
        (
            "GET",
            "/a/b?c=d&e=%20f",
            Form::Origin,
            &[("Host", "example.test"), ("Accept", "*/*")],
        ),
        ("OPTIONS", "*", Form::Asterisk, &[("Host", "example.test")]),
        (
            "CONNECT",
            "example.test:443",
            Form::Authority,
            &[("Host", "example.test:443")],
        ),
        (
            "CONNECT",
            "[2001:db8::1]:8080",
            Form::Authority,
            &[("Host", "[2001:db8::1]:8080")],
        ),
        (
            "GET",
            "http://user.test:8080/p?q",
            Form::Absolute,
            &[("Host", "ignored.test")],
        ),
        (
            "POST",
            "/",
            Form::Origin,
            &[("hOsT", ""), ("X-Empty", ""), ("X-Tab", "a\tb  c")],
        ),
    ];
    for (method, target, form, fields) in cases {
        let wire = head(&format!("{method} {target} HTTP/1.1"), fields);
        let seen = same_at_every_cut(&wire, None, false);
        let Some(Seen::Request {
            method: got_method,
            target: got_target,
            form: got_form,
            version,
            fields: got_fields,
            kind,
            ..
        }) = seen.first()
        else {
            panic!("{method} {target}: {seen:?}");
        };
        assert_eq!(got_method, method.as_bytes());
        assert_eq!(got_target, target.as_bytes());
        assert_eq!(*got_form, form);
        assert_eq!(*version, Version::HTTP_11);
        assert_eq!(got_fields, &pairs(fields));
        assert_eq!(*kind, BodyKind::None);
        assert_eq!(seen.get(1), Some(&Seen::Stop(After::Next, wire.len())));
    }
}

#[test]
fn the_host_information_is_the_targets_authority_or_the_host_field() {
    let cases = [
        ("GET /x HTTP/1.1", "h.test:81", Some("h.test:81")),
        (
            "GET http://u:p@a.test:8080/x HTTP/1.1",
            "h.test",
            Some("a.test:8080"),
        ),
        ("GET urn:isbn:1 HTTP/1.1", "h.test", Some("")),
    ];
    for (start, host, info) in cases {
        let seen = same_at_every_cut(&head(start, &[("Host", host)]), None, false);
        match seen.first() {
            // userinfo in an http target is refused (RFC 9110 4.2.4), after
            // the head is read.
            Some(Seen::Rejected(RequestError::Userinfo, _)) => assert!(start.contains('@')),
            Some(Seen::Request { host_info, .. }) => {
                assert_eq!(host_info.as_deref(), info.map(str::as_bytes), "{start}");
            }
            other => panic!("{start}: {other:?}"),
        }
    }
}

#[test]
fn a_body_is_delivered_as_its_content_whatever_the_framing() {
    let content: Vec<u8> = (0..300u32).map(|i| (i % 251) as u8).collect();
    // By Content-Length.
    let mut wire = head(
        "POST /upload HTTP/1.1",
        &[
            ("Host", "a"),
            ("Content-Length", &content.len().to_string()),
        ],
    );
    let head_len = wire.len();
    wire.extend_from_slice(&content);
    let next = head("GET /next HTTP/1.1", &[("Host", "a")]);
    let first_end = wire.len();
    wire.extend_from_slice(&next);
    let seen = same_at_every_cut(&wire, None, false);
    assert!(
        matches!(
            seen[0],
            Seen::Request {
                kind: BodyKind::Length(300),
                ..
            }
        ),
        "{seen:?}"
    );
    assert_eq!(seen[1], Seen::Content(content.clone()));
    assert_eq!(seen[2], Seen::End(Vec::new()));
    assert_eq!(seen[3], Seen::Stop(After::Next, first_end));
    assert!(matches!(seen[4], Seen::Request { .. }));
    assert_eq!(seen[5], Seen::Stop(After::Next, wire.len()));
    assert!(head_len < first_end);

    // Chunked, with extensions and trailers.
    let mut wire = head(
        "POST /upload HTTP/1.1",
        &[("Host", "a"), ("Transfer-Encoding", "chunked")],
    );
    for (i, piece) in content.chunks(37).enumerate() {
        let extension = if i % 2 == 0 {
            ""
        } else {
            " ; name = \"quoted \\\" value\";flag"
        };
        wire.extend_from_slice(format!("{:x}{extension}\r\n", piece.len()).as_bytes());
        wire.extend_from_slice(piece);
        wire.extend_from_slice(b"\r\n");
    }
    wire.extend_from_slice(b"000;last=1\r\nChecksum: abc\r\nX-Other:  spaced \r\n\r\n");
    let seen = same_at_every_cut(&wire, None, false);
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
    assert_eq!(seen[1], Seen::Content(content.clone()));
    assert_eq!(
        seen[2],
        Seen::End(pairs(&[("Checksum", "abc"), ("X-Other", "spaced")]))
    );
    assert_eq!(seen[3], Seen::Stop(After::Next, wire.len()));

    // To the close.
    let mut wire = head("HTTP/1.1 200 OK", &[("Server", "s")]);
    wire.extend_from_slice(&content);
    let seen = same_at_every_cut(&wire, Some(&[Asked::Other]), true);
    assert!(matches!(
        seen[0],
        Seen::Response {
            kind: BodyKind::UntilClose,
            after: After::Close,
            ..
        }
    ));
    assert_eq!(seen[1], Seen::Content(content));
    assert_eq!(seen[2], Seen::Stop(After::Close, 0));
}

#[test]
fn a_server_ignores_one_empty_line_before_a_request_line() {
    let request = head("GET / HTTP/1.1", &[("Host", "a")]);
    let mut wire = b"\r\n".to_vec();
    wire.extend_from_slice(&request);
    let seen = same_at_every_cut(&wire, None, false);
    assert!(matches!(seen[0], Seen::Request { .. }), "{seen:?}");
    assert_eq!(seen[1], Seen::Stop(After::Next, wire.len()));
    // A second empty line is an empty request-line.
    let mut wire = b"\r\n\r\n".to_vec();
    wire.extend_from_slice(&request);
    let seen = same_at_every_cut(&wire, None, false);
    assert_eq!(
        seen[0],
        Seen::Rejected(RequestError::BadRequestLine, Vec::new())
    );
    // A client ignores none before a status-line.
    let mut wire = b"\r\n".to_vec();
    wire.extend_from_slice(&head("HTTP/1.1 204 No Content", &[]));
    let seen = same_at_every_cut(&wire, Some(&[Asked::Other]), false);
    assert_eq!(seen[0], Seen::RejectedResponse(None));
}

#[test]
fn the_connection_persists_as_the_version_and_connection_field_say() {
    let cases = [
        ("HTTP/1.1", None, false),
        ("HTTP/1.1", Some("close"), true),
        ("HTTP/1.1", Some("keep-alive, Close"), true),
        ("HTTP/1.1", Some("upgrade"), false),
        ("HTTP/1.0", None, true),
        ("HTTP/1.0", Some("Keep-Alive"), false),
        ("HTTP/1.0", Some("keep-alive,close"), true),
        // No list of tokens: the field names no option.
        ("HTTP/1.1", Some("close, a b"), false),
    ];
    for (version, connection, close) in cases {
        let mut fields = vec![("Host", "a")];
        if let Some(value) = connection {
            fields.push(("Connection", value));
        }
        let seen = same_at_every_cut(&head(&format!("GET / {version}"), &fields), None, false);
        let Some(Seen::Request { close: got, .. }) = seen.first() else {
            panic!("{version} {connection:?}: {seen:?}");
        };
        assert_eq!(*got, close, "{version} {connection:?}");
    }
}

#[test]
fn a_response_is_framed_by_the_request_method_and_the_status_first() {
    // RFC 9112 6.3 items 1 and 2 come before every length and coding field,
    // malformed ones included.
    let framing: [&[(&str, &str)]; 5] = [
        &[],
        &[("Content-Length", "5")],
        &[("Content-Length", "1"), ("Transfer-Encoding", "chunked")],
        &[("Transfer-Encoding", "chunked"), ("Content-Length", "1")],
        &[
            ("Content-Length", "99999999999999999999999999, x"),
            ("Transfer-Encoding", "\""),
        ],
    ];
    for fields in framing {
        let cases = [
            (Asked::Connect, 200, BodyKind::Tunnel, After::Tunnel),
            (Asked::Connect, 204, BodyKind::Tunnel, After::Tunnel),
            (Asked::Other, 101, BodyKind::Switched, After::Switched),
            (Asked::Head, 200, BodyKind::None, After::Next),
            (Asked::Other, 204, BodyKind::None, After::Next),
            (Asked::Other, 304, BodyKind::None, After::Next),
            (Asked::Other, 100, BodyKind::None, After::Next),
        ];
        for (asked, status, kind, after) in cases {
            let mut wire = head(&format!("HTTP/1.1 {status} Reason"), fields);
            let end = wire.len();
            wire.extend_from_slice(b"octets of the tunnel or of the next message");
            let seen = same_at_every_cut(&wire, Some(&[asked]), false);
            let Some(Seen::Response {
                status: got,
                kind: got_kind,
                after: got_after,
                fields: got_fields,
                ..
            }) = seen.first()
            else {
                panic!("{asked:?} {status} {fields:?}: {seen:?}");
            };
            assert_eq!((*got, *got_kind, *got_after), (status, kind, after));
            assert_eq!(got_fields, &pairs(fields));
            // Nothing after the head is taken.
            assert_eq!(seen.get(1), Some(&Seen::Stop(after, end)));
        }
    }
    // The same fields on a response with a body are framing errors.
    let seen = same_at_every_cut(
        &head(
            "HTTP/1.1 200 OK",
            &[("Content-Length", "1"), ("Transfer-Encoding", "chunked")],
        ),
        Some(&[Asked::Other]),
        false,
    );
    assert_eq!(
        seen[0],
        Seen::RejectedResponse(Some(FramingError::BothClTe))
    );
}

#[test]
fn a_client_replaces_an_obs_fold_with_spaces() {
    let wire =
        b"HTTP/1.1 200 OK\r\nX-Folded: one \t\r\n \ttwo\r\n\tthree\r\nContent-Length: 0\r\n\r\n";
    let seen = same_at_every_cut(wire, Some(&[Asked::Other]), false);
    let fields = head_fields(&seen).expect("a response head");
    let (name, value) = &fields[0];
    assert_eq!(name, b"X-Folded");
    // RFC 9112 5.2: each obs-fold becomes one or more SP.
    let words: Vec<&[u8]> = value
        .split(|byte| *byte == b' ')
        .filter(|word| !word.is_empty())
        .collect();
    assert_eq!(words, [&b"one"[..], b"two", b"three"]);
    assert!(!value.contains(&b'\t') && !value.contains(&b'\r') && !value.contains(&b'\n'));
    assert_eq!(fields[1], (b"Content-Length".to_vec(), b"0".to_vec()));
    // A server refuses it with 400 (RFC 9112 5.2).
    let wire = b"GET / HTTP/1.1\r\nHost: a\r\nX-Folded: one\r\n two\r\n\r\n";
    let seen = same_at_every_cut(wire, None, false);
    assert_eq!(
        seen[0],
        Seen::Rejected(RequestError::ObsFold, b"GET".to_vec())
    );
}

#[test]
fn the_end_of_the_stream_inside_a_message_reports_no_end_of_body() {
    let mut wire = head(
        "POST / HTTP/1.1",
        &[("Host", "a"), ("Content-Length", "10")],
    );
    wire.extend_from_slice(b"12345");
    let seen = same_at_every_cut(&wire, None, true);
    assert_eq!(seen[1], Seen::Content(b"12345".to_vec()));
    assert_eq!(seen[2], Seen::Stop(After::Close, 0));
    let wire = b"GET / HTTP/1.1\r\nHost: a\r\n";
    let seen = same_at_every_cut(wire, None, true);
    assert_eq!(seen, [Seen::Stop(After::Close, 0)]);
    // An error the lines read so far already settle is reported.
    let wire = b"GET / HTTP/1.1\r\nHost : a\r\nX: y";
    let seen = same_at_every_cut(wire, None, true);
    assert_eq!(
        seen[0],
        Seen::Rejected(RequestError::WsBeforeColon, b"GET".to_vec())
    );
}

#[test]
fn the_head_carries_the_connection_and_coding_facts_an_engine_acts_on() {
    use drive::{CONFIG, Small};
    use fictionet_proto_http1::http1::Event;
    // (fields, close option, upgrade option, Upgrade names a protocol,
    // Transfer-Encoding present)
    type Case = (
        &'static [(&'static str, &'static str)],
        bool,
        bool,
        bool,
        bool,
    );
    let cases: [Case; 6] = [
        (&[], false, false, false, false),
        (&[("Connection", "Close")], true, false, false, false),
        (
            &[
                ("Connection", "keep-alive, Upgrade"),
                ("Upgrade", "h2c, websocket/13"),
            ],
            false,
            true,
            true,
            false,
        ),
        (&[("Upgrade", " , ")], false, false, false, false),
        (&[("Upgrade", "a/")], false, false, false, false),
        (
            &[
                ("Transfer-Encoding", "chunked"),
                ("Connection", "close"),
                ("Connection", "upgrade"),
            ],
            true,
            true,
            false,
            true,
        ),
    ];
    for (fields, close, upgrade_option, upgrade, coded) in cases {
        let mut request = vec![("Host", "a")];
        request.extend_from_slice(fields);
        let wire = head("GET / HTTP/1.1", &request);
        let mut decoder = Small::server(CONFIG).expect("limits that fit");
        decoder.request();
        let step = decoder.step(&wire);
        assert!(matches!(step.event, Some(Event::RequestHead)), "{fields:?}");
        let read = *decoder.request_head();
        assert_eq!(
            (
                read.connection_close,
                read.connection_upgrade,
                read.upgrade,
                read.transfer_encoding
            ),
            (close, upgrade_option, upgrade, coded),
            "{fields:?}"
        );
        // The same fields on a response.
        let wire = head("HTTP/1.1 204 No Content", fields);
        let mut decoder = Small::client(CONFIG).expect("limits that fit");
        decoder.response(Asked::Other);
        let step = decoder.step(&wire);
        assert!(
            matches!(step.event, Some(Event::ResponseHead)),
            "{fields:?}"
        );
        let read = *decoder.response_head();
        assert_eq!(
            (
                read.connection_close,
                read.connection_upgrade,
                read.upgrade,
                read.transfer_encoding
            ),
            (close, upgrade_option, upgrade, coded),
            "{fields:?}"
        );
    }
}

/// What a decoder with these limits reports for the wire cut at every
/// position, which must all agree: a client's for a response to a request
/// that was not HEAD, or a server's.
fn with_limits(limits: Limits, server: bool, wire: &[u8]) -> Vec<Seen> {
    let config = Config {
        limits,
        ..drive::CONFIG
    };
    let run = |pieces: &[&[u8]]| {
        if server {
            let mut decoder = drive::Small::server(config).expect("limits that fit");
            drive::read(&mut decoder, pieces, None, false)
        } else {
            let mut decoder = drive::Small::client(config).expect("limits that fit");
            drive::read(&mut decoder, pieces, Some(&[Asked::Other]), false)
        }
    };
    let whole = run(&[wire]);
    for cut in 0..=wire.len() {
        let (left, right) = wire.split_at(cut);
        assert_eq!(run(&[left, right]), whole, "cut at {cut}");
    }
    let octets: Vec<&[u8]> = wire.chunks(1).collect();
    assert_eq!(run(&octets), whole, "one octet at a time");
    whole
}

/// A chunked message whose trailer section is `trailer`.
fn chunked(server: bool, trailer: &[u8]) -> Vec<u8> {
    let mut wire = if server {
        head(
            "POST / HTTP/1.1",
            &[("Host", "a"), ("Transfer-Encoding", "chunked")],
        )
    } else {
        head("HTTP/1.1 200 OK", &[("Transfer-Encoding", "chunked")])
    };
    wire.extend_from_slice(b"1\r\nx\r\n0\r\n");
    wire.extend_from_slice(trailer);
    wire
}

/// A client gives up on a trailer line over its limit (RFC 9110 5.4, RFC
/// 9112 9.5) at the octet that passes it, whatever comes after it in the
/// line: an LF with no CR before it, later, does not make the body one it
/// reports as malformed. Before the limit is passed, a malformed line is
/// reported as such.
#[test]
fn a_client_gives_up_on_a_long_trailer_line_whatever_ends_it() {
    let short_lines = Limits {
        max_field_line: 8,
        ..drive::LIMITS
    };
    let seen = with_limits(short_lines, false, &chunked(false, b"aaaaaaaaaaaa\n"));
    assert_eq!(seen[1], Seen::Content(b"x".to_vec()));
    assert_eq!(seen[2..], [Seen::Stop(After::Close, 0)], "{seen:?}");
    // The same line, malformed before the limit: a space in the name.
    let seen = with_limits(short_lines, false, &chunked(false, b"b aaaaaaaaaa\n"));
    assert_eq!(seen[2], Seen::Broken(RequestError::BadChunked), "{seen:?}");
}

/// A CR that starts a trailer line can begin the CRLF that ends the section,
/// so neither its limit nor its syntax counts it until the octet after it
/// (`ChunkedTrailerPart`). When that octet both passes the limit and rules
/// the section out, a server answers the limit and a client the malformed
/// body (the reference's `trailerRun`).
#[test]
fn a_cr_that_starts_a_trailer_line_counts_from_the_octet_after_it() {
    // The section limit passed by the octet after the CR.
    let four = Limits {
        max_trailer: 4,
        ..drive::LIMITS
    };
    let seen = with_limits(four, true, &chunked(true, b"a:\r\n\ra"));
    assert_eq!(
        seen[2],
        Seen::Broken(RequestError::TrailerTooLarge),
        "{seen:?}"
    );
    let seen = with_limits(four, false, &chunked(false, b"a:\r\n\ra"));
    assert_eq!(seen[2], Seen::Broken(RequestError::BadChunked), "{seen:?}");
    // The section limit passed by the CR's own octet count before it.
    let five = Limits {
        max_trailer: 5,
        ..drive::LIMITS
    };
    let seen = with_limits(five, true, &chunked(true, b"a:\r\n\ra"));
    assert_eq!(
        seen[2],
        Seen::Broken(RequestError::TrailerTooLarge),
        "{seen:?}"
    );
    let seen = with_limits(five, false, &chunked(false, b"a:\r\n\ra"));
    assert_eq!(seen[2], Seen::Broken(RequestError::BadChunked), "{seen:?}");
    // Within the limit the section ends at the CRLF.
    let seen = with_limits(four, true, &chunked(true, b"a:\r\n\r\n"));
    assert_eq!(seen[2], Seen::End(pairs(&[("a", "")])), "{seen:?}");
}
