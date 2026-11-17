//! What the encoder writes, the decoder reads back as the same message;
//! what the decoder would not read back so, the encoder refuses.

mod drive;

use drive::{Fields, Seen, same_at_every_cut};
use fictionet_proto_http1::http1::{After, BodyKind, Encoder, Refused, Version, asked};

type Pairs<'a> = &'a [(&'a str, &'a str)];

/// A message to send: its start-line parts, fields, framing, content in
/// pieces and trailer fields.
struct Message<'a> {
    /// `Some((method, target))` for a request, `None` for a response.
    request: Option<(&'a str, &'a str)>,
    /// A response's status and reason, and the method it answers.
    status: (u16, &'a str, &'a str),
    version: Version,
    fields: Pairs<'a>,
    kind: BodyKind,
    pieces: &'a [&'a [u8]],
    trailers: Pairs<'a>,
}

const REQUEST: Message<'static> = Message {
    request: Some(("GET", "/")),
    status: (200, "OK", "GET"),
    version: Version::HTTP_11,
    fields: &[("Host", "example.test")],
    kind: BodyKind::None,
    pieces: &[],
    trailers: &[],
};

const RESPONSE: Message<'static> = Message {
    request: None,
    fields: &[],
    ..REQUEST
};

/// The octets the encoder writes for `message`, or its refusal.
fn encode(message: &Message<'_>) -> Result<Vec<u8>, Refused> {
    let mut encoder = Encoder::<32>::new();
    let mut room = [0u8; 1024];
    let mut wire = Vec::new();
    match message.request {
        Some((method, target)) => encoder.request_line(
            &mut room,
            method.as_bytes(),
            target.as_bytes(),
            message.version,
        )?,
        None => {
            let (status, reason, _) = message.status;
            encoder.status_line(&mut room, message.version, status, reason.as_bytes())?
        }
    }
    for (name, value) in message.fields {
        encoder.field(&mut room, name.as_bytes(), value.as_bytes())?;
    }
    let head = encoder.head(&mut room, asked(message.status.2.as_bytes()), message.kind)?;
    wire.extend_from_slice(&room[..head]);
    for piece in message.pieces {
        let before = encoder.content(piece.len(), &mut room)?;
        wire.extend_from_slice(&room[..before]);
        wire.extend_from_slice(piece);
        let after = encoder.content_end(&mut room)?;
        wire.extend_from_slice(&room[..after]);
    }
    let framed = !matches!(
        message.kind,
        BodyKind::None
            | BodyKind::Tunnel
            | BodyKind::Switched
            | BodyKind::Length(0)
            | BodyKind::UntilClose
    );
    if framed {
        if !message.trailers.is_empty() {
            encoder.last_chunk(&mut room)?;
            for (name, value) in message.trailers {
                encoder.field(&mut room, name.as_bytes(), value.as_bytes())?;
            }
        }
        let end = encoder.finish(&mut room)?;
        wire.extend_from_slice(&room[..end]);
    }
    Ok(wire)
}

fn pairs(fields: Pairs<'_>) -> Fields {
    fields
        .iter()
        .map(|(name, value)| (name.as_bytes().to_vec(), value.as_bytes().to_vec()))
        .collect()
}

/// Asserts that the decoder reads `message` back from what the encoder
/// wrote for it, at every cut of the wire.
fn round_trip(message: &Message<'_>) {
    let wire = encode(message).unwrap_or_else(|refused| panic!("refused: {refused:?}"));
    let method = message.status.2.as_bytes();
    let to_close = message.kind == BodyKind::UntilClose;
    let seen = match message.request {
        Some(_) => same_at_every_cut(&wire, None, false),
        None => same_at_every_cut(&wire, Some(&[asked(method)]), to_close),
    };
    let mut seen = seen.into_iter();
    match (seen.next(), message.request) {
        (
            Some(Seen::Request {
                method,
                target,
                version,
                kind,
                fields,
                ..
            }),
            Some((m, t)),
        ) => {
            assert_eq!(
                (method.as_slice(), target.as_slice()),
                (m.as_bytes(), t.as_bytes())
            );
            assert_eq!((version, kind), (message.version, message.kind));
            assert_eq!(fields, pairs(message.fields));
        }
        (
            Some(Seen::Response {
                version,
                status,
                reason,
                kind,
                fields,
                ..
            }),
            None,
        ) => {
            assert_eq!(
                (status, reason.as_slice()),
                (message.status.0, message.status.1.as_bytes())
            );
            assert_eq!((version, kind), (message.version, message.kind));
            assert_eq!(fields, pairs(message.fields));
        }
        other => panic!("{:?}: {other:?}", String::from_utf8_lossy(&wire)),
    }
    let content: Vec<u8> = message.pieces.concat();
    let mut next = seen.next();
    if !content.is_empty() {
        assert_eq!(next, Some(Seen::Content(content)));
        next = seen.next();
    }
    let ends = matches!(message.kind, BodyKind::Chunked)
        || matches!(message.kind, BodyKind::Length(n) if n > 0);
    if ends {
        assert_eq!(next, Some(Seen::End(pairs(message.trailers))));
        next = seen.next();
    }
    // The message ends where the wire does.
    match next {
        Some(Seen::Stop(After::Close, _)) => {}
        Some(Seen::Stop(_, at)) => assert_eq!(at, wire.len()),
        other => panic!("{other:?}"),
    }
}

#[test]
fn the_decoder_reads_back_what_the_encoder_writes() {
    let body: &[&[u8]] = &[b"first piece, ", b"\r\n0\r\n\r\n", &[0, 255, 13, 10]];
    let length = body.concat().len().to_string();
    let sized: Pairs<'_> = &[("Host", "h.test:8080"), ("Content-Length", &length)];
    let messages = [
        Message { ..REQUEST },
        Message {
            request: Some(("OPTIONS", "*")),
            ..REQUEST
        },
        Message {
            request: Some(("CONNECT", "[::1]:443")),
            fields: &[("Host", "[::1]:443")],
            ..REQUEST
        },
        Message {
            request: Some(("GET", "http://h.test/a%20b?q=1")),
            fields: &[
                ("Host", "h.test"),
                ("Connection", "close, TE"),
                ("Expect", "100-continue"),
            ],
            ..REQUEST
        },
        Message {
            request: Some(("POST", "/upload")),
            fields: sized,
            kind: BodyKind::Length(body.concat().len() as u64),
            pieces: body,
            ..REQUEST
        },
        Message {
            request: Some(("POST", "/upload")),
            fields: &[("Host", "h.test"), ("Transfer-Encoding", "chunked")],
            kind: BodyKind::Chunked,
            pieces: body,
            trailers: &[("Checksum", "abc"), ("X-Empty", "")],
            ..REQUEST
        },
        Message {
            request: Some(("POST", "/empty")),
            fields: &[("Host", "h.test"), ("Transfer-Encoding", "chunked")],
            kind: BodyKind::Chunked,
            ..REQUEST
        },
        Message {
            version: Version::HTTP_10,
            ..REQUEST
        },
        Message {
            status: (204, "", "GET"),
            ..RESPONSE
        },
        Message {
            status: (200, "Connection established", "CONNECT"),
            kind: BodyKind::Tunnel,
            ..RESPONSE
        },
        Message {
            status: (101, "Switching Protocols", "GET"),
            fields: &[("Connection", "upgrade"), ("Upgrade", "websocket")],
            kind: BodyKind::Switched,
            ..RESPONSE
        },
        Message {
            status: (200, "OK", "HEAD"),
            fields: &[("Content-Length", "1234")],
            ..RESPONSE
        },
        Message {
            status: (200, "OK", "GET"),
            fields: &[("Content-Length", &length)],
            kind: BodyKind::Length(body.concat().len() as u64),
            pieces: body,
            ..RESPONSE
        },
        Message {
            status: (404, "Not Found", "GET"),
            fields: &[("Transfer-Encoding", "chunked"), ("Trailer", "Checksum")],
            kind: BodyKind::Chunked,
            pieces: body,
            trailers: &[("Checksum", "abc")],
            ..RESPONSE
        },
        Message {
            status: (200, "OK", "GET"),
            fields: &[("Connection", "close")],
            kind: BodyKind::UntilClose,
            pieces: body,
            ..RESPONSE
        },
    ];
    for message in &messages {
        round_trip(message);
    }
}

#[test]
fn what_the_decoder_would_not_read_back_is_not_written() {
    let chunked: Pairs<'_> = &[("Host", "h"), ("Transfer-Encoding", "chunked")];
    let refused = [
        // A target outside the grammar (RFC 3986 2.1: "%" takes two hex
        // digits), or not in the method's form (RFC 9112 3.2).
        Message {
            request: Some(("GET", "/%")),
            ..REQUEST
        },
        Message {
            request: Some(("GET", "/%4")),
            ..REQUEST
        },
        Message {
            request: Some(("GET", "/a b")),
            ..REQUEST
        },
        Message {
            request: Some(("GET", "/a#b")),
            ..REQUEST
        },
        Message {
            request: Some(("GET", "")),
            ..REQUEST
        },
        Message {
            request: Some(("GET", "*")),
            ..REQUEST
        },
        Message {
            request: Some(("GET", "h.test:80/x y")),
            ..REQUEST
        },
        Message {
            request: Some(("CONNECT", "/")),
            ..REQUEST
        },
        Message {
            request: Some(("CONNECT", "h.test")),
            ..REQUEST
        },
        Message {
            request: Some(("", "/")),
            ..REQUEST
        },
        Message {
            request: Some(("GE T", "/")),
            ..REQUEST
        },
        Message {
            request: Some(("GET", "/\r\nX: y")),
            ..REQUEST
        },
        Message {
            version: Version { major: 2, minor: 0 },
            ..REQUEST
        },
        // Field lines (RFC 9112 5; RFC 9110 5.5).
        Message {
            fields: &[("Host", "h"), ("", "x")],
            ..REQUEST
        },
        Message {
            fields: &[("Host", "h"), ("a b", "x")],
            ..REQUEST
        },
        Message {
            fields: &[("Host", "h"), ("a:", "x")],
            ..REQUEST
        },
        Message {
            fields: &[("Host", "h"), ("a", " x")],
            ..REQUEST
        },
        Message {
            fields: &[("Host", "h"), ("a", "x\t")],
            ..REQUEST
        },
        Message {
            fields: &[("Host", "h"), ("a", "x\r\ny: z")],
            ..REQUEST
        },
        Message {
            fields: &[("Host", "h"), ("a", "x\0")],
            ..REQUEST
        },
        Message {
            fields: &[("Host", "h"), ("Close", "x")],
            ..REQUEST
        },
        // Host (RFC 9112 3.2).
        Message {
            fields: &[],
            ..REQUEST
        },
        Message {
            fields: &[("Host", "h"), ("Host", "h")],
            ..REQUEST
        },
        Message {
            fields: &[("Host", "h/x")],
            ..REQUEST
        },
        // Framing fields that do not give the kind (RFC 9112 6).
        Message {
            kind: BodyKind::Length(3),
            ..REQUEST
        },
        Message {
            kind: BodyKind::Chunked,
            ..REQUEST
        },
        Message {
            fields: chunked,
            ..REQUEST
        },
        Message {
            fields: &[("Host", "h"), ("Content-Length", "3")],
            kind: BodyKind::Length(4),
            ..REQUEST
        },
        Message {
            fields: &[("Host", "h"), ("Content-Length", "3, 3")],
            kind: BodyKind::Length(3),
            ..REQUEST
        },
        Message {
            fields: &[
                ("Host", "h"),
                ("Content-Length", "3"),
                ("Transfer-Encoding", "chunked"),
            ],
            kind: BodyKind::Chunked,
            ..REQUEST
        },
        Message {
            fields: &[("Host", "h"), ("Transfer-Encoding", "chunked, chunked")],
            kind: BodyKind::Chunked,
            ..REQUEST
        },
        Message {
            fields: &[("Host", "h"), ("Transfer-Encoding", "gzip")],
            kind: BodyKind::None,
            ..REQUEST
        },
        Message {
            fields: &[("Host", "h"), ("Transfer-Encoding", ",chunked")],
            kind: BodyKind::Chunked,
            ..REQUEST
        },
        Message {
            fields: &[("Host", "h"), ("Transfer-Encoding", "gzip;a = b, chunked")],
            kind: BodyKind::Chunked,
            ..REQUEST
        },
        Message {
            fields: chunked,
            kind: BodyKind::Chunked,
            version: Version::HTTP_10,
            ..REQUEST
        },
        Message {
            fields: &[("Host", "h"), ("Connection", "close,")],
            ..REQUEST
        },
        // Content that the framing does not take.
        Message {
            fields: &[("Host", "h"), ("Content-Length", "3")],
            kind: BodyKind::Length(3),
            pieces: &[b"four"],
            ..REQUEST
        },
        Message {
            fields: &[("Host", "h"), ("Content-Length", "3")],
            kind: BodyKind::Length(3),
            pieces: &[b"to"],
            ..REQUEST
        },
        Message {
            fields: chunked,
            kind: BodyKind::Chunked,
            pieces: &[b""],
            ..REQUEST
        },
        // Trailer fields that are only headers (RFC 9110 6.5.1).
        Message {
            fields: chunked,
            kind: BodyKind::Chunked,
            trailers: &[("Content-Length", "1")],
            ..REQUEST
        },
        // Responses (RFC 9110 15; RFC 9112 6.1, 6.3).
        Message {
            status: (99, "x", "GET"),
            ..RESPONSE
        },
        Message {
            status: (600, "x", "GET"),
            ..RESPONSE
        },
        Message {
            status: (200, "a\rb", "GET"),
            ..RESPONSE
        },
        Message {
            status: (204, "", "GET"),
            fields: &[("Content-Length", "0")],
            ..RESPONSE
        },
        Message {
            status: (200, "", "CONNECT"),
            fields: &[("Transfer-Encoding", "chunked")],
            kind: BodyKind::Tunnel,
            ..RESPONSE
        },
        Message {
            status: (200, "", "CONNECT"),
            kind: BodyKind::None,
            ..RESPONSE
        },
        Message {
            status: (200, "", "HEAD"),
            kind: BodyKind::UntilClose,
            ..RESPONSE
        },
        Message {
            status: (200, "", "GET"),
            kind: BodyKind::None,
            ..RESPONSE
        },
        Message {
            status: (200, "", "GET"),
            fields: &[("Transfer-Encoding", "gzip, chunked, gzip")],
            kind: BodyKind::Chunked,
            ..RESPONSE
        },
    ];
    for (i, message) in refused.iter().enumerate() {
        assert!(encode(message).is_err(), "case {i}");
    }
}

#[test]
fn a_refused_call_in_a_body_leaves_the_message_open() {
    let mut encoder = Encoder::<8>::new();
    let mut room = [0u8; 256];
    let mut wire = Vec::new();
    encoder
        .request_line(&mut room, b"POST", b"/", Version::HTTP_11)
        .expect("a request-line");
    encoder.field(&mut room, b"Host", b"h").expect("a field");
    encoder
        .field(&mut room, b"Transfer-Encoding", b"chunked")
        .expect("a field");
    let head = encoder
        .head(&mut room, asked(b"POST"), BodyKind::Chunked)
        .expect("a head");
    wire.extend_from_slice(&room[..head]);
    // Refused calls: no content, a second head, a trailer field that is
    // only a header, one with a control character.
    assert!(encoder.content(0, &mut room).is_err());
    assert!(
        encoder
            .request_line(&mut room, b"GET", b"/", Version::HTTP_11)
            .is_err()
    );
    encoder.last_chunk(&mut room).expect("the last chunk");
    assert!(encoder.field(&mut room, b"Content-Length", b"1").is_err());
    assert!(encoder.field(&mut room, b"X", b"a\rb").is_err());
    // The body still ends, with the trailer field that was accepted.
    encoder
        .field(&mut room, b"Checksum", b"abc")
        .expect("a trailer field");
    let end = encoder.finish(&mut room).expect("the end of the body");
    wire.extend_from_slice(&room[..end]);
    let seen = same_at_every_cut(&wire, None, false);
    assert_eq!(
        seen[1],
        Seen::End(pairs(&[("Checksum", "abc")])),
        "{seen:?}"
    );
}
