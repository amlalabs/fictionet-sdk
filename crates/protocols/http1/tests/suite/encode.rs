//! What the encoder writes, the decoder reads back as the same message;
//! what the decoder would not read back so, the encoder refuses.

use crate::drive;

use drive::{Fields, LIMITS, Seen, same_at_every_cut};
use fictionet_proto_http1::http1::{
    After, BodyKind, ClientSendCtx, Encoder, Knowledge, Known, Limits, Refused, SendContext,
    ServerSendCtx, Version, asked,
};

struct Application;
impl Knowledge for Application {
    fn list_based(&self, _: &[u8]) -> bool {
        false
    }
    fn connection_specific(&self, _: &[u8]) -> bool {
        false
    }
    fn end_to_end(&self, _: &[u8]) -> bool {
        false
    }
    fn trailer_allowed(&self, name: &[u8]) -> bool {
        name.eq_ignore_ascii_case(b"Checksum") || name.eq_ignore_ascii_case(b"X-Empty")
    }
    fn sensitive_field(&self, _: &[u8], _: &[u8]) -> bool {
        false
    }
    fn other_default_port(&self, _: &[u8]) -> Option<&[u8]> {
        None
    }
    fn layer_below(&self, _: &[u8], _: &[u8]) -> bool {
        false
    }
    fn prefers(&self, _: &[u8], _: &[u8]) -> bool {
        false
    }
    fn honors_request(&self, protocols: &[u8]) -> bool {
        protocols == b"websocket"
    }
}

fn client_context(uri: &[u8]) -> SendContext<'_> {
    SendContext::Request(ClientSendCtx {
        target_uri: uri,
        peer_is_11: true,
        to_proxy: false,
        server_wide: false,
        persistent: true,
        waits_for_100: false,
        server_rejected_higher_version: true,
    })
}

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
    let mut encoder = Encoder::<_, 32>::new(Application, LIMITS);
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
    let host = message
        .fields
        .iter()
        .find(|(n, _)| n.eq_ignore_ascii_case("host"))
        .map(|(_, v)| *v)
        .unwrap_or("");
    let target_uri = match message.request {
        Some(("CONNECT", target)) => format!("https://{target}"),
        Some((_, target)) if target.contains(':') => target.to_owned(),
        Some((_, "*")) => format!("http://{host}"),
        Some((_, target)) => format!("http://{host}{target}"),
        None => String::new(),
    };
    let context = match message.request {
        Some((_, target)) => SendContext::Request(ClientSendCtx {
            target_uri: target_uri.as_bytes(),
            peer_is_11: true,
            to_proxy: target.contains(':') && message.request.unwrap().0 != "CONNECT",
            server_wide: target == "*",
            persistent: true,
            waits_for_100: false,
            server_rejected_higher_version: true,
        }),
        None => SendContext::Response(ServerSendCtx {
            method: message.status.2.as_bytes(),
            request_version: Version::HTTP_11,
            request_te: None,
            request_upgrade: Some(b"websocket"),
            get_length: Some(1234),
            upgrade_acceptable: b"websocket",
            persistent: true,
            has_clock: false,
            clock_now: None,
            before_content_read: false,
            client_needs_downgrade: false,
            closes: message.kind == BodyKind::UntilClose,
        }),
    };
    let head = encoder.head(&mut room, context, message.kind)?;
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
            fields: &[("Host", "h.test"), ("Connection", "close, TE")],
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
    let mut encoder = Encoder::<_, 8>::new(Application, LIMITS);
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
        .head(&mut room, client_context(b"http://h/"), BodyKind::Chunked)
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

/// A chunked request with the given encoder limits, up to its trailer
/// section: the wire so far and the encoder.
fn chunked_request(limits: Limits) -> (Encoder<Application, 8>, [u8; 256], Vec<u8>) {
    let mut encoder = Encoder::<_, 8>::new(Application, limits);
    let mut room = [0u8; 256];
    encoder
        .request_line(&mut room, b"POST", b"/", Version::HTTP_11)
        .expect("a request-line");
    encoder.field(&mut room, b"Host", b"h").expect("a field");
    encoder
        .field(&mut room, b"Transfer-Encoding", b"chunked")
        .expect("a field");
    let head = encoder
        .head(&mut room, client_context(b"http://h/"), BodyKind::Chunked)
        .expect("a head");
    let wire = room[..head].to_vec();
    encoder.last_chunk(&mut room).expect("the last chunk");
    (encoder, room, wire)
}

#[test]
fn a_trailer_section_stays_within_the_encoders_own_limits() {
    // LIMITS reads a trailer section of 64 octets: "Checksum: " and a value
    // of 52 octets, then CRLF, is exactly that. The decoder reads it back.
    let value = [b'a'; 53];
    let (mut encoder, mut room, mut wire) = chunked_request(LIMITS);
    assert!(matches!(
        encoder.field(&mut room, b"Checksum", &value),
        Err(Refused::Invalid)
    ));
    encoder
        .field(&mut room, b"Checksum", &value[..52])
        .expect("a section of exactly the limit");
    let end = encoder.finish(&mut room).expect("the end of the body");
    wire.extend_from_slice(&room[..end]);
    let seen = same_at_every_cut(&wire, None, false);
    let full = String::from_utf8(value[..52].to_vec()).expect("ASCII");
    assert_eq!(
        seen[1],
        Seen::End(pairs(&[("Checksum", &full)])),
        "{seen:?}"
    );
    // A second line that would take the section past the limit is refused,
    // and the section keeps the lines before it.
    let (mut encoder, mut room, _) = chunked_request(LIMITS);
    encoder
        .field(&mut room, b"Checksum", &value[..40])
        .expect("a first line");
    assert!(matches!(
        encoder.field(&mut room, b"X-Empty", b"abc"),
        Err(Refused::Invalid)
    ));
    encoder.finish(&mut room).expect("the end of the body");
}

#[test]
fn a_trailer_line_stays_within_the_encoders_own_line_limit() {
    // The head's longest line, "Transfer-Encoding: chunked", is 26 octets.
    let limits = Limits {
        max_field_line: 26,
        ..LIMITS
    };
    let (mut encoder, mut room, _) = chunked_request(limits);
    // "Checksum: " and 17 octets is a line of 27.
    assert!(matches!(
        encoder.field(&mut room, b"Checksum", b"abcdefghijklmnopq"),
        Err(Refused::Invalid)
    ));
    encoder
        .field(&mut room, b"Checksum", b"abcdefghijklmnop")
        .expect("a line of exactly the limit");
    // A head line is held to the same line limit (RFC 9110 2.3;
    // `SectionWithin` in `RequestSendOk` and `ResponseSendOk`).
    let mut encoder = Encoder::<_, 8>::new(Application, limits);
    let mut room = [0u8; 256];
    encoder
        .request_line(&mut room, b"GET", b"/", Version::HTTP_11)
        .expect("a request-line");
    assert!(matches!(
        encoder.field(&mut room, b"Host", b"a-much-longer-host.test"),
        Err(Refused::Invalid)
    ));
    encoder
        .field(&mut room, b"Host", b"short.test")
        .expect("a head line within the limit");
}

#[test]
fn a_header_section_stays_within_the_encoders_own_limit() {
    // "Host: h" CRLF and the empty line make a section of 11 octets.
    let limits = Limits {
        max_header: 10,
        ..LIMITS
    };
    let mut encoder = Encoder::<_, 8>::new(Application, limits);
    let mut room = [0u8; 256];
    encoder
        .request_line(&mut room, b"GET", b"/", Version::HTTP_11)
        .expect("a request-line");
    encoder.field(&mut room, b"Host", b"h").expect("a field");
    assert!(matches!(
        encoder.head(&mut room, client_context(b"http://h/"), BodyKind::None),
        Err(Refused::Invalid)
    ));
    let mut encoder = Encoder::<_, 8>::new(
        Application,
        Limits {
            max_header: 11,
            ..LIMITS
        },
    );
    encoder
        .request_line(&mut room, b"GET", b"/", Version::HTTP_11)
        .expect("a request-line");
    encoder.field(&mut room, b"Host", b"h").expect("a field");
    encoder
        .head(&mut room, client_context(b"http://h/"), BodyKind::None)
        .expect("a section of exactly the limit");
}

fn request_head_allowed(
    ctx: ClientSendCtx<'_>,
    method: &[u8],
    target: &[u8],
    fields: Pairs<'_>,
    kind: BodyKind,
) -> bool {
    let mut encoder = Encoder::<_, 32>::new(Application, LIMITS);
    let mut room = [0u8; 2048];
    if encoder
        .request_line(&mut room, method, target, Version::HTTP_11)
        .is_err()
    {
        return false;
    }
    for (name, value) in fields {
        if encoder
            .field(&mut room, name.as_bytes(), value.as_bytes())
            .is_err()
        {
            return false;
        }
    }
    encoder
        .head(&mut room, SendContext::Request(ctx), kind)
        .is_ok()
}

fn response_context() -> ServerSendCtx<'static> {
    ServerSendCtx {
        method: b"GET",
        request_version: Version::HTTP_11,
        request_te: None,
        request_upgrade: None,
        get_length: None,
        upgrade_acceptable: b"",
        persistent: true,
        has_clock: false,
        clock_now: None,
        before_content_read: false,
        client_needs_downgrade: false,
        closes: false,
    }
}

fn response_head_allowed(
    ctx: ServerSendCtx<'_>,
    status: u16,
    fields: Pairs<'_>,
    kind: BodyKind,
) -> bool {
    let mut encoder = Encoder::<_, 32>::new(Application, LIMITS);
    let mut room = [0u8; 2048];
    if encoder
        .status_line(&mut room, Version::HTTP_11, status, b"")
        .is_err()
    {
        return false;
    }
    for (name, value) in fields {
        if encoder
            .field(&mut room, name.as_bytes(), value.as_bytes())
            .is_err()
        {
            return false;
        }
    }
    encoder
        .head(&mut room, SendContext::Response(ctx), kind)
        .is_ok()
}

#[test]
fn requests_use_the_target_uri_and_the_sender_facts() {
    let ctx = ClientSendCtx {
        target_uri: b"http://h/a?q",
        peer_is_11: true,
        to_proxy: false,
        server_wide: false,
        persistent: true,
        waits_for_100: false,
        server_rejected_higher_version: false,
    };
    assert!(request_head_allowed(
        ctx,
        b"GET",
        b"/a?q",
        &[("Host", "h")],
        BodyKind::None
    ));
    assert!(!request_head_allowed(
        ctx,
        b"GET",
        b"/a",
        &[("Host", "h")],
        BodyKind::None
    ));
    assert!(!request_head_allowed(
        ctx,
        b"GET",
        b"/a?q",
        &[("Host", "other")],
        BodyKind::None
    ));
    assert!(!request_head_allowed(
        ctx,
        b"GET",
        b"/a?q",
        &[("Host", "h"), ("Expect", "100-continue")],
        BodyKind::None
    ));
    assert!(!request_head_allowed(
        ctx,
        b"TRACE",
        b"/a?q",
        &[("Host", "h"), ("Cookie", "secret")],
        BodyKind::None
    ));
    assert!(!request_head_allowed(
        ctx,
        b"GET",
        b"/a?q",
        &[("Host", "h"), ("X", "a"), ("x", "b")],
        BodyKind::None
    ));
    assert!(request_head_allowed(
        ctx,
        b"GET",
        b"/a?q",
        &[("Host", "h"), ("Set-Cookie", "a"), ("set-cookie", "b")],
        BodyKind::None
    ));
    assert!(!request_head_allowed(
        ctx,
        b"GET",
        b"/a?q",
        &[("Host", "h"), ("Connection", "Content-Type")],
        BodyKind::None
    ));
    assert!(!request_head_allowed(
        ctx,
        b"GET",
        b"/a?q",
        &[("Host", "h"), ("TE", "trailers")],
        BodyKind::None
    ));
    assert!(request_head_allowed(
        ctx,
        b"GET",
        b"/a?q",
        &[("Host", "h"), ("Connection", "TE"), ("TE", "trailers")],
        BodyKind::None
    ));
    assert!(!request_head_allowed(
        ctx,
        b"GET",
        b"/a?q",
        &[("Host", "h"), ("Connection", "TE"), ("TE", "chunked")],
        BodyKind::None
    ));
    let fields = &[("Host", "h"), ("Content-Length", "1")];
    assert!(!request_head_allowed(
        ctx,
        b"OPTIONS",
        b"/a?q",
        fields,
        BodyKind::Length(1)
    ));
    assert!(request_head_allowed(
        ctx,
        b"OPTIONS",
        b"/a?q",
        &[
            ("Host", "h"),
            ("Content-Length", "1"),
            ("Content-Type", "text/plain")
        ],
        BodyKind::Length(1)
    ));
    let proxy = ClientSendCtx {
        to_proxy: true,
        ..ctx
    };
    assert!(request_head_allowed(
        proxy,
        b"GET",
        b"http://h/a?q",
        &[("Host", "h")],
        BodyKind::None
    ));
    assert!(!request_head_allowed(
        proxy,
        b"GET",
        b"/a?q",
        &[("Host", "h")],
        BodyKind::None
    ));
    let connect = ClientSendCtx {
        target_uri: b"https://h/",
        ..ctx
    };
    assert!(request_head_allowed(
        connect,
        b"CONNECT",
        b"h:443",
        &[("Host", "h")],
        BodyKind::None
    ));
    assert!(!request_head_allowed(
        connect,
        b"CONNECT",
        b"h:80",
        &[("Host", "h")],
        BodyKind::None
    ));
}

#[test]
fn responses_use_request_codings_upgrade_and_clock_facts() {
    let base = response_context();
    let fields = &[("Transfer-Encoding", "gzip, chunked")];
    assert!(!response_head_allowed(base, 200, fields, BodyKind::Chunked));
    let accepts = ServerSendCtx {
        request_te: Some(b"gzip;q=0.5"),
        ..base
    };
    assert!(response_head_allowed(
        accepts,
        200,
        fields,
        BodyKind::Chunked
    ));
    let refuses = ServerSendCtx {
        request_te: Some(b"gzip;q=0.5,gzip;q=0"),
        ..base
    };
    assert!(!response_head_allowed(
        refuses,
        200,
        fields,
        BodyKind::Chunked
    ));
    let upgrade = &[("Connection", "Upgrade"), ("Upgrade", "websocket")];
    assert!(!response_head_allowed(
        base,
        101,
        upgrade,
        BodyKind::Switched
    ));
    let offered = ServerSendCtx {
        request_upgrade: Some(b"WebSocket"),
        ..base
    };
    assert!(response_head_allowed(
        offered,
        101,
        upgrade,
        BodyKind::Switched
    ));
    let head = ServerSendCtx {
        method: b"HEAD",
        get_length: Some(42),
        ..base
    };
    assert!(response_head_allowed(
        head,
        200,
        &[("Content-Length", "42")],
        BodyKind::None
    ));
    assert!(!response_head_allowed(
        head,
        200,
        &[("Content-Length", "41")],
        BodyKind::None
    ));
    let now = b"Sun, 06 Nov 1994 08:49:37 GMT";
    let clock = ServerSendCtx {
        has_clock: true,
        clock_now: Some(now),
        ..base
    };
    assert!(!response_head_allowed(clock, 204, &[], BodyKind::None));
    assert!(response_head_allowed(
        clock,
        204,
        &[("Date", "Sun, 06 Nov 1994 08:49:37 GMT")],
        BodyKind::None
    ));
    assert!(!response_head_allowed(
        clock,
        204,
        &[("Date", "Sun, 06 Nov 1994 08:49:38 GMT")],
        BodyKind::None
    ));
    assert!(!response_head_allowed(
        base,
        204,
        &[("Date", "Sun, 06 Nov 1994 08:49:37 GMT")],
        BodyKind::None
    ));
    assert!(!response_head_allowed(
        base,
        205,
        &[("Content-Length", "1")],
        BodyKind::Length(1)
    ));
    let early = ServerSendCtx {
        before_content_read: true,
        closes: true,
        ..base
    };
    assert!(!response_head_allowed(
        early,
        400,
        &[],
        BodyKind::UntilClose
    ));
    assert!(response_head_allowed(
        early,
        400,
        &[("Connection", "close")],
        BodyKind::UntilClose
    ));
}

fn response_head_allowed_known(
    ctx: ServerSendCtx<'_>,
    status: u16,
    fields: Pairs<'_>,
    kind: BodyKind,
) -> bool {
    let mut encoder = Encoder::<_, 32>::new(Known, LIMITS);
    let mut room = [0u8; 2048];
    if encoder
        .status_line(&mut room, Version::HTTP_11, status, b"OK")
        .is_err()
    {
        return false;
    }
    for (name, value) in fields {
        if encoder
            .field(&mut room, name.as_bytes(), value.as_bytes())
            .is_err()
        {
            return false;
        }
    }
    encoder
        .head(&mut room, SendContext::Response(ctx), kind)
        .is_ok()
}

fn request_head_allowed_known(fields: Pairs<'_>) -> bool {
    let mut encoder = Encoder::<_, 32>::new(Known, LIMITS);
    let mut room = [0u8; 2048];
    if encoder
        .request_line(&mut room, b"GET", b"/", Version::HTTP_11)
        .is_err()
    {
        return false;
    }
    for (name, value) in fields {
        if encoder
            .field(&mut room, name.as_bytes(), value.as_bytes())
            .is_err()
        {
            return false;
        }
    }
    encoder
        .head(
            &mut room,
            client_context(b"http://example.test/"),
            BodyKind::None,
        )
        .is_ok()
}

#[test]
fn known_accepts_repeated_standard_list_headers_and_rejects_singletons() {
    let base = ServerSendCtx {
        method: b"GET",
        request_version: Version::HTTP_11,
        request_te: None,
        request_upgrade: None,
        get_length: None,
        upgrade_acceptable: b"",
        persistent: true,
        has_clock: false,
        clock_now: None,
        before_content_read: false,
        client_needs_downgrade: false,
        closes: false,
    };

    let list_response_headers: &[(&str, &str, &str)] = &[
        ("Vary", "Accept-Encoding", "Accept-Language"),
        ("vary", "Origin", "User-Agent"),
        ("Cache-Control", "public", "max-age=60"),
        ("Link", "</a.css>; rel=preload", "</b.js>; rel=preload"),
        (
            "Content-Security-Policy",
            "default-src 'self'",
            "img-src https:",
        ),
        (
            "Content-Security-Policy-Report-Only",
            "default-src 'self'",
            "script-src 'none'",
        ),
        (
            "WWW-Authenticate",
            "Basic realm=\"a\"",
            "Bearer realm=\"b\"",
        ),
        ("Allow", "GET", "HEAD"),
        ("Via", "1.1 a.example", "1.1 b.example"),
        ("Warning", "199 - \"a\"", "299 - \"b\""),
        ("Accept-Ranges", "bytes", "none"),
        ("Content-Encoding", "gzip", "br"),
        ("Content-Language", "en", "fr"),
        (
            "Proxy-Authenticate",
            "Basic realm=\"p1\"",
            "Digest realm=\"p2\"",
        ),
        ("Access-Control-Allow-Headers", "X-A", "X-B"),
        ("Access-Control-Allow-Methods", "GET", "POST"),
        ("Access-Control-Expose-Headers", "X-One", "X-Two"),
        ("Timing-Allow-Origin", "https://a.test", "https://b.test"),
        ("Permissions-Policy", "camera=()", "microphone=()"),
        ("Accept-CH", "Sec-CH-UA", "Sec-CH-UA-Mobile"),
        ("Server-Timing", "db;dur=12", "app;dur=34"),
        ("X-Content-Type-Options", "nosniff", "nosniff"),
    ];

    // Sanity check: single singleton header with Content-Length: 0 is accepted.
    assert!(response_head_allowed_known(
        base,
        200,
        &[("Content-Length", "0"), ("Location", "https://a.test/")],
        BodyKind::Length(0),
    ));

    for &(name, first, second) in list_response_headers {
        assert!(
            Known.list_based(name.as_bytes()),
            "Known::list_based should accept {name}"
        );
        assert!(
            response_head_allowed_known(
                base,
                200,
                &[("Content-Length", "0"), (name, first), (name, second)],
                BodyKind::Length(0),
            ),
            "Encoder with Known should accept repeated {name}"
        );
    }

    let list_request_headers: &[(&str, &str, &str)] = &[
        ("Accept", "text/html", "application/xhtml+xml"),
        ("Accept-Charset", "utf-8", "iso-8859-1"),
        ("Accept-Encoding", "gzip", "br"),
        ("Accept-Language", "en-US", "fr"),
        ("Forwarded", "for=192.0.2.1", "for=198.51.100.2"),
        ("X-Forwarded-For", "192.0.2.1", "198.51.100.2"),
        ("If-Match", "\"v1\"", "\"v2\""),
        ("If-None-Match", "\"v1\"", "\"v2\""),
        ("Access-Control-Request-Headers", "X-A", "X-B"),
    ];

    for &(name, first, second) in list_request_headers {
        assert!(
            Known.list_based(name.as_bytes()),
            "Known::list_based should accept {name}"
        );
        assert!(
            request_head_allowed_known(&[("Host", "example.test"), (name, first), (name, second)]),
            "Encoder with Known should accept repeated request header {name}"
        );
    }

    // Single-value headers must remain rejected when repeated.
    let single_response_headers: &[(&str, &str, &str)] = &[
        ("Location", "https://a.test/", "https://b.test/"),
        ("Content-Type", "text/plain", "text/html"),
        ("ETag", "\"a\"", "\"b\""),
        ("Server", "a", "b"),
        (
            "Date",
            "Sun, 06 Nov 1994 08:49:37 GMT",
            "Sun, 06 Nov 1994 08:49:37 GMT",
        ),
        ("Age", "10", "20"),
        (
            "Last-Modified",
            "Sun, 06 Nov 1994 08:49:37 GMT",
            "Sun, 06 Nov 1994 08:49:37 GMT",
        ),
    ];

    for &(name, first, second) in single_response_headers {
        assert!(
            !Known.list_based(name.as_bytes()),
            "Known::list_based must reject singleton {name}"
        );
        assert!(
            !response_head_allowed_known(
                base,
                200,
                &[("Content-Length", "0"), (name, first), (name, second)],
                BodyKind::Length(0),
            ),
            "Encoder with Known must reject repeated singleton {name}"
        );
    }

    assert!(!Known.list_based(b"Content-Length"));
    assert!(!response_head_allowed_known(
        base,
        200,
        &[("Content-Length", "0"), ("Content-Length", "0")],
        BodyKind::Length(0),
    ));

    assert!(!Known.list_based(b"Host"));
    assert!(!request_head_allowed_known(&[
        ("Host", "a.test"),
        ("Host", "b.test"),
    ]));
}

#[test]
fn short_room_is_retryable_for_heads_and_trailers() {
    let mut encoder = Encoder::<_, 8>::new(Application, LIMITS);
    let mut room = [0u8; 256];
    let context = || SendContext::Response(response_context());
    encoder
        .status_line(&mut room, Version::HTTP_11, 200, b"")
        .expect("a status line");
    encoder
        .field(&mut room, b"Transfer-Encoding", b"chunked")
        .expect("a field");
    encoder
        .field(&mut room, b"Trailer", b"Checksum")
        .expect("a field");

    let head = b"HTTP/1.1 200 \r\nTransfer-Encoding: chunked\r\nTrailer: Checksum\r\n\r\n";
    let mut wrong = Vec::new();
    for size in 0..head.len() {
        let before = room;
        let result = encoder.head(&mut room[..size], context(), BodyKind::Chunked);
        if !matches!(result, Err(Refused::Room)) {
            wrong.push(("head", size, result));
        }
        assert_eq!(room, before);
    }
    let length = encoder
        .head(&mut room, context(), BodyKind::Chunked)
        .expect("the same head in sufficient room");
    assert_eq!(&room[..length], head);

    encoder.last_chunk(&mut room).expect("the last chunk");
    encoder
        .field(&mut room, b"Checksum", b"abc")
        .expect("a trailer");
    let trailers = b"0\r\nChecksum: abc\r\n\r\n";
    for size in 0..trailers.len() {
        let before = room;
        let result = encoder.finish(&mut room[..size]);
        if !matches!(result, Err(Refused::Room)) {
            wrong.push(("trailers", size, result));
        }
        assert_eq!(room, before);
    }
    let length = encoder
        .finish(&mut room)
        .expect("the same trailers in sufficient room");
    assert_eq!(&room[..length], trailers);
    assert!(wrong.is_empty(), "short room reported as {wrong:?}");
}
