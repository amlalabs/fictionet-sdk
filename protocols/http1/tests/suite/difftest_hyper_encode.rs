//! hyper 1.12.0's HTTP/1 encode tests (src/proto/h1/encode.rs: chunked,
//! length, eof, chunked_with_invalid_trailers; src/proto/h1/role.rs:
//! test_client_request_encode_explicit_transfer_encoding_removes_content_length)
//! as scenarios for our encoder. Octets are not compared: the RFC lets
//! senders differ in them (hex digit case in a chunk size, RFC 9112 7.1).
//! What the encoder writes is read back by the decoder.

use crate::drive;

use drive::{LIMITS, Seen, same_at_every_cut};
use fictionet_proto_http1::http1::{
    BodyKind, ClientSendCtx, Encoder, Knowledge, Refused, SendContext, Version,
};

/// An application that takes every field as allowed in a trailer section,
/// and knows no other extension. What the RFC says of the fields it
/// defines still applies (`Knowledge`: known definitions are applied in
/// addition to these lookups).
struct AnyTrailer;
impl Knowledge for AnyTrailer {
    fn list_based(&self, _: &[u8]) -> bool {
        false
    }
    fn connection_specific(&self, _: &[u8]) -> bool {
        false
    }
    fn end_to_end(&self, _: &[u8]) -> bool {
        false
    }
    fn trailer_allowed(&self, _: &[u8]) -> bool {
        true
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
    fn honors_request(&self, _: &[u8]) -> bool {
        false
    }
}

fn context() -> SendContext<'static> {
    SendContext::Request(ClientSendCtx {
        target_uri: b"http://h/",
        peer_is_11: true,
        to_proxy: false,
        server_wide: false,
        persistent: true,
        waits_for_100: false,
        server_rejected_higher_version: true,
    })
}

type Sender = Encoder<AnyTrailer, 16>;

/// A POST head with `fields` after Host, ended for a body of `kind`.
fn post(
    encoder: &mut Sender,
    room: &mut [u8],
    fields: &[(&str, &str)],
    kind: BodyKind,
) -> Result<usize, Refused> {
    encoder.request_line(room, b"POST", b"/", Version::HTTP_11)?;
    encoder.field(room, b"Host", b"h")?;
    for (name, value) in fields {
        encoder.field(room, name.as_bytes(), value.as_bytes())?;
    }
    encoder.head(room, context(), kind)
}

/// Sends `content` with `encoder` into `wire`.
fn send(encoder: &mut Sender, wire: &mut Vec<u8>, content: &[u8]) -> Result<(), Refused> {
    let mut room = [0u8; 64];
    let before = encoder.content(content.len(), &mut room)?;
    wire.extend_from_slice(&room[..before]);
    wire.extend_from_slice(content);
    let after = encoder.content_end(&mut room)?;
    wire.extend_from_slice(&room[..after]);
    Ok(())
}

/// encode.rs `chunked`: two chunks and the end; the decoder reads the
/// content back whole and the body ended.
#[test]
fn chunks_are_read_back_as_sent() {
    let mut encoder = Sender::new(AnyTrailer, LIMITS);
    let mut room = [0u8; 256];
    let head = post(
        &mut encoder,
        &mut room,
        &[("Transfer-Encoding", "chunked")],
        BodyKind::Chunked,
    )
    .expect("a head");
    let mut wire = room[..head].to_vec();
    send(&mut encoder, &mut wire, b"foo bar").expect("a chunk");
    send(&mut encoder, &mut wire, b"baz quux herp").expect("a chunk");
    let end = encoder.finish(&mut room).expect("the end");
    wire.extend_from_slice(&room[..end]);
    let seen = same_at_every_cut(&wire, None, false);
    assert_eq!(seen[1], Seen::Content(b"foo barbaz quux herp".to_vec()));
    assert_eq!(seen[2], Seen::End(Vec::new()));
}

/// encode.rs `length`: a body of 8 octets cannot end after 7, and takes no
/// more than its length. hyper cuts content past the length to fit; the
/// encoder refuses it. (c) RFC 9110 8.6: a sender MUST NOT send content
/// longer than its Content-Length; both keep to it.
#[test]
fn a_body_of_a_known_length_takes_that_length_exactly() {
    let mut encoder = Sender::new(AnyTrailer, LIMITS);
    let mut room = [0u8; 256];
    let head = post(
        &mut encoder,
        &mut room,
        &[("Content-Length", "8")],
        BodyKind::Length(8),
    )
    .expect("a head");
    let mut wire = room[..head].to_vec();
    send(&mut encoder, &mut wire, b"foo bar").expect("7 of 8 octets");
    assert!(encoder.finish(&mut room).is_err(), "ended an octet short");
    assert!(
        send(&mut encoder, &mut wire, b"baz").is_err(),
        "3 octets where 1 is left"
    );
    send(&mut encoder, &mut wire, b"b").expect("the last octet");
    let end = encoder.finish(&mut room).expect("the end");
    wire.extend_from_slice(&room[..end]);
    let seen = same_at_every_cut(&wire, None, false);
    assert_eq!(seen[1], Seen::Content(b"foo barb".to_vec()));
    assert_eq!(seen[2], Seen::End(Vec::new()));
}

/// role.rs
/// test_client_request_encode_explicit_transfer_encoding_removes_content_length:
/// hyper drops each of these Content-Length values from a head with
/// Transfer-Encoding. The encoder writes no such head. (c) RFC 9112 6.2: a
/// sender MUST NOT send Content-Length in a message with Transfer-Encoding;
/// hyper removes the field, the encoder refuses the head.
#[test]
fn a_head_with_both_content_length_and_transfer_encoding_is_not_written() {
    let lengths: &[&[&str]] = &[
        &["10"],
        &[""],
        &["abc"],
        &["+10"],
        &["18446744073709551616"],
        &["10", "11"],
        &["10, 11"],
        &["10", "abc"],
    ];
    for values in lengths {
        for kind in [BodyKind::Chunked, BodyKind::Length(10)] {
            let mut encoder = Sender::new(AnyTrailer, LIMITS);
            let mut room = [0u8; 512];
            let mut fields: Vec<(&str, &str)> =
                values.iter().map(|v| ("Content-Length", *v)).collect();
            fields.push(("Transfer-Encoding", "chunked"));
            assert!(
                post(&mut encoder, &mut room, &fields, kind).is_err(),
                "{values:?} with {kind:?}"
            );
        }
    }
}

/// encode.rs chunked_with_invalid_trailers: hyper sends none of these
/// fields in a trailer section, though the application named them all in
/// Trailer. Each is one RFC 9110 6.5.1 says cannot be processed outside the
/// header section: framing (Content-Length, Transfer-Encoding), routing
/// (Host), authentication (Authorization), request modifiers
/// (Cache-Control, RFC 9111 5.2; Max-Forwards, RFC 9110 7.6.2; TE),
/// response control data, or how to process the content (Content-Encoding,
/// Content-Type, Content-Range and Trailer, which 6.5.1 names). A sender
/// MUST NOT generate a trailer field unless the field's definition permits
/// it, and none of these definitions does. Set-Cookie, also on hyper's
/// list, is not an RFC 9110 field and is left out.
const NOT_TRAILERS: &[&str] = &[
    "Authorization",
    "Cache-Control",
    "Content-Encoding",
    "Content-Length",
    "Content-Range",
    "Content-Type",
    "Host",
    "Max-Forwards",
    "Trailer",
    "Transfer-Encoding",
    "TE",
];

/// Whether the encoder sends `name` as a trailer field.
fn sends_as_trailer(name: &str) -> bool {
    let mut encoder = Sender::new(AnyTrailer, LIMITS);
    let mut room = [0u8; 256];
    let head = post(
        &mut encoder,
        &mut room,
        &[("Transfer-Encoding", "chunked")],
        BodyKind::Chunked,
    )
    .expect("a head");
    let mut wire = room[..head].to_vec();
    send(&mut encoder, &mut wire, b"abc").expect("a chunk");
    encoder.last_chunk(&mut room).expect("the last chunk");
    if encoder.field(&mut room, name.as_bytes(), b"x").is_err() {
        return false;
    }
    encoder.finish(&mut room).is_ok()
}

/// The fields of `NOT_TRAILERS` that finding 3 found sent as trailers,
/// when `headerOnlyField` (spec) and `header_only` (send.rs) listed twelve
/// names and left these to the application's `trailer_allowed`. Both now
/// list every field RFC 9110, RFC 9111 and RFC 9112 define whose
/// definition does not permit it in trailers.
const FINDING_3: &[&str] = &[
    "Cache-Control",
    "Content-Encoding",
    "Content-Range",
    "Max-Forwards",
];

#[test]
fn fields_the_rfc_keeps_out_of_trailers_are_not_sent_there() {
    let sent: Vec<&str> = NOT_TRAILERS
        .iter()
        .copied()
        .filter(|name| !FINDING_3.contains(name))
        .filter(|name| sends_as_trailer(name))
        .collect();
    assert!(sent.is_empty(), "sent as trailers: {sent:?}");
}

#[test]
fn content_coding_range_and_request_modifiers_are_not_sent_as_trailers() {
    let sent: Vec<&str> = FINDING_3
        .iter()
        .copied()
        .filter(|name| sends_as_trailer(name))
        .collect();
    assert!(sent.is_empty(), "sent as trailers: {sent:?}");
}

/// The fields whose definitions permit them in trailers are sent when the
/// application allows them: ETag (RFC 9110 8.8.3: "A sender MAY send the
/// ETag field in a trailer section"), Accept-Ranges (14.3: "MAY be sent in
/// a trailer section"), and Authentication-Info (11.6.3) and
/// Proxy-Authentication-Info (11.7.3), which "can be sent as a trailer
/// field ... when the authentication scheme explicitly allows this", a
/// fact of the application's.
#[test]
fn fields_whose_definitions_permit_trailers_are_sent_there() {
    let refused: Vec<&str> = [
        "ETag",
        "Accept-Ranges",
        "Authentication-Info",
        "Proxy-Authentication-Info",
    ]
    .into_iter()
    .filter(|name| !sends_as_trailer(name))
    .collect();
    assert!(refused.is_empty(), "refused as trailers: {refused:?}");
}

/// An extension field the application allows is sent: the refusals above
/// are about the fields, not trailers as such.
#[test]
fn an_extension_field_the_application_allows_is_sent_as_a_trailer() {
    assert!(sends_as_trailer("Chunky-Trailer"));
}
