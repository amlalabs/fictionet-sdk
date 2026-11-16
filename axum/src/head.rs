//! Message heads: from the engine's bytes to `http` types, and back.

use crate::connection::HEAD;
use axum::http::{
    HeaderMap, HeaderName, HeaderValue, Method, StatusCode, Uri, Version, header, request, response,
};
use fictionet_codec::Fed;
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_protocols::http1::{self, Event, Message};

/// Reads a head the engine has already accepted, with the engine's own
/// parser, so both read it the same way.
fn read(mut parser: Message<HEAD>, head: &[u8]) -> Option<(Event, HeaderMap)> {
    let mut source = Piece::new(head);
    let mut line = None;
    let mut fields = HeaderMap::new();
    loop {
        let progress = parser.step(Time(0), &mut source).is_some();
        match parser.next() {
            Some(Ok(Fed::More(event) | Fed::Last(event))) => match event {
                Event::Request { .. } | Event::Status { .. } => line = Some(event),
                Event::Field { name, value } => {
                    fields.append(
                        HeaderName::from_bytes(name.of(head)?).ok()?,
                        HeaderValue::from_bytes(value.of(head)?).ok()?,
                    );
                }
                Event::Head { .. } => return Some((line?, fields)),
                _ => {}
            },
            Some(Err(_)) => return None,
            None if !progress => return None,
            None => {}
        }
    }
}

fn version(version: http1::Version) -> Version {
    match version {
        http1::Version::Http10 => Version::HTTP_10,
        http1::Version::Http11 => Version::HTTP_11,
    }
}

pub(crate) fn request(head: &[u8]) -> Option<request::Parts> {
    let (line, fields) = read(Message::request(), head)?;
    let Event::Request {
        method,
        target,
        version: read,
    } = line
    else {
        return None;
    };
    let (mut parts, ()) = request::Request::new(()).into_parts();
    parts.method = Method::from_bytes(method.of(head)?).ok()?;
    parts.uri = Uri::try_from(target.of(head)?).ok()?;
    parts.version = version(read);
    parts.headers = fields;
    Some(parts)
}

pub(crate) fn response(head: &[u8], method: http1::Method) -> Option<response::Parts> {
    let (line, fields) = read(Message::response(method), head)?;
    let Event::Status {
        status,
        version: read,
        ..
    } = line
    else {
        return None;
    };
    let (mut parts, ()) = response::Response::new(()).into_parts();
    parts.status = StatusCode::from_u16(status).ok()?;
    parts.version = version(read);
    parts.headers = fields;
    Some(parts)
}

fn field(out: &mut Vec<u8>, name: &[u8], value: &[u8]) {
    out.extend_from_slice(name);
    out.extend_from_slice(b": ");
    out.extend_from_slice(value);
    out.extend_from_slice(b"\r\n");
}

/// The fields a message's sender chose, without the ones that say how the
/// body is framed. Those are written by this crate, which does the framing.
fn fields(out: &mut Vec<u8>, fields: &HeaderMap, keep_length: bool) {
    for (name, value) in fields {
        let framing =
            name == header::TRANSFER_ENCODING || (name == header::CONTENT_LENGTH && !keep_length);
        if !framing {
            field(out, name.as_str().as_bytes(), value.as_bytes());
        }
    }
}

/// How the bytes after a head are framed.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Rest {
    /// No body follows. A length the sender named stays in the head, as in
    /// the answer to a HEAD request.
    None,
    Length(u64),
    Chunked,
    /// The body runs until the connection closes.
    Close,
}

fn framing(out: &mut Vec<u8>, rest: Rest) {
    match rest {
        Rest::None => {}
        Rest::Length(length) => field(out, b"content-length", length.to_string().as_bytes()),
        Rest::Chunked => field(out, b"transfer-encoding", b"chunked"),
        Rest::Close => field(out, b"connection", b"close"),
    }
    out.extend_from_slice(b"\r\n");
}

pub(crate) fn put_response(parts: &response::Parts, rest: Rest) -> Vec<u8> {
    let mut out = Vec::with_capacity(256);
    out.extend_from_slice(b"HTTP/1.1 ");
    out.extend_from_slice(parts.status.as_str().as_bytes());
    out.push(b' ');
    out.extend_from_slice(parts.status.canonical_reason().unwrap_or("").as_bytes());
    out.extend_from_slice(b"\r\n");
    fields(&mut out, &parts.headers, rest == Rest::None);
    framing(&mut out, rest);
    out
}

/// A request head, or none if the request names no host.
pub(crate) fn put_request(parts: &request::Parts, rest: Rest) -> Option<Vec<u8>> {
    let mut out = Vec::with_capacity(256);
    out.extend_from_slice(parts.method.as_str().as_bytes());
    out.push(b' ');
    let target = parts
        .uri
        .path_and_query()
        .map_or("/", |target| target.as_str());
    out.extend_from_slice(target.as_bytes());
    out.extend_from_slice(b" HTTP/1.1\r\n");
    if !parts.headers.contains_key(header::HOST) {
        field(
            &mut out,
            b"host",
            parts.uri.authority()?.as_str().as_bytes(),
        );
    }
    fields(&mut out, &parts.headers, false);
    framing(&mut out, rest);
    Some(out)
}
