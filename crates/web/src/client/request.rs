//! Build the engine's head parts once, keeping the upload with the caller
//! until the engine accepts the request.

use alloc::format;
use alloc::string::{String, ToString};
use core::net::Ipv6Addr;

use fictionet_engine_http1::{Command, RequestContext};
use fictionet_proto_http1::http1::{BodyKind, Version};

use crate::head::{Head, reserved};
use crate::{Body, Error, MAX_LINE, MAX_METHOD, MAX_TARGET, Origin, Outgoing, Scheme, Shared};

pub(super) fn authority(origin: Origin<'_>) -> Result<String, Error> {
    let host = origin.host;
    if host.len() > MAX_LINE {
        return Err(Error::Limit);
    }
    let valid = match host.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
        Some(literal) => literal.parse::<Ipv6Addr>().is_ok(),
        None => {
            !host.is_empty()
                && host
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'.' | b'_'))
        }
    };
    if !matches!(origin.scheme, Scheme::Http) || !valid || origin.port == 0 {
        return Err(Error::Invalid);
    }
    Ok(if origin.port == 80 {
        host.to_string()
    } else {
        format!("{host}:{}", origin.port)
    })
}

pub(super) fn prepare<B: Body>(
    authority: &str,
    request: &Outgoing<B>,
    max_body: u64,
) -> Result<(Command<Shared, Head>, BodyKind, bool), Error> {
    let path = &request.path_and_query;
    let server_wide = path == "*" && request.method == "OPTIONS";
    if (!path.starts_with('/') && !server_wide) || request.method == "CONNECT" {
        return Err(Error::Invalid);
    }
    if path.len() > MAX_TARGET || request.method.len() > MAX_METHOD {
        return Err(Error::Limit);
    }
    let mut head = Head::default();
    let method = head.add(request.method.as_bytes());
    let mut uri = head.add(b"http://");
    uri.end = head.add(authority.as_bytes()).end;
    let target = head.add(path.as_bytes());
    if !server_wide {
        uri.end = target.end;
    }

    head.field("Host", authority.as_bytes())?;
    let kind = match request.body.remaining() {
        Some(n) if n > max_body => return Err(Error::Limit),
        Some(0) if !matches!(request.method.as_str(), "POST" | "PUT" | "PATCH") => BodyKind::None,
        Some(n) => {
            head.field("Content-Length", n.to_string().as_bytes())?;
            BodyKind::Length(n)
        }
        None => {
            head.field("Transfer-Encoding", b"chunked")?;
            BodyKind::Chunked
        }
    };
    let mut wait = false;
    for (name, value) in &request.fields {
        if reserved(name) {
            return Err(Error::Invalid);
        }
        if name.eq_ignore_ascii_case("expect") {
            if wait || !value.eq_ignore_ascii_case(b"100-continue") {
                return Err(Error::Invalid);
            }
            wait = true;
        }
        head.field(name, value)?;
    }
    let cmd = Command::Request {
        head,
        context: RequestContext {
            target_uri: uri,
            to_proxy: false,
            server_wide,
            server_rejected_higher_version: false,
        },
        method,
        target,
        version: Version::HTTP_11,
        room: Shared::default(),
        kind,
        wait,
    };
    Ok((cmd, kind, wait))
}
