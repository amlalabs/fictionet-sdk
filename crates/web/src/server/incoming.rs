use crate::{Field, MAX_FIELDS, Origin, Request, Scheme, channel::Channel, connection::Connection};
use alloc::{
    string::{String, ToString},
    vec::Vec,
};
use fictionet_core::Endpoint;
use fictionet_proto_http1::http1::{BodyKind, Form};

/// A snapshot of the borrowed decoder fields. No content is stored here.
#[derive(Clone)]
pub(super) struct Incoming {
    scheme: Scheme,
    host: String,
    port: u16,
    method: String,
    target: String,
    fields: Vec<Field>,
    length: Option<u64>,
}
impl Incoming {
    pub(super) fn read<T: Channel>(c: &Connection, channel: &T) -> Result<Self, u16> {
        let engine = &c.engine;
        if engine.fields() > MAX_FIELDS {
            return Err(431);
        }
        let h = engine.request();
        let bytes = engine.octets();
        let host = h.host_info.and_then(|s| s.of(bytes)).ok_or(400u16)?;
        let scheme = T::SCHEME;
        let default_port = match scheme {
            Scheme::Http => 80,
            Scheme::Https => 443,
        };
        let (host, port) = authority(
            core::str::from_utf8(host).map_err(|_| 400u16)?,
            default_port,
        )?;
        if !channel.serves(&host) {
            return Err(421);
        }
        let method = core::str::from_utf8(h.method.of(bytes).ok_or(400u16)?).map_err(|_| 400u16)?;
        let target = core::str::from_utf8(h.target.of(bytes).ok_or(400u16)?).map_err(|_| 400u16)?;
        let target = match h.form {
            Form::Absolute => absolute(target, scheme)?,
            Form::Authority => return Err(405),
            Form::Origin | Form::Asterisk => target.to_string(),
        };
        if h.codings != 0 {
            return Err(501);
        }
        let length = match h.kind {
            BodyKind::Length(n) => Some(n),
            BodyKind::None => Some(0),
            BodyKind::Chunked => None,
            _ => return Err(400),
        };
        Ok(Self {
            scheme,
            host,
            port,
            method: method.into(),
            target,
            fields: c.fields(),
            length,
        })
    }
    pub(super) fn view(&self, peer: Endpoint) -> Request<'_> {
        Request {
            origin: Origin {
                scheme: self.scheme,
                host: &self.host,
                port: self.port,
            },
            peer,
            method: &self.method,
            path_and_query: &self.target,
            fields: &self.fields,
            length: self.length,
        }
    }
}

fn authority(raw: &str, default_port: u16) -> Result<(String, u16), u16> {
    let (host, port) = match raw.rsplit_once(':') {
        Some((host, port)) if !raw.ends_with(']') => {
            let port = if port.is_empty() {
                default_port
            } else {
                port.parse::<u16>().map_err(|_| 400u16)?
            };
            (host, port)
        }
        _ => (raw, default_port),
    };
    if host.is_empty() || port == 0 {
        return Err(400);
    }
    Ok((host.to_ascii_lowercase(), port))
}

fn absolute(target: &str, expected: Scheme) -> Result<String, u16> {
    let (scheme, tail) = target.split_once("://").ok_or(400u16)?;
    if !scheme.eq_ignore_ascii_case(match expected {
        Scheme::Http => "http",
        Scheme::Https => "https",
    }) {
        return Err(421);
    }
    let Some(at) = tail.find(['/', '?']) else {
        return Ok("/".into());
    };
    let path = &tail[at..];
    Ok(if path.starts_with('?') {
        alloc::format!("/{path}")
    } else {
        path.into()
    })
}
