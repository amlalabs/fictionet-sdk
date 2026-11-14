use fictionet::stdlib::protocols::fields::{self, Fields, record_size};

use fictionet::stdlib::protocols::http1::{
    Authority, Error, FieldRef, Target, TargetForm, Version, valid_authority,
};
use fictionet::{Budget, Chunk};
use fictionet_buf::Audit;

/// A handler's request, retaining its head and body storage.
#[derive(Audit)]
pub struct Request {
    /// The request's method, target and fields.
    pub head: Head,
    /// The received body.
    pub body: super::Body,
    /// The selected site and trusted connection metadata.
    #[audit(skip)]
    pub site: Site,
}

/// Routing and connection metadata, independent of client headers.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Site {
    /// The registered site name, or requested host for a fallback; empty before routing.
    pub name: std::sync::Arc<str>,
    /// The name received in the TLS hello.
    pub sni: Option<std::sync::Arc<str>>,
    /// The connection's scheme.
    pub scheme: http::uri::Scheme,
    /// The local connection port.
    pub port: u16,
    /// How routing selected the handler.
    pub routing: super::Routing,
}

impl Site {
    /// Metadata for a connection before a virtual host has been selected.
    /// Construct once per connection and clone for each request.
    pub fn connection(conn: &fictionet::stdlib::network::ConnInfo) -> Self {
        Self {
            name: std::sync::Arc::from(""),
            sni: conn.sni.clone(),
            scheme: if conn.tls {
                http::uri::Scheme::HTTPS
            } else {
                http::uri::Scheme::HTTP
            },
            port: conn.local.map_or(0, |a| a.port()),
            routing: super::Routing::Fallback,
        }
    }
}

/// A request head in one block of [`Fields`]: the pseudo-fields first,
/// `:method` and the target's (`:path` for HTTP/1; `:scheme`,
/// `:authority` and `:path` as an HTTP/2 client sent them), then the
/// fields, which keep their order, duplicates and spelling. An HTTP/2 head
/// is the block HPACK decoded into, unchanged. Cloning shares the block
/// without allocating.
#[derive(Audit, Clone)]
pub struct Head {
    fields: Fields,
    /// How many of the records are pseudo-fields.
    pseudo: usize,
    #[audit(skip)]
    pub(crate) target_form: Target,
    #[audit(skip)]
    pub(crate) version: Version,
}


impl Head {

    /// The block size [`in_block`](Self::in_block) needs for `method` and
    /// `target`, before the fields. `None` past what a record can hold.
    pub(crate) fn start_size(method: usize, target: usize) -> Option<usize> {
        record_size(b":method".len(), method)?.checked_add(record_size(b":path".len(), target)?)
    }

    /// Builds an explicitly allocated head. HTTP validation happens when
    /// writing it; decoders validate before handing a head to a service.
    pub fn new<N: AsRef<str>, V: AsRef<[u8]>>(
        method: &str,
        target: &str,
        version: Version,
        fields: impl IntoIterator<Item = (N, V)>,
    ) -> Self {
        let unlimited = Budget::unlimited();
        let mut records = Fields::new();
        let pseudo = [(&b":method"[..], method), (b":path", target)];
        for (name, value) in pseudo {
            assert!(
                records.push(&unlimited, name, value.as_bytes()),
                "an unlimited budget"
            );
        }
        for (name, value) in fields {
            let (name, value) = (name.as_ref().as_bytes(), value.as_ref());
            assert!(records.push(&unlimited, name, value), "an unlimited budget");
        }
        Self {
            fields: records,
            pseudo: 2,
            target_form: Target::classify(method, target),
            version,
        }
    }

    /// A head written into `block`, an empty chunk its taker paid for:
    /// `method` and `target` now, the fields with [`push`](Self::push).
    pub(crate) fn in_block(
        block: Chunk,
        method: &str,
        target: &str,
        version: Version,
    ) -> Result<Self, Error> {
        if !block.is_empty() {
            return Err(Error::HeadTooLong);
        }
        let mut fields = Fields::in_block(block);
        if !fields.push_in_place(b":method", method.as_bytes())
            || !fields.push_in_place(b":path", target.as_bytes())
        {
            return Err(Error::HeadTooLong);
        }
        Ok(Self {
            fields,
            pseudo: 2,
            target_form: Target::classify(method, target),
            version,
        })
    }

    /// The head of an HTTP/2 or HTTP/3 request, in the block its connection decoded
    /// it into: `fields` holds the pseudo-fields first, and the connection
    /// checked their HTTP pseudo-field and field rules. `None` for a method,
    /// scheme, authority or path that is not visible ASCII.
    /// An invalid visible authority is retained with no host for routing.
    pub(crate) fn multiplexed(fields: Fields, version: Version) -> Option<Self> {
        let pseudo = fields
            .iter()
            .take_while(|(name, _)| name.starts_with(b":"))
            .count();
        let visible = |value: &[u8]| value.iter().all(|b| b.is_ascii_graphic());
        let pseudo_visible = fields.iter().take(pseudo).all(|(_, value)| visible(value));
        if !pseudo_visible {
            return None;
        }
        let path = std::str::from_utf8(fields.get(b":path").unwrap_or_default()).ok()?;
        let form = if fields.get(b":method") == Some(b"CONNECT".as_slice())
            && fields.get(b":path").is_none()
        {
            TargetForm::Authority
        } else if path == "*" {
            TargetForm::Asterisk
        } else {
            TargetForm::Origin
        };
        let target = if matches!(form, TargetForm::Authority) {
            std::str::from_utf8(fields.get(b":authority").unwrap_or_default()).ok()?
        } else {
            path
        };
        let require_port = matches!(form, TargetForm::Authority);
        let authority = match fields.get(b":authority") {
            Some(value) if valid_authority(value, require_port) => {
                Authority::Pseudo(0..value.len())
            }
            Some(_) => Authority::Invalid,
            None if require_port => Authority::Invalid,
            None => Authority::Host,
        };
        let target_form = Target::new(form, target, 0, authority);
        Some(Self {
            fields,
            pseudo,
            target_form,
            version,
        })
    }

    /// Appends a field in the block's room. A field past it, or a block
    /// another holder shares, changes nothing.
    pub(crate) fn push(&mut self, name: &str, value: &[u8]) -> Result<(), Error> {
        if self.fields.push_in_place(name.as_bytes(), value) {
            Ok(())
        } else {
            Err(Error::HeadTooLong)
        }
    }

    /// The value of the pseudo-field `name`, colon and all.
    fn pseudo(&self, name: &[u8]) -> Option<&str> {
        let (_, value) = self
            .fields
            .iter()
            .take(self.pseudo)
            .find(|(field, _)| *field == name)?;
        Some(std::str::from_utf8(value).expect("pseudo-fields are ASCII"))
    }

    /// The method token, with its original case.
    pub fn method(&self) -> &str {
        self.pseudo(b":method").unwrap_or_default()
    }

    /// The request target: the original one of an HTTP/1 request, and the
    /// `:path` of an HTTP/2 request, or its `:authority` for a CONNECT.
    pub fn target(&self) -> &str {
        self.pseudo(b":path")
            .or_else(|| self.pseudo(b":authority"))
            .unwrap_or_default()
    }

    /// The scheme an HTTP/2 client sent in `:scheme`.
    pub fn scheme(&self) -> Option<&str> {
        self.pseudo(b":scheme")
    }

    /// The host bytes, without a port or trailing dot. No case folding or
    /// allocation occurs. An absolute target's authority takes precedence
    /// over HTTP/2's `:authority`, and that over Host.
    pub fn host(&self) -> Option<&[u8]> {
        let authority = match &self.target_form.authority {
            Authority::Target(span) => &self.target().as_bytes()[span.clone()],
            Authority::Pseudo(span) => &self.pseudo(b":authority")?.as_bytes()[span.clone()],
            Authority::Host => {
                let host = self.field(b"host")?;
                if !valid_authority(host, false) {
                    return None;
                }
                host
            }
            Authority::Invalid => return None,
        };
        let end = if authority.starts_with(b"[") {
            authority.iter().position(|b| *b == b']')? + 1
        } else {
            authority
                .iter()
                .position(|b| *b == b':')
                .unwrap_or(authority.len())
        };
        let mut host = &authority[..end];
        while let Some(trimmed) = host.strip_suffix(b".") {
            host = trimmed;
        }
        (!host.is_empty()).then_some(host)
    }

    /// The path and query of an origin or absolute request target.
    pub fn path_and_query(&self) -> &str {
        let target = self.target();
        let start = self.target_form.path.start;
        if start == target.len() && matches!(self.target_form.form, TargetForm::Absolute) {
            "/"
        } else {
            &target[start..]
        }
    }

    /// The path, without its query.
    pub fn path(&self) -> &str {
        let path = &self.target()[self.target_form.path.clone()];
        if path.is_empty() { "/" } else { path }
    }

    /// The query, if present.
    pub fn query(&self) -> Option<&str> {
        self.target_form.query.map(|at| &self.target()[at + 1..])
    }

    /// The protocol version.
    pub fn version(&self) -> Version {
        self.version
    }

    /// All fields in their original order, without the pseudo-fields.
    pub fn fields(&self) -> std::iter::Skip<fields::Iter<'_>> {
        self.fields.iter().skip(self.pseudo)
    }

    pub(crate) fn pairs(&self) -> std::iter::Skip<fields::Iter<'_>> {
        self.fields()
    }

    /// All fields, with UTF-8 names.
    pub fn headers(&self) -> impl ExactSizeIterator<Item = FieldRef<'_>> + Clone {
        self.fields().map(|(name, value)| FieldRef {
            name: std::str::from_utf8(name).expect("head field name is UTF-8"),
            value,
        })
    }

    /// The first matching field, ignoring ASCII case.
    pub fn field(&self, name: &[u8]) -> Option<&[u8]> {
        self.fields()
            .find(|(key, _)| key.eq_ignore_ascii_case(name))
            .map(|(_, value)| value)
    }

    /// The first matching field, ignoring ASCII case.
    pub fn header(&self, name: &str) -> Option<&[u8]> {
        self.field(name.as_bytes())
    }

    /// The capacity retained by this head, including unused pool space.
    pub fn held(&self) -> usize {
        self.fields.capacity()
    }

    /// Copies the head into independent storage, charged before allocation.
    pub(crate) fn copy_in(&self, budget: &Budget) -> Option<Self> {
        Some(Self {
            fields: self.fields.copy_in(budget)?,
            ..self.clone()
        })
    }

    /// Allocates an `http` request head. An HTTP/2 head's URI is made from
    /// its pseudo-fields, and a client's split `cookie` fields are joined
    /// with `"; "` (RFC 9113 section 8.2.3).
    pub fn to_http(&self) -> Result<http::request::Parts, http::Error> {
        let mut request = http::Request::builder().method(self.method());
        request = match self.version {
            Version::Http10 => request.version(http::Version::HTTP_10).uri(self.target()),
            Version::Http11 => request.version(http::Version::HTTP_11).uri(self.target()),
            Version::Http2 | Version::Http3 => {
                let version = if self.version == Version::Http3 {
                    http::Version::HTTP_3
                } else {
                    http::Version::HTTP_2
                };
                let request = request.version(version);
                match self.pseudo(b":authority") {
                    Some(authority) => {
                        let mut uri = http::Uri::builder().authority(authority);
                        if let Some(scheme) = self.scheme() {
                            uri = uri.scheme(scheme);
                        }
                        if let Some(path) = self.pseudo(b":path") {
                            uri = uri.path_and_query(path);
                        }
                        request.uri(uri.build()?)
                    }
                    None => request.uri(self.target()),
                }
            }
        };
        let mut cookie: Option<Vec<u8>> = None;
        for (name, value) in self.fields() {
            if matches!(self.version, Version::Http2 | Version::Http3) && name == b"cookie" {
                match &mut cookie {
                    Some(joined) => {
                        joined.extend_from_slice(b"; ");
                        joined.extend_from_slice(value);
                    }
                    None => cookie = Some(value.to_vec()),
                }
            } else {
                request = request.header(name, value);
            }
        }
        if let Some(cookie) = cookie {
            request = request.header(http::header::COOKIE, cookie);
        }
        Ok(request.body(())?.into_parts().0)
    }
}

impl PartialEq for Head {
    fn eq(&self, other: &Self) -> bool {
        self.version == other.version
            && self.target_form == other.target_form
            && self.fields.iter().eq(other.fields.iter())
    }
}
impl Eq for Head {}
impl std::fmt::Debug for Head {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Head")
            .field("method", &self.method())
            .field("target", &self.target())
            .field("version", &self.version)
            .field("fields", &self.headers().collect::<Vec<_>>())
            .finish()
    }
}

