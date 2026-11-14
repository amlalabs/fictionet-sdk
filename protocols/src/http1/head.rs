//! The request head: a method, a target and fields, in one block.

use crate::codec::Storage;
use crate::fields::{self, Fields, record_size};

use super::{Authority, Error, FieldRef, Target, TargetForm, Version, valid_authority};

/// A request head in one block of [`Fields`]: the pseudo-fields first,
/// `:method` and the target's (`:path` for HTTP/1; `:scheme`,
/// `:authority` and `:path` as an HTTP/2 client sent them), then the
/// fields, which keep their order, duplicates and spelling. An HTTP/2 head
/// is the block HPACK decoded into, unchanged. The block is kept in `S`:
/// a vector, or room its holder gives.
#[derive(Clone)]
pub struct Head<S = Vec<u8>> {
    fields: Fields<S>,
    /// How many of the records are pseudo-fields.
    pseudo: usize,
    pub(super) target_form: Target,
    pub(super) version: Version,
}

impl Head {
    /// The room [`in_room`](Head::in_room) needs for `method` and
    /// `target`, before the fields. `None` past what a record can hold.
    pub fn start_size(method: usize, target: usize) -> Option<usize> {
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
        let mut records = Fields::new();
        let pseudo = [(&b":method"[..], method), (b":path", target)];
        for (name, value) in pseudo {
            assert!(records.push(name, value.as_bytes()));
        }
        for (name, value) in fields {
            let (name, value) = (name.as_ref().as_bytes(), value.as_ref());
            assert!(records.push(name, value));
        }
        Self {
            fields: records,
            pseudo: 2,
            target_form: Target::classify(method, target),
            version,
        }
    }
}

impl<S: Storage> Head<S> {
    /// A head written into `room`: `method` and `target` now, the fields
    /// with [`push`](Self::push). [`Error::HeadTooLong`] when they do not
    /// fit.
    pub fn in_room(room: S, method: &str, target: &str, version: Version) -> Result<Self, Error> {
        let mut fields = Fields::in_room(room);
        if !fields.push(b":method", method.as_bytes()) || !fields.push(b":path", target.as_bytes())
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
    pub fn multiplexed(fields: Fields<S>, version: Version) -> Option<Self> {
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

    /// Appends a field. [`Error::HeadTooLong`] for one the storage has no
    /// room for.
    pub fn push(&mut self, name: &str, value: &[u8]) -> Result<(), Error> {
        if self.fields.push(name.as_bytes(), value) {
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

    pub(super) fn pairs(&self) -> std::iter::Skip<fields::Iter<'_>> {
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

    /// The block the head is written in, pseudo-fields and all.
    pub fn block(&self) -> &Fields<S> {
        &self.fields
    }

    /// The head's block, to keep or give back.
    pub fn into_block(self) -> Fields<S> {
        self.fields
    }
}

impl<S: Storage, T: Storage> PartialEq<Head<T>> for Head<S> {
    fn eq(&self, other: &Head<T>) -> bool {
        self.version == other.version
            && self.target_form == other.target_form
            && self.fields.iter().eq(other.fields.iter())
    }
}
impl<S: Storage> Eq for Head<S> {}
impl<S: Storage> std::fmt::Debug for Head<S> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Head")
            .field("method", &self.method())
            .field("target", &self.target())
            .field("version", &self.version)
            .field("fields", &self.headers().collect::<Vec<_>>())
            .finish()
    }
}
