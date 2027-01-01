//! Site requests and replies independent of transport and wire framing.
#![no_std]

extern crate alloc;
#[cfg(not(target_has_atomic = "ptr"))]
use alloc::rc::Rc as Owner;
#[cfg(target_has_atomic = "ptr")]
use alloc::sync::Arc as Owner;
use alloc::{string::String, vec::Vec};
use core::num::NonZeroUsize;
use fictionet_core::{Endpoint, byte_stream::octets::Octets};

/// Immutable octets shared between ranges and copies of a connection.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Shared(Owner<Vec<u8>>);

impl From<Vec<u8>> for Shared {
    fn from(value: Vec<u8>) -> Self {
        Self(Owner::new(value))
    }
}
impl AsRef<[u8]> for Shared {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}
impl AsMut<[u8]> for Shared {
    fn as_mut(&mut self) -> &mut [u8] {
        Owner::make_mut(&mut self.0).as_mut_slice()
    }
}

/// An owned range that shares its backing allocation.
pub type Bytes = Octets<Shared>;

/// Protocol of the target origin.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Scheme {
    /// Plain HTTP.
    Http,
    /// HTTP over a secure transport.
    Https,
}

/// The destination of this request, independent of the transport peer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Origin<'a> {
    /// Protocol used for this origin.
    pub scheme: Scheme,
    /// Host without its port. IPv6 literals retain their brackets.
    pub host: &'a str,
    /// Explicit or default port.
    pub port: u16,
}

/// One field line. Preserve duplicates, order and non-text values.
pub type Field = (String, Vec<u8>);

/// The head as it arrived. The server lends its storage for one call.
#[derive(Clone, Copy, Debug)]
pub struct Request<'a> {
    /// Destination resolved from this request.
    pub origin: Origin<'a>,
    /// Source address and port supplied by the transport.
    pub peer: Endpoint,
    /// Case-sensitive method.
    pub method: &'a str,
    /// Request path including any query.
    pub path_and_query: &'a str,
    /// End-to-end fields in order.
    pub fields: &'a [Field],
    /// Content length in octets, unknown for a chunked request.
    pub length: Option<u64>,
}

/// A field that the application needs to be unique occurred twice.
#[derive(Debug, PartialEq, Eq)]
pub struct Repeated;

impl<'a> Request<'a> {
    /// All values of the named field in order, ignoring ASCII case in names.
    pub fn values<'n>(&self, name: &'n str) -> impl Iterator<Item = &'a [u8]> + 'n
    where
        'a: 'n,
    {
        self.fields
            .iter()
            .filter(move |(key, _)| key.eq_ignore_ascii_case(name))
            .map(|(_, value)| value.as_slice())
    }

    /// Get a single value if present.
    ///
    /// # Errors
    /// Returns Repeated if there is more than one line.
    pub fn one(&self, name: &str) -> Result<Option<&'a [u8]>, Repeated> {
        let mut values = self.values(name);
        let first = values.next();
        match values.next() {
            None => Ok(first),
            Some(_) => Err(Repeated),
        }
    }
}

/// One request for the origin chosen by the caller of the client.
#[derive(Clone, Debug)]
pub struct Outgoing<B> {
    /// Method token.
    pub method: String,
    /// Path including any query.
    pub path_and_query: String,
    /// Application fields, without routing or framing.
    pub fields: Vec<Field>,
    /// Source read as the peer makes room.
    pub body: B,
}

/// Program inputs at the point the request commits.
#[derive(Clone, Copy)]
pub struct Visit<'a> {
    /// Seconds since the Unix epoch.
    pub unix_seconds: i64,
    /// Fresh bytes for this action.
    pub random: [u8; 32],
    /// An identity assigned by the program, independent of the request.
    pub user: Option<&'a str>,
}

/// A final status, fields and an owned source of content.
#[derive(Clone, Debug)]
pub struct Reply<B> {
    /// Final HTTP status.
    pub status: u16,
    /// End-to-end fields, including each Set-Cookie line separately.
    pub fields: Vec<Field>,
    /// Content producer. The driver owns it after dispatch.
    pub body: B,
}

impl Reply<Bytes> {
    /// An answer without fields or content.
    #[must_use]
    pub fn empty(status: u16) -> Self {
        Self {
            status,
            fields: Vec::new(),
            body: Bytes::new(Shared::default()),
        }
    }
}

/// A site stages an upload privately until a complete request commits.
/// Dropping an unfinished upload must discard all its effects.
pub trait Site {
    /// Per-request state. A clone must be independent of the original.
    type Upload;
    /// The kind of content returned by this site.
    type Body: Body;
    /// Inspect the head before consuming content.
    ///
    /// # Errors
    /// Return a final reply to reject the request immediately.
    fn begin(&self, request: Request<'_>) -> Result<Self::Upload, Reply<Self::Body>>;
    /// Consume a prefix. Zero asks the caller to wait for site readiness.
    ///
    /// # Errors
    /// Return a final reply to abandon an upload.
    fn receive(&self, upload: &mut Self::Upload, bytes: &[u8]) -> Result<usize, Reply<Self::Body>>;
    /// Apply one complete request and return its answer.
    fn finish(
        &mut self,
        request: Request<'_>,
        upload: Self::Upload,
        trailers: &[Field],
        visit: Visit<'_>,
    ) -> Reply<Self::Body>;
}

/// A producer yields one bounded range per call and owns its cursor.
pub trait Body {
    /// Exact size still to come if known.
    fn remaining(&self) -> Option<u64>;
    /// Supply a nonempty piece no longer than the limit, or finish with None.
    fn next(&mut self, limit: NonZeroUsize) -> Option<Bytes>;
}

impl Body for Bytes {
    fn remaining(&self) -> Option<u64> {
        Some(self.len() as u64)
    }
    fn next(&mut self, limit: NonZeroUsize) -> Option<Bytes> {
        if self.is_empty() {
            return None;
        }
        let n = limit.get().min(self.len());
        let piece = self.part(0, n);
        *self = self.part(n, self.len());
        Some(piece)
    }
}
