//! Pages, JSON documents and redirects returned by web sites.

use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use fictionet_interface_http::{Bytes, Shared};

/// A reply with a body in shared memory.
pub type Reply = fictionet_interface_http::Reply<Bytes>;

/// Build replies with ordered HTTP fields.
pub trait Respond {
    /// A successful response with the given content type.
    fn ok(content_type: &str, body: impl Into<Vec<u8>>) -> Reply;
    /// An HTML page in UTF-8.
    fn page(body: String) -> Reply;
    /// A JSON response in UTF-8.
    fn json(body: &serde_json::Value) -> Reply;
    /// A redirect after completing a request.
    fn see_other(location: String) -> Reply;
    /// Change only the status code.
    fn status(self, status: u16) -> Reply;
    /// Append a header, preserving earlier fields with the same name.
    fn with(self, name: &str, value: impl Into<Vec<u8>>) -> Reply;
}

impl Respond for Reply {
    fn ok(content_type: &str, body: impl Into<Vec<u8>>) -> Self {
        Self {
            status: 200,
            fields: vec![("Content-Type".into(), content_type.into())],
            body: Bytes::new(Shared::from(body.into())),
        }
    }

    fn page(body: String) -> Self {
        Self::ok("text/html; charset=utf-8", body)
    }

    fn json(body: &serde_json::Value) -> Self {
        Self::ok("application/json; charset=UTF-8", body.to_string())
    }

    fn see_other(location: String) -> Self {
        Self::empty(303).with("Location", location)
    }

    fn status(self, status: u16) -> Self {
        Self { status, ..self }
    }

    fn with(mut self, name: &str, value: impl Into<Vec<u8>>) -> Self {
        self.fields.push((name.into(), value.into()));
        self
    }
}
