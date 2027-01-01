//! The responses Reddit sends through the site interface.

use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use fictionet_interface_http::{Bytes, Shared};

pub type Reply = fictionet_interface_http::Reply<Bytes>;

pub trait Respond {
    fn ok(content_type: &str, body: impl Into<Vec<u8>>) -> Reply;
    fn page(body: String) -> Reply;
    fn json(body: &serde_json::Value) -> Reply;
    fn see_other(location: String) -> Reply;
    fn status(self, status: u16) -> Reply;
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
