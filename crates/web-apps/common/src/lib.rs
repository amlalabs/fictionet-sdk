//! HTTP messages and form fields for web applications.

#![no_std]

extern crate alloc;

use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

mod form;
pub mod reply;
mod upload;
pub use form::{Form, Url, decode, encode, multipart, next};
pub use upload::FormBody;

/// An HTTP request with the caller's account, time and fresh bytes.
#[derive(Clone, Copy, Debug, Default)]
pub struct Request<'a> {
    /// The account to use in the absence of a login.
    pub user: Option<&'a str>,
    /// When, in seconds since 1970.
    pub time: i64,
    /// The Host field, with or without a port.
    pub host: &'a str,
    /// The method.
    pub method: &'a str,
    /// The path, with its query.
    pub path: &'a str,
    /// The field `Cookie` of its head, or nothing.
    pub cookie: &'a str,
    /// The field `Authorization` of its head, or nothing.
    pub authorization: &'a str,
    /// Fresh unpredictable bytes for this request, for keys and secrets.
    pub random: [u8; 32],
    /// The body.
    pub body: &'a [u8],
}

/// What the site says to one request.
#[derive(Debug)]
pub struct Reply {
    /// The status.
    pub status: u16,
    /// The words after it.
    pub reason: &'static str,
    /// The fields of its head, but for the length of the body.
    pub headers: Vec<(&'static str, String)>,
    /// The body.
    pub body: Vec<u8>,
}

impl Reply {
    /// The field `name` of its head.
    #[must_use]
    pub fn header(&self, name: &str) -> Option<&str> {
        let mut headers = self.headers.iter();
        let found = headers.find(|(its, _)| its.eq_ignore_ascii_case(name))?;
        Some(&found.1)
    }

    /// One that has a body.
    #[must_use]
    pub fn ok(content_type: &str, body: impl Into<Vec<u8>>) -> Self {
        Self {
            status: 200,
            reason: "OK",
            headers: vec![("Content-Type", content_type.to_owned())],
            body: body.into(),
        }
    }

    /// A page in HTML.
    #[must_use]
    pub fn page(body: String) -> Self {
        Self::ok("text/html; charset=utf-8", body)
    }

    /// A JSON response.
    #[must_use]
    pub fn json(body: &serde_json::Value) -> Self {
        Self::ok("application/json; charset=UTF-8", body.to_string())
    }

    /// The answer to a form that was taken: the page to look at next.
    #[must_use]
    pub fn see_other(location: String) -> Self {
        Self {
            status: 303,
            reason: "See Other",
            headers: vec![("Location", location)],
            body: Vec::new(),
        }
    }

    /// Set the status and reason phrase.
    #[must_use]
    pub fn status(self, (status, reason): (u16, &'static str)) -> Self {
        Self {
            status,
            reason,
            ..self
        }
    }

    /// Append a header field.
    #[must_use]
    pub fn with(mut self, name: &'static str, value: impl Into<String>) -> Self {
        self.headers.push((name, value.into()));
        self
    }
}

/// The value of the cookie `name` in `cookies`, the field `Cookie` of a
/// request.
#[must_use]
pub fn cookie<'a>(cookies: &'a str, name: &str) -> Option<&'a str> {
    let mut cookies = cookies
        .split(';')
        .filter_map(|pair| pair.trim().split_once('='));
    let (_, value) = cookies.find(|(its, _)| *its == name)?;
    Some(value)
}

/// The field `Set-Cookie` for a browser that is known by `token` from now on, or
/// by nothing any more.
#[must_use]
pub fn session(name: &str, token: Option<&str>) -> String {
    let (token, age) = token.map_or(("", "; Max-Age=0"), |token| (token, "; Max-Age=31536000"));
    format!("{name}={token}; Path=/{age}; Secure; HttpOnly; SameSite=Lax")
}

/// Whether `name`, in any case and with or without a port, names `site`.
#[must_use]
pub fn is_site(name: &str, site: &str) -> bool {
    let name = name.split_once(':').map_or(name, |(name, _)| name);
    name.eq_ignore_ascii_case(site)
}

/// `text` for HTML text or a double-quoted attribute.
#[must_use]
pub fn escape(text: &str) -> String {
    text.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}

/// What `authorization`, the field `Authorization` of a request, has after the
/// word `scheme`.
#[must_use]
pub fn credentials<'a>(authorization: &'a str, scheme: &str) -> Option<&'a str> {
    let (its, rest) = authorization.trim().split_once(' ')?;
    its.eq_ignore_ascii_case(scheme).then(|| rest.trim())
}

#[cfg(test)]
mod tests {
    use super::FormBody;

    #[test]
    fn a_form_must_fit_even_if_its_length_is_not_known_in_advance() {
        assert_eq!(FormBody::new(Some(u64::MAX), 4).unwrap_err().status, 413);
        for length in [None, Some(4)] {
            let mut form = FormBody::new(length, 4).unwrap();
            assert_eq!(form.receive(b"a=").unwrap(), 2);
            let mut copy = form.clone();
            assert_eq!(copy.receive(b"abc").unwrap_err().status, 413);
            assert_eq!(copy.as_ref(), b"a=");
            assert_eq!(form.receive(b"xy").unwrap(), 2);
            assert_eq!(form.as_ref(), b"a=xy");
            assert_eq!(form.receive(b"z").unwrap_err().status, 413);
            assert_eq!(form.as_ref(), b"a=xy");
        }
    }
}
