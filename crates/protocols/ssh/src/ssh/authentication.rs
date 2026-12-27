//! RFC 4252 sections 5 and 8. Method bodies are bounded by their packet.
//! Readers keep spans, never the user's credentials.

use super::{
    Boolean, Content, Error, byte, field, fits, part, put, put_byte, put_field, to_end, whole,
};
use fictionet_codec::error::Flaw;
use fictionet_codec::parse::Span;

/// Request to authenticate a user for a service.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Request {
    /// User name.
    pub user: Span,
    /// SSH service to start after authentication.
    pub service: Span,
    /// Authentication method name.
    pub method: Span,
    /// Method-specific request body: the rest of the payload.
    pub data: Span,
}

impl Request {
    /// Reads the body at `at`, after the message number.
    ///
    /// # Errors
    ///
    /// The errors of each field, and `Length` when the message is longer
    /// than a payload.
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (user, at) = field(source, at, Content::Utf8)?;
        let (service, at) = field(source, at, Content::Name)?;
        let (method, at) = field(source, at, Content::Name)?;
        let (data, at) = to_end(source, at);
        let value = Self {
            user,
            service,
            method,
            data,
        };
        value.fits()?;
        Ok((value, at))
    }

    const fn fits(self) -> Result<(), Error> {
        fits(
            self.user
                .len()
                .saturating_add(self.service.len())
                .saturating_add(self.method.len())
                .saturating_add(self.data.len())
                .saturating_add(13),
        )
    }

    /// Writes the body at `at`, its spans read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        self.fits()?;
        let at = put_field(input, self.user, out, at, Content::Utf8)?;
        let at = put_field(input, self.service, out, at, Content::Name)?;
        let at = put_field(input, self.method, out, at, Content::Name)?;
        put(out, at, part(input, self.data)?)
    }
}

/// Body of the password authentication method.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Password {
    /// Whether the request changes the password.
    pub change: Boolean,
    /// Password supplied by the client.
    pub password: Span,
    /// Additional method bytes, such as a proposed new password.
    pub extra: Span,
}

impl Password {
    /// Reads the body at `at`: the start of a [`Request`]'s data.
    ///
    /// # Errors
    ///
    /// The errors of each field, and `Length` when the body is longer than
    /// a payload.
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (change, at) = Boolean::parse(source, at)?;
        let (password, at) = field(source, at, Content::Utf8)?;
        let (extra, at) = to_end(source, at);
        let value = Self {
            change,
            password,
            extra,
        };
        value.fits()?;
        Ok((value, at))
    }

    const fn fits(self) -> Result<(), Error> {
        fits(
            self.password
                .len()
                .saturating_add(self.extra.len())
                .saturating_add(5),
        )
    }

    /// Writes the body at `at`, its spans read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        self.fits()?;
        let at = self.change.write(out, at)?;
        let at = put_field(input, self.password, out, at, Content::Utf8)?;
        put(out, at, part(input, self.extra)?)
    }
}

/// Whether octets `start` to `end` of `names` are the name `none`.
const fn names_none(names: &[u8], start: usize, end: usize) -> bool {
    if end - start != 4 {
        return false;
    }
    if names[start] != b'n' {
        return false;
    }
    if names[start + 1] != b'o' {
        return false;
    }
    if names[start + 2] != b'n' {
        return false;
    }
    names[start + 3] == b'e'
}

/// Whether the name-list `names` lists `none`: RFC 4252 section 4, "The
/// "none" method is reserved, and MUST NOT be listed as supported".
const fn lists_none(names: &[u8]) -> bool {
    let mut start = 0usize;
    let mut at = 0usize;
    loop {
        if at == names.len() {
            return names_none(names, start, at);
        }
        if names[at] == b',' {
            if names_none(names, start, at) {
                return true;
            }
            start = at + 1;
        }
        at += 1;
    }
}

/// Reports that authentication is incomplete.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Failure {
    /// Authentication methods the server can continue with.
    pub methods: Span,
    /// Whether the preceding authentication step succeeded.
    pub partial: Boolean,
}

impl Failure {
    /// Reads the body at `at`, after the message number.
    ///
    /// # Errors
    ///
    /// The errors of each field.
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (methods, at) = field(source, at, Content::Names)?;
        let (partial, at) = Boolean::parse(source, at)?;
        Ok((Self { methods, partial }, at))
    }

    /// Writes the body at `at`, its span read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, `Name` for a list that
    /// lists `none`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        if lists_none(part(input, self.methods)?) {
            return Err(Error::Name);
        }
        let at = put_field(input, self.methods, out, at, Content::Names)?;
        self.partial.write(out, at)
    }
}

/// User authentication messages.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Message {
    /// Starts an authentication step.
    Request(Request),
    /// Reports failure or partial success.
    Failure(Failure),
    /// Completes authentication successfully.
    Success,
}

impl Message {
    /// Reads the message that makes up a payload; the message and the
    /// offset after it, the end of the payload.
    ///
    /// # Errors
    ///
    /// `Shape(Cut)` for an empty payload, `Shape(Tag)` for a number with no
    /// message here, the errors of the message's body, and `Shape(Spare)`
    /// when octets follow a message whose format lists every field.
    pub fn parse(source: &[u8]) -> Result<(Self, usize), Error> {
        let (message, at) = Self::read(source)?;
        let at = whole(source, at)?;
        Ok((message, at))
    }

    /// Reads the message at the start of `source`; the message and the
    /// offset after it.
    fn read(source: &[u8]) -> Result<(Self, usize), Error> {
        let (number, at) = byte(source, 0)?;
        match number {
            50 => {
                let (body, at) = Request::parse(source, at)?;
                Ok((Self::Request(body), at))
            }
            51 => {
                let (body, at) = Failure::parse(source, at)?;
                Ok((Self::Failure(body), at))
            }
            52 => Ok((Self::Success, at)),
            _ => Err(Error::Shape(Flaw::Tag)),
        }
    }

    /// Writes the message, its number first, at `at`, its spans read from
    /// `input`; the offset after it.
    ///
    /// # Errors
    ///
    /// The errors of the body's `write`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        match self {
            Self::Request(body) => {
                let at = put_byte(out, at, 50)?;
                body.write(input, out, at)
            }
            Self::Failure(body) => {
                let at = put_byte(out, at, 51)?;
                body.write(input, out, at)
            }
            Self::Success => put_byte(out, at, 52),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ssh::MAX_PAYLOAD;
    use crate::ssh::tests::{field, reads_back, string, written};
    use std::vec::Vec;

    fn messages() -> Vec<(Message, Vec<u8>)> {
        let mut source = Vec::new();
        let user = field(&mut source, 5, b"alice");
        let service = field(&mut source, 4, b"ssh-connection");
        let method = field(&mut source, 4, b"password");
        // The request's data is a password body, written out whole.
        source.push(0);
        let secret = "π secret".as_bytes();
        source.extend_from_slice(&string(secret)[..4]);
        let password = field(&mut source, 0, secret);
        let end = source.len();
        assert_eq!(
            Password::parse(&source, method.end),
            Ok((
                Password {
                    change: Boolean { value: 0 },
                    password,
                    extra: Span { start: end, end },
                },
                end
            ))
        );
        let request = Request {
            user,
            service,
            method,
            data: Span {
                start: method.end,
                end,
            },
        };
        let mut failure = Vec::new();
        let methods = field(&mut failure, 5, b"publickey,password");
        vec![
            (Message::Request(request), source),
            (
                Message::Failure(Failure {
                    methods,
                    partial: Boolean { value: 1 },
                }),
                failure,
            ),
            (Message::Success, Vec::new()),
        ]
    }

    #[test]
    fn messages_read_back_and_agree_with_an_independent_implementation() {
        use ssh_packet::binrw::BinRead;
        use ssh_packet::userauth;
        use std::io::Cursor;
        for (message, source) in messages() {
            let wire = written(|out, at| message.write(&source, out, at));
            let bounded = !matches!(message, Message::Request(_));
            reads_back(Message::parse, &wire, &message, bounded);
            let mut input = Cursor::new(&wire);
            let decoded = match message {
                Message::Request(_) => userauth::Request::read_be(&mut input).is_ok(),
                Message::Failure(_) => userauth::Failure::read_be(&mut input).is_ok(),
                Message::Success => userauth::Success::read_be(&mut input).is_ok(),
            };
            assert!(decoded, "ssh-packet reads the message");
        }
    }

    /// RFC 4252 section 4: "The "none" method is reserved, and MUST NOT be
    /// listed as supported".
    #[test]
    fn failures_never_list_none() {
        for (list, listed) in [
            (&b"none"[..], true),
            (b"publickey,none", true),
            (b"none,password", true),
            (b"publickey,none,password", true),
            (b"", false),
            (b"publickey,password", false),
            (b"nonee,anone,non", false),
        ] {
            assert_eq!(lists_none(list), listed);
            let mut source = Vec::new();
            let methods = field(&mut source, 0, list);
            let failure = Failure {
                methods,
                partial: Boolean { value: 0 },
            };
            let written = Message::Failure(failure).write(&source, &mut [0; 64], 0);
            assert_eq!(written.is_err(), listed);
        }
    }

    #[test]
    fn unknown_numbers_and_long_requests_are_refused() {
        assert_eq!(Message::parse(&[53]), Err(Error::Shape(Flaw::Tag)));
        for extra in [0usize, 1] {
            let mut wire = vec![50];
            for name in [&b""[..], b"ssh-connection", b"none"] {
                wire.extend_from_slice(&string(name));
            }
            wire.resize(wire.len() + MAX_PAYLOAD - 31 + extra, 0);
            assert_eq!(Message::parse(&wire).is_ok(), extra == 0);
        }
    }
}
