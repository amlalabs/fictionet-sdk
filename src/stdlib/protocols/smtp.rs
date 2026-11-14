//! SMTP: reading and writing commands, replies and DATA, with no I/O.
//!
//! SMTP transfers mail over TCP, usually on port 25. This module implements
//! RFC 5321 command and reply framing, multiline replies and DATA
//! transparency (dot-stuffing). [`Request`] reads common commands, including
//! STARTTLS and AUTH. Envelope paths are preserved without the surrounding
//! angle brackets; mailbox validity and extension negotiation belong to
//! world code. Arguments may contain UTF-8 for negotiated SMTPUTF8 use.
//! Command lines use the base 512-byte limit; extension-specific increases
//! and BDAT binary chunk framing are not implemented.
//!
//! A mail server is a [layer](fictionet::stdlib::layer) over a byte stream
//! that reads it with a [`Stream`](fictionet::stdlib::codec::Stream) of
//! [`Inputs`]. After accepting DATA and sending a 354 reply, it calls
//! `stream.decoder().start_data()` before it reads the next item, which may
//! already be in the stream's buffer. The next item is the complete
//! unstuffed message. Its terminating dot returns the reader to commands. Use
//! [`Stream<Replies>`](fictionet::stdlib::codec::Stream) on the client. Bad
//! commands are error items; overlong lines are skipped. After sending an AUTH
//! challenge (334), call [`Inputs::expect_line`] for one raw response,
//! including an empty response or `*` cancellation. Call it again for each
//! further challenge. SASL validation stays with the caller. Partial lines at
//! EOF, DATA overflow, and malformed multiline replies end the stream. Call
//! [`Inputs::handoff`] after accepting STARTTLS, then take the unread TLS bytes
//! from the stream. Session state, authentication, TLS, and storage belong to
//! the caller. Read headers separately with
//! [`imf`](fictionet::stdlib::protocols::imf).
//!
//! ```
//! use fictionet::stdlib::{codec::{Stream, Wire}, protocols::smtp::{Inputs, Input, Request, Reply}};
//!
//! let mut stream = Stream::new(Inputs::new());
//! let bytes = b"DATA\r\nSubject: hello\r\n\r\n..a leading dot\r\n.\r\nQUIT\r\n";
//! assert_eq!(stream.push(bytes), bytes.len());
//! let Some(Ok(Ok(Input::Command(command)))) = stream.next() else { panic!() };
//! assert_eq!(Request::from_command(&command).unwrap(), Request::Data);
//! stream.decoder().start_data().unwrap();
//! assert_eq!(stream.next(), Some(Ok(Ok(Input::Message(
//!     b"Subject: hello\r\n\r\n.a leading dot\r\n".to_vec())))));
//! assert!(matches!(stream.next(), Some(Ok(Ok(Input::Command(c)))) if c.verb == "QUIT"));
//! assert_eq!(Reply::new(250, "Queued").to_bytes().unwrap(), b"250 Queued\r\n");
//! ```
//!
//! ```
//! use fictionet::stdlib::{codec::Stream, protocols::smtp::{Inputs, Input}};
//!
//! let mut stream = Stream::new(Inputs::new());
//! let bytes = b"AUTH PLAIN\r\ndGVzdAB0ZXN0ADEyMzQ=\r\nNOOP\r\n";
//! assert_eq!(stream.push(bytes), bytes.len());
//! assert!(matches!(stream.next(), Some(Ok(Ok(Input::Command(c)))) if c.verb == "AUTH"));
//! // After the caller sends a 334 challenge:
//! stream.decoder().expect_line().unwrap();
//! assert_eq!(stream.next(), Some(Ok(Ok(Input::Line(b"dGVzdAB0ZXN0ADEyMzQ=".to_vec())))));
//! assert!(matches!(stream.next(), Some(Ok(Ok(Input::Command(c)))) if c.verb == "NOOP"));
//! ```

extern crate alloc;

use self::alloc::{string::String, vec::Vec};
use fictionet::stdlib::codec::{self, Decode, Wire};

/// SMTP relay port.
pub const PORT: u16 = 25;
/// Message submission port.
pub const SUBMISSION_PORT: u16 = 587;
/// Implicit TLS message submission port.
pub const TLS_PORT: u16 = 465;
/// Maximum command or reply line size, including CRLF (RFC 5321, section 4.5.3.1).
pub const MAX_LINE: usize = 512;
/// Local limit on a raw AUTH response selected by [`Inputs::expect_line`],
/// excluding CRLF. AUTH responses may exceed the command limit (RFC 4954,
/// section 4). The caller chooses mechanisms whose responses fit this limit.
pub const MAX_AUTH_LINE: usize = 16 << 10;
/// Maximum DATA line size, including CRLF but excluding the extra stuffed dot.
pub const MAX_DATA_LINE: usize = 1000;
/// Local limit on the unstuffed message, including every line's CRLF.
pub const MAX_DATA: usize = 8 << 20;
/// Local limit on lines in a multiline reply.
pub const MAX_REPLY_LINES: usize = 1024;
/// Why SMTP input is invalid, or a value cannot be read or written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A line exceeds its size limit.
    LineTooLong,
    /// A line ended with a bare LF rather than CRLF.
    LineEnding,
    /// Invalid UTF-8, NUL, or a forbidden control character.
    Text,
    /// A command verb must be 1 to 16 ASCII letters.
    Verb,
    /// Arguments do not match the command, path or parameter syntax.
    Argument,
    /// A reply code or its following separator is invalid.
    ReplyCode,
    /// A multiline reply changed its code before the final line.
    ReplyMismatch,
    /// A reply exceeded [`MAX_REPLY_LINES`].
    ReplyLines,
    /// A message exceeded [`MAX_DATA`].
    TooMuchData,
    /// Line framing or assembly failed while reading one value.
    Framing(FrameError),
    /// No complete value was present.
    Incomplete,
    /// Bytes follow the value.
    Trailing,
    /// The value cannot fit its wire grammar and limits without changing.
    Unwritable,
}
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::LineTooLong => "SMTP line exceeds its limit",
            Self::LineEnding => "SMTP lines must end with CRLF",
            Self::Text => "SMTP text contains invalid characters",
            Self::Verb => "SMTP command verb must be 1 to 16 ASCII letters",
            Self::Argument => "SMTP command arguments are invalid",
            Self::ReplyCode => "SMTP reply code or separator is invalid",
            Self::ReplyMismatch => "SMTP multiline reply changed its code",
            Self::ReplyLines => "SMTP reply line count is outside its limit",
            Self::TooMuchData => "SMTP DATA exceeds the local size limit",
            Self::Framing(_) => "SMTP framing failed",
            Self::Incomplete => "incomplete SMTP value",
            Self::Trailing => "bytes after SMTP value",
            Self::Unwritable => "SMTP value cannot be written without changing it",
        })
    }
}
impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Framing(e) => Some(e),
            _ => None,
        }
    }
}

fn text(b: &[u8]) -> Result<&str, Error> {
    let s = std::str::from_utf8(b).map_err(|_| Error::Text)?;
    if s.chars().any(|c| c.is_control() && c != '\t') {
        return Err(Error::Text);
    }
    Ok(s)
}

/// A command verb and its uninterpreted argument.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Command {
    /// Case-insensitive ASCII verb; readers normalize it to upper case.
    pub verb: String,
    /// Everything after the first space; an empty argument differs from none.
    pub arg: Option<String>,
}
impl Command {
    /// Builds a command; its writer checks syntax and length.
    pub fn new(verb: &str, arg: Option<&str>) -> Self {
        Self {
            verb: verb.to_string(),
            arg: arg.map(str::to_string),
        }
    }

    fn parse_line(line: &[u8]) -> Result<Self, Error> {
        if line.len() > MAX_LINE - 2 {
            return Err(Error::LineTooLong);
        }
        let line = text(line)?;
        let (verb, arg) = line
            .split_once(' ')
            .map_or((line, None), |(v, a)| (v, Some(a)));
        if verb.is_empty() || verb.len() > 16 || !verb.bytes().all(|b| b.is_ascii_alphabetic()) {
            return Err(Error::Verb);
        }
        Ok(Self {
            verb: verb.to_ascii_uppercase(),
            arg: arg.map(str::to_string),
        })
    }

    fn validate(&self) -> Result<(), Error> {
        if self.verb.is_empty()
            || self.verb.len() > 16
            || !self.verb.bytes().all(|b| b.is_ascii_alphabetic())
        {
            return Err(Error::Verb);
        }
        let size = self
            .verb
            .len()
            .checked_add(self.arg.as_ref().map_or(0, |a| a.len().saturating_add(1)));
        if size.is_none_or(|n| n > MAX_LINE - 2) {
            return Err(Error::LineTooLong);
        }
        if let Some(arg) = &self.arg {
            text(arg.as_bytes())?;
        }
        Ok(())
    }
}

/// An ESMTP parameter such as `SIZE=123` or `SMTPUTF8`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Parameter {
    /// An ASCII letter or digit followed by letters, digits or hyphens.
    /// Case is preserved; comparisons belong to the caller.
    pub keyword: String,
    /// Nonempty printable ASCII excluding `=`, when an equals sign was sent.
    pub value: Option<String>,
}
impl Parameter {
    fn parse(s: &str) -> Result<Self, Error> {
        let (keyword, value) = s.split_once('=').map_or((s, None), |(k, v)| (k, Some(v)));
        if !keyword
            .as_bytes()
            .first()
            .is_some_and(u8::is_ascii_alphanumeric)
            || !keyword
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'-')
            || value.is_some_and(|v| {
                v.is_empty() || !v.bytes().all(|b| b.is_ascii_graphic() && b != b'=')
            })
        {
            return Err(Error::Argument);
        }
        Ok(Self {
            keyword: keyword.to_string(),
            value: value.map(str::to_string),
        })
    }
}

/// Common SMTP commands with their arguments separated. This does not
/// check command sequencing, mailbox grammar, or negotiated extensions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Request {
    /// The client's name or address literal.
    Helo(String),
    /// Extended greeting, asking for the server's extensions.
    Ehlo(String),
    /// Reverse path (empty for a bounce) and ESMTP parameters.
    Mail {
        /// Path without `<` and `>`, preserving quoted strings and source routes.
        path: String,
        /// ESMTP parameters in wire order.
        parameters: Vec<Parameter>,
    },
    /// Forward path and ESMTP parameters.
    Rcpt {
        /// Nonempty path without `<` and `>`.
        path: String,
        /// ESMTP parameters in wire order.
        parameters: Vec<Parameter>,
    },
    /// Begin a message after the server replies 354.
    Data,
    /// Reset the current mail transaction.
    Rset,
    /// No operation, optionally with uninterpreted text.
    Noop(Option<String>),
    /// End the session.
    Quit,
    /// Verify a mailbox or user.
    Vrfy(String),
    /// Expand a mailing list.
    Expn(String),
    /// Request help, optionally about a command.
    Help(Option<String>),
    /// Start TLS (RFC 3207). Call [`Inputs::handoff`] once accepted, then
    /// pass the stream's unread bytes to TLS.
    StartTls,
    /// Start SASL authentication (RFC 4954). Credentials remain opaque.
    /// Call [`Inputs::expect_line`] after sending each 334 challenge.
    Auth {
        /// SASL mechanism name; case is preserved.
        mechanism: String,
        /// Optional initial response, including `=` for an empty response.
        initial_response: Option<String>,
    },
    /// An extension verb this module does not interpret.
    Other(Command),
}
impl Request {
    /// Reads a command's arguments. Paths are split with awareness of
    /// quoted strings and backslash escapes; mailbox semantics stay opaque.
    pub fn from_command(command: &Command) -> Result<Self, Error> {
        command.validate()?;
        let arg = command.arg.as_deref();
        let required = || {
            arg.filter(|s| !s.is_empty())
                .ok_or(Error::Argument)
                .map(str::to_string)
        };
        let no_arg = |request| {
            if arg.is_none() {
                Ok(request)
            } else {
                Err(Error::Argument)
            }
        };
        match command.verb.to_ascii_uppercase().as_str() {
            "HELO" | "EHLO" => {
                let name = required()?;
                if name.bytes().any(|b| b.is_ascii_whitespace()) {
                    return Err(Error::Argument);
                }
                Ok(if command.verb.eq_ignore_ascii_case("HELO") {
                    Self::Helo(name)
                } else {
                    Self::Ehlo(name)
                })
            }
            "MAIL" => {
                let (path, parameters) = envelope(arg, "FROM:", true)?;
                Ok(Self::Mail { path, parameters })
            }
            "RCPT" => {
                let (path, parameters) = envelope(arg, "TO:", false)?;
                Ok(Self::Rcpt { path, parameters })
            }
            "DATA" => no_arg(Self::Data),
            "RSET" => no_arg(Self::Rset),
            "QUIT" => no_arg(Self::Quit),
            "STARTTLS" => no_arg(Self::StartTls),
            "NOOP" => Ok(Self::Noop(command.arg.clone())),
            "HELP" => Ok(Self::Help(command.arg.clone())),
            "VRFY" => Ok(Self::Vrfy(required()?)),
            "EXPN" => Ok(Self::Expn(required()?)),
            "AUTH" => {
                let value = required()?;
                let (mechanism, response) = value
                    .split_once(' ')
                    .map_or((value.as_str(), None), |(m, r)| (m, Some(r)));
                if mechanism.is_empty()
                    || mechanism.len() > 20
                    || !mechanism
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
                    || response
                        .is_some_and(|r| r.is_empty() || !r.bytes().all(|b| b.is_ascii_graphic()))
                {
                    return Err(Error::Argument);
                }
                Ok(Self::Auth {
                    mechanism: mechanism.to_string(),
                    initial_response: response.map(str::to_string),
                })
            }
            _ => {
                let mut c = command.clone();
                c.verb.make_ascii_uppercase();
                Ok(Self::Other(c))
            }
        }
    }

    /// Builds the command for this request. Refuses invalid arguments,
    /// oversized fields, and `Other` values that change when parsed.
    pub fn to_command(&self) -> Result<Command, Error> {
        match self {
            Self::Helo(s) | Self::Ehlo(s) | Self::Vrfy(s) | Self::Expn(s) if s.len() > MAX_LINE => {
                return Err(Error::Unwritable);
            }
            Self::Noop(Some(s)) | Self::Help(Some(s)) if s.len() > MAX_LINE => {
                return Err(Error::Unwritable);
            }
            _ => {}
        }
        let command = match self {
            Self::Helo(s) => Command::new("HELO", Some(s)),
            Self::Ehlo(s) => Command::new("EHLO", Some(s)),
            Self::Mail { path, parameters } | Self::Rcpt { path, parameters } => {
                if path.len() > MAX_LINE || parameters.len() > MAX_LINE {
                    return Err(Error::Unwritable);
                }
                let mail = matches!(self, Self::Mail { .. });
                let mut arg = format!("{}<{path}>", if mail { "FROM:" } else { "TO:" });
                for parameter in parameters {
                    // Check lengths before building attacker-controlled strings.
                    if parameter.keyword.len() > MAX_LINE
                        || parameter.value.as_ref().is_some_and(|v| v.len() > MAX_LINE)
                    {
                        return Err(Error::Unwritable);
                    }
                    arg.push(' ');
                    arg.push_str(&parameter.keyword);
                    if let Some(value) = &parameter.value {
                        arg.push('=');
                        arg.push_str(value);
                    }
                    if arg.len() > MAX_LINE {
                        return Err(Error::Unwritable);
                    }
                }
                Command::new(if mail { "MAIL" } else { "RCPT" }, Some(&arg))
            }
            Self::Data => Command::new("DATA", None),
            Self::Rset => Command::new("RSET", None),
            Self::Quit => Command::new("QUIT", None),
            Self::StartTls => Command::new("STARTTLS", None),
            Self::Noop(arg) => Command::new("NOOP", arg.as_deref()),
            Self::Help(arg) => Command::new("HELP", arg.as_deref()),
            Self::Vrfy(arg) => Command::new("VRFY", Some(arg)),
            Self::Expn(arg) => Command::new("EXPN", Some(arg)),
            Self::Auth {
                mechanism,
                initial_response,
            } => {
                if mechanism.len() > MAX_LINE
                    || initial_response
                        .as_ref()
                        .is_some_and(|r| r.len() > MAX_LINE)
                {
                    return Err(Error::Unwritable);
                }
                let mut arg = mechanism.clone();
                if let Some(response) = initial_response {
                    arg.push(' ');
                    arg.push_str(response);
                }
                Command::new("AUTH", Some(&arg))
            }
            Self::Other(command) => {
                if !matches!(
                    Self::from_command(command).map_err(|_| Error::Unwritable)?,
                    Self::Other(_)
                ) {
                    return Err(Error::Unwritable);
                }
                command.clone()
            }
        };
        if Self::from_command(&command).map_err(|_| Error::Unwritable)? != *self {
            return Err(Error::Unwritable);
        }
        Ok(command)
    }
}

fn envelope(
    arg: Option<&str>,
    prefix: &str,
    empty: bool,
) -> Result<(String, Vec<Parameter>), Error> {
    let arg = arg.ok_or(Error::Argument)?;
    if !arg
        .get(..prefix.len())
        .is_some_and(|s| s.eq_ignore_ascii_case(prefix))
    {
        return Err(Error::Argument);
    }
    let tail = &arg[prefix.len()..];
    if !tail.starts_with('<') {
        return Err(Error::Argument);
    }
    let mut quoted = false;
    let mut escaped = false;
    let mut end = None;
    for (i, byte) in tail.bytes().enumerate().skip(1) {
        if escaped {
            escaped = false;
            continue;
        }
        match byte {
            b'\\' if quoted => escaped = true,
            b'"' => quoted = !quoted,
            b'>' if !quoted => {
                end = Some(i);
                break;
            }
            b'<' | b' ' | b'\t' if !quoted => return Err(Error::Argument),
            _ => {}
        }
    }
    let end = end.ok_or(Error::Argument)?;
    if end + 1 > 256 || (!empty && end == 1) {
        return Err(Error::Argument);
    }
    let rest = &tail[end + 1..];
    let parameters = if rest.is_empty() {
        Vec::new()
    } else {
        let rest = rest.strip_prefix(' ').ok_or(Error::Argument)?;
        rest.split(' ')
            .map(Parameter::parse)
            .collect::<Result<Vec<_>, _>>()?
    };
    Ok((tail[1..end].to_string(), parameters))
}

/// A server reply. All lines share one numeric code; the writer supplies
/// the hyphens and final space. Reply text may contain UTF-8 and tabs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reply {
    /// Three digits: first 2..=5, second 0..=5, third 0..=9.
    pub code: u16,
    /// One or more lines, without code, separator or CRLF.
    pub lines: Vec<String>,
}
impl Reply {
    /// Builds a single-line reply. Its writer validates it.
    pub fn new(code: u16, text: &str) -> Self {
        Self {
            code,
            lines: vec![text.to_string()],
        }
    }
}

fn valid_code(code: u16) -> bool {
    (200..=559).contains(&code) && code / 10 % 10 <= 5
}

fn reply_line(line: &[u8]) -> Result<(u16, bool, &str), Error> {
    if line.len() < 3 || !line[..3].iter().all(u8::is_ascii_digit) {
        return Err(Error::ReplyCode);
    }
    let code = u16::from(line[0] - b'0') * 100
        + u16::from(line[1] - b'0') * 10
        + u16::from(line[2] - b'0');
    if !valid_code(code) {
        return Err(Error::ReplyCode);
    }
    match line.get(3) {
        None => Ok((code, false, "")),
        Some(b' ' | b'-') => Ok((code, line[3] == b'-', text(&line[4..])?)),
        _ => Err(Error::ReplyCode),
    }
}

fn check_data_line(line: &[u8]) -> Result<(), Error> {
    if line.len() > MAX_DATA_LINE - 2 {
        return Err(Error::LineTooLong);
    }
    if line.iter().any(|b| matches!(b, 0 | b'\r' | b'\n')) {
        return Err(Error::Text);
    }
    Ok(())
}

/// Maximum text bytes retained while assembling a reply.
pub const MAX_REPLY_TEXT: usize = MAX_REPLY_LINES * (MAX_LINE - 6);

/// Why [`Inputs`] or [`Replies`] cannot continue. It ends the stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrameError {
    /// A line exceeded its limit or ended before CRLF.
    Line(codec::LineError),
    /// A DATA line exceeded [`MAX_DATA_LINE`].
    LineTooLong,
    /// A message exceeded [`MAX_DATA`].
    TooMuchData,
    /// A reply exceeded [`MAX_REPLY_LINES`] or [`MAX_REPLY_TEXT`].
    ReplyLines,
    /// Storage for a bounded DATA assembly could not be allocated.
    Allocation,
    /// EOF interrupted DATA or a multiline reply.
    Incomplete,
    /// A line inside a multiline reply ended with a bare LF.
    ReplyLineEnding,
    /// A line inside a multiline reply held invalid UTF-8, NUL, or a
    /// forbidden control character.
    ReplyText,
    /// A line inside a multiline reply had an invalid code or separator.
    ReplyCode,
    /// A multiline reply changed its code before the final line.
    ReplyMismatch,
    /// A mode change was requested outside a command boundary.
    State,
}

impl FrameError {
    /// The fault of a malformed line inside a multiline reply.
    /// Only these four faults reach a reply line in progress.
    fn reply(e: Error) -> FrameError {
        match e {
            Error::LineEnding => FrameError::ReplyLineEnding,
            Error::Text => FrameError::ReplyText,
            Error::ReplyMismatch => FrameError::ReplyMismatch,
            _ => FrameError::ReplyCode,
        }
    }

    /// The same fault for a line read on its own, if this is a malformed
    /// line inside a multiline reply.
    fn reply_line(self) -> Option<Error> {
        match self {
            FrameError::ReplyLineEnding => Some(Error::LineEnding),
            FrameError::ReplyText => Some(Error::Text),
            FrameError::ReplyCode => Some(Error::ReplyCode),
            FrameError::ReplyMismatch => Some(Error::ReplyMismatch),
            _ => None,
        }
    }
}

impl core::fmt::Display for FrameError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Line(_) => f.write_str("SMTP line framing failed"),
            Self::LineTooLong => Error::LineTooLong.fmt(f),
            Self::TooMuchData => Error::TooMuchData.fmt(f),
            Self::ReplyLines => Error::ReplyLines.fmt(f),
            Self::Allocation => f.write_str("SMTP assembly allocation failed"),
            Self::Incomplete => f.write_str("incomplete SMTP assembly"),
            Self::ReplyLineEnding => Error::LineEnding.fmt(f),
            Self::ReplyText => Error::Text.fmt(f),
            Self::ReplyCode => Error::ReplyCode.fmt(f),
            Self::ReplyMismatch => Error::ReplyMismatch.fmt(f),
            Self::State => f.write_str("SMTP mode change requires a command boundary"),
        }
    }
}
impl core::error::Error for FrameError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Line(e) => Some(e),
            _ => None,
        }
    }
}

impl Wire for Command {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one command with CRLF. Refuses trailing bytes,
    /// invalid text or verbs, and lines over [`MAX_LINE`]. Unknown verbs
    /// are preserved. Verbs are normalized to uppercase.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let mut lines = codec::Lines::new(MAX_LINE - 2, codec::Ending::Crlf);
        match smtp_line(&mut lines, bytes, true, false).map_err(Error::Framing)? {
            codec::Step::Item(line, used) if used == bytes.len() => Command::parse_line(&line?),
            codec::Step::Item(_, _) => Err(Error::Trailing),
            _ => Err(Error::Incomplete),
        }
    }

    /// Appends the command and CRLF. Refuses invalid verbs, non-uppercase
    /// verbs, forbidden text, and lines longer than [`MAX_LINE`].
    /// Errors leave `out` unchanged. Arguments are never changed.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        self.validate().map_err(|_| Error::Unwritable)?;
        if self.verb.bytes().any(|b| b.is_ascii_lowercase()) {
            return Err(Error::Unwritable);
        }
        let size = self
            .verb
            .len()
            .checked_add(self.arg.as_ref().map_or(0, String::len))
            .and_then(|n| n.checked_add(usize::from(self.arg.is_some())))
            .and_then(|n| n.checked_add(2))
            .ok_or(Error::Unwritable)?;
        out.try_reserve(size).map_err(|_| Error::Unwritable)?;
        out.extend_from_slice(self.verb.as_bytes());
        if let Some(arg) = &self.arg {
            out.push(b' ');
            out.extend_from_slice(arg.as_bytes());
        }
        out.extend_from_slice(b"\r\n");
        Ok(())
    }
}

impl Wire for Reply {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one complete reply. Refuses trailing bytes, missing CRLF,
    /// invalid codes or text, mismatched continuation codes, and limits
    /// above [`MAX_LINE`], [`MAX_REPLY_LINES`], or [`MAX_REPLY_TEXT`].
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        fictionet::stdlib::codec::decode_exact(
            Replies::new(),
            bytes,
            |e| e,
            |e| e.reply_line().unwrap_or(Error::Framing(e)),
            Error::Incomplete,
            Error::Trailing,
        )
    }

    /// Appends the reply with CRLF. Refuses invalid codes, empty or
    /// oversized line lists, forbidden text, and lines over [`MAX_LINE`].
    /// Errors leave `out` unchanged.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if !valid_code(self.code) || self.lines.is_empty() || self.lines.len() > MAX_REPLY_LINES {
            return Err(Error::Unwritable);
        }
        let mut size = 0usize;
        for line in &self.lines {
            if line.len() > MAX_LINE - 6 || text(line.as_bytes()).is_err() {
                return Err(Error::Unwritable);
            }
            size = size.checked_add(line.len() + 6).ok_or(Error::Unwritable)?;
        }
        out.try_reserve(size).map_err(|_| Error::Unwritable)?;
        let code = self.code.to_string();
        for (i, line) in self.lines.iter().enumerate() {
            out.extend_from_slice(code.as_bytes());
            out.push(if i + 1 == self.lines.len() {
                b' '
            } else {
                b'-'
            });
            out.extend_from_slice(line.as_bytes());
            out.extend_from_slice(b"\r\n");
        }
        Ok(())
    }
}

impl Wire for Request {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one command and interprets its arguments. Refuses invalid
    /// command framing, paths, parameters, and arguments for known verbs.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        Self::from_command(&Command::parse(bytes)?)
    }

    /// Appends one request. Refuses invalid arguments and values that
    /// would parse differently. Errors leave `out` unchanged.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        self.to_command()?.write(out)
    }
}

/// An unstuffed SMTP message whose wire form ends in a dot line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Data {
    /// Message bytes, including each content line's CRLF.
    pub bytes: Vec<u8>,
}

impl Wire for Data {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one dot-terminated message and removes transparency dots.
    /// Refuses trailing bytes, missing CRLF, NUL, lines over
    /// [`MAX_DATA_LINE`], and messages over [`MAX_DATA`].
    fn parse(mut bytes: &[u8]) -> Result<Self, Error> {
        let mut server = Inputs::new();
        server.start_data().map_err(Error::Framing)?;
        loop {
            match server.decode(bytes, true).map_err(Error::Framing)? {
                codec::Step::Item(item, used) => {
                    let Input::Message(message) = item? else {
                        return Err(Error::Incomplete);
                    };
                    if used != bytes.len() {
                        return Err(Error::Trailing);
                    }
                    return Ok(Self { bytes: message });
                }
                codec::Step::Skip(used) => bytes = bytes.get(used..).ok_or(Error::Incomplete)?,
                _ => return Err(Error::Incomplete),
            }
        }
    }

    /// Appends dot-stuffed lines and the terminating dot. Refuses NUL,
    /// bare CR or LF, unterminated content, and line or message overflow.
    /// Empty messages and 8-bit content are allowed. Errors leave `out`
    /// unchanged; extension negotiation belongs to the caller.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let size = codec::dot_body::encoded_len(&self.bytes, MAX_DATA, |content, _| {
            check_data_line(content).is_ok()
        })
        .ok_or(Error::Unwritable)?;
        out.try_reserve(size).map_err(|_| Error::Unwritable)?;
        codec::dot_body::write(&self.bytes, out);
        Ok(())
    }
}

fn smtp_line(
    lines: &mut codec::Lines,
    input: &[u8],
    eof: bool,
    recover_long: bool,
) -> Result<codec::Step<Result<Vec<u8>, Error>>, FrameError> {
    let step = match lines.decode(input, eof) {
        Ok(step) => step,
        Err(never) => match never {},
    };
    Ok(match step {
        codec::Step::Item(Ok(line), used) => codec::Step::Item(Ok(line), used),
        codec::Step::Item(Err(codec::LineError::BareLf), used) => {
            codec::Step::Item(Err(Error::LineEnding), used)
        }
        codec::Step::Item(Err(codec::LineError::TooLong { .. }), used) if recover_long => {
            codec::Step::Item(Err(Error::LineTooLong), used)
        }
        codec::Step::Item(Err(e), _) => return Err(FrameError::Line(e)),
        codec::Step::Skip(used) => codec::Step::Skip(used),
        codec::Step::Need => codec::Step::Need,
        codec::Step::End => codec::Step::End,
    })
}

/// One command, raw AUTH response, or complete, unstuffed DATA message from [`Inputs`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Input {
    /// A command, with its verb normalized to upper case.
    Command(Command),
    /// A raw response without CRLF, selected by [`Inputs::expect_line`].
    /// Bytes are unchanged, including empty responses and `*` cancellation.
    Line(Vec<u8>),
    /// DATA bytes, including each content line's CRLF, without the terminator.
    Message(Vec<u8>),
}

#[derive(PartialEq, Eq)]
enum Mode {
    Command,
    Line,
    Data,
    End,
}

/// Reads SMTP commands, AUTH responses and DATA over [`codec::Lines`].
///
/// CRLF is required. Command lines use [`MAX_LINE`]. DATA lines use
/// [`MAX_DATA_LINE`], plus one transparency dot on the wire. Input capacity
/// is always `MAX_AUTH_LINE + 2`, so mode changes never need a larger buffer.
/// DATA assembly holds at most [`MAX_DATA`] bytes. Scanning is linear.
///
/// Malformed or overlong commands and raw response framing errors are error
/// items; the rest of an overlong line is skipped through LF. Bad DATA
/// content rejects the message at its dot terminator. DATA line overflow,
/// unterminated lines, assembly overflow, and EOF before the dot terminate
/// the stream. An overlong command or response cut off at EOF is skipped
/// after its error item, then ends cleanly.
///
/// Call [`start_data`](Self::start_data) between items after accepting DATA.
/// The terminator returns to command mode, including for rejected messages.
/// Call [`expect_line`](Self::expect_line) after each AUTH challenge for one
/// raw response bounded by [`MAX_AUTH_LINE`] bytes excluding CRLF. Command
/// framing resumes after that line, including after an error. SASL validation,
/// cancellation replies and authentication results belong to the caller.
/// Mode changes are refused while a line is partial or being skipped.
/// For an accepted STARTTLS, call [`handoff`](Self::handoff), then use
/// [`codec::Stream::into_parts`] to obtain unread TLS bytes.
///
/// ```
/// use fictionet::stdlib::{codec::Stream, protocols::smtp::{Inputs, Input}};
/// let mut stream = Stream::new(Inputs::new());
/// assert_eq!(stream.push(b"DATA\r\n..x\r\n.\r\nQUIT\r\n"), 20);
/// assert!(matches!(stream.next(), Some(Ok(Ok(Input::Command(_))))));
/// stream.decoder().start_data().unwrap();
/// assert_eq!(stream.next(), Some(Ok(Ok(Input::Message(b".x\r\n".to_vec())))));
/// assert!(matches!(stream.next(), Some(Ok(Ok(Input::Command(_))))));
/// ```
pub struct Inputs {
    lines: codec::Lines,
    mode: Mode,
    partial: bool,
    skipping: bool,
    data: codec::dot_body::Accumulator<Error>,
}

impl Default for Inputs {
    fn default() -> Self {
        Self::new()
    }
}

impl Inputs {
    /// Creates an empty decoder in command mode.
    pub fn new() -> Self {
        Self {
            lines: codec::Lines::new(MAX_LINE - 2, codec::Ending::Crlf),
            mode: Mode::Command,
            partial: false,
            skipping: false,
            data: codec::dot_body::Accumulator::new(MAX_DATA),
        }
    }

    /// Starts DATA at a command boundary after the world accepts it.
    /// Refuses other modes, partial lines, and lines still being skipped
    /// with [`FrameError::State`], without changing the mode.
    pub fn start_data(&mut self) -> Result<(), FrameError> {
        if self.mode != Mode::Command || self.partial || self.skipping {
            return Err(FrameError::State);
        }
        self.mode = Mode::Data;
        self.lines = codec::Lines::new(MAX_DATA_LINE - 1, codec::Ending::Crlf);
        Ok(())
    }

    /// Selects one raw AUTH response or cancellation line at a command boundary.
    /// Preserves all bytes except CRLF, up to [`MAX_AUTH_LINE`] content bytes.
    /// Refuses other modes, partial lines, and lines still being skipped
    /// with [`FrameError::State`], without changing the mode. After this line
    /// or its error item, command framing resumes once any skipping finishes.
    pub fn expect_line(&mut self) -> Result<(), FrameError> {
        if self.mode != Mode::Command || self.partial || self.skipping {
            return Err(FrameError::State);
        }
        self.mode = Mode::Line;
        self.lines = codec::Lines::new(MAX_AUTH_LINE, codec::Ending::Crlf);
        Ok(())
    }

    /// Ends SMTP decoding at a command boundary for an accepted protocol switch.
    /// Refuses other modes, partial lines, and lines still being skipped
    /// with [`FrameError::State`], without changing the mode.
    pub fn handoff(&mut self) -> Result<(), FrameError> {
        if self.mode != Mode::Command || self.partial || self.skipping {
            return Err(FrameError::State);
        }
        self.mode = Mode::End;
        Ok(())
    }
}

impl Decode for Inputs {
    type Item = Result<Input, Error>;
    type Error = FrameError;
    const NAME: &'static str = "SMTP server";

    fn capacity(&self) -> usize {
        MAX_AUTH_LINE + 2
    }

    fn held(&self) -> usize {
        self.data.held()
    }

    fn decode(&mut self, input: &[u8], eof: bool) -> Result<codec::Step<Self::Item>, FrameError> {
        if self.mode == Mode::End {
            return Ok(codec::Step::End);
        }
        let (line, used) = match smtp_line(&mut self.lines, input, eof, true)? {
            codec::Step::Item(line, used) => (line, used),
            codec::Step::Need => {
                self.partial = !input.is_empty();
                return if eof && self.mode == Mode::Data {
                    Err(FrameError::Incomplete)
                } else {
                    Ok(codec::Step::Need)
                };
            }
            codec::Step::Skip(used) => {
                self.skipping = input.get(used.saturating_sub(1)) != Some(&b'\n');
                if !self.skipping {
                    self.lines = codec::Lines::new(MAX_LINE - 2, codec::Ending::Crlf);
                }
                return Ok(codec::Step::Skip(used));
            }
            codec::Step::End => return Ok(codec::Step::End),
        };
        self.partial = false;
        if self.mode == Mode::Command || self.mode == Mode::Line {
            self.skipping = matches!(line, Err(Error::LineTooLong))
                && input.get(used.saturating_sub(1)) != Some(&b'\n');
            let raw = self.mode == Mode::Line;
            self.mode = Mode::Command;
            if !self.skipping {
                self.lines = codec::Lines::new(MAX_LINE - 2, codec::Ending::Crlf);
            }
            return Ok(codec::Step::Item(
                line.and_then(|b| {
                    if raw {
                        Ok(Input::Line(b))
                    } else {
                        Command::parse_line(&b).map(Input::Command)
                    }
                }),
                used,
            ));
        }
        if matches!(line, Err(Error::LineTooLong)) {
            return Err(FrameError::LineTooLong);
        }
        let step = self.data.push(
            line.as_deref().map_err(|&error| error),
            used,
            |content| match check_data_line(content) {
                Err(Error::LineTooLong) => Err(FrameError::LineTooLong),
                result => Ok(result.err()),
            },
            |error| match error {
                codec::ReserveError::TooLong { .. } => FrameError::TooMuchData,
                codec::ReserveError::Allocation => FrameError::Allocation,
            },
        )?;
        if matches!(step, codec::Step::Item(..)) {
            self.mode = Mode::Command;
            self.lines = codec::Lines::new(MAX_LINE - 2, codec::Ending::Crlf);
        }
        Ok(step.map(|body| body.map(Input::Message)))
    }
}

/// Reads SMTP replies over CRLF lines bounded by [`MAX_LINE`].
///
/// Hyphen continuations are assembled under [`MAX_REPLY_LINES`] and
/// [`MAX_REPLY_TEXT`]. A malformed line outside an assembly yields an error
/// item. A malformed line within a multiline reply ends the stream so its
/// remaining lines cannot be mistaken for another reply. Oversized lines and
/// assemblies, or EOF in a continuation, also end the stream.
pub struct Replies {
    lines: codec::Lines,
    pending: Option<Reply>,
    text_size: usize,
}

impl Default for Replies {
    fn default() -> Self {
        Self::new()
    }
}

impl Replies {
    /// Creates a decoder with no pending reply.
    pub fn new() -> Self {
        Self {
            lines: codec::Lines::new(MAX_LINE - 2, codec::Ending::Crlf),
            pending: None,
            text_size: 0,
        }
    }
}

impl Decode for Replies {
    type Item = Result<Reply, Error>;
    type Error = FrameError;
    const NAME: &'static str = "SMTP replies";

    fn capacity(&self) -> usize {
        MAX_LINE
    }

    fn held(&self) -> usize {
        self.text_size
    }

    fn decode(&mut self, input: &[u8], eof: bool) -> Result<codec::Step<Self::Item>, FrameError> {
        let (line, used) = match smtp_line(&mut self.lines, input, eof, false)? {
            codec::Step::Item(line, used) => (line, used),
            codec::Step::Need if eof && self.pending.is_some() => {
                return Err(FrameError::Incomplete);
            }
            codec::Step::Need => return Ok(codec::Step::Need),
            codec::Step::Skip(used) => return Ok(codec::Step::Skip(used)),
            codec::Step::End => return Ok(codec::Step::End),
        };
        let pending = self.pending.is_some();
        let result = line.and_then(|line| {
            let (code, more, text) = reply_line(&line)?;
            let reply = self.pending.get_or_insert_with(|| Reply {
                code,
                lines: Vec::new(),
            });
            if reply.code != code {
                return Err(Error::ReplyMismatch);
            }
            if reply.lines.len() >= MAX_REPLY_LINES {
                return Err(Error::ReplyLines);
            }
            self.text_size = self
                .text_size
                .checked_add(text.len())
                .filter(|&size| size <= MAX_REPLY_TEXT)
                .ok_or(Error::ReplyLines)?;
            reply.lines.push(text.to_string());
            if more && reply.lines.len() >= MAX_REPLY_LINES {
                return Err(Error::ReplyLines);
            }
            Ok(more)
        });
        match result {
            Ok(true) => Ok(codec::Step::Skip(used)),
            Ok(false) => {
                self.text_size = 0;
                Ok(codec::Step::Item(
                    self.pending.take().ok_or(Error::ReplyCode),
                    used,
                ))
            }
            Err(Error::ReplyLines) => Err(FrameError::ReplyLines),
            Err(e) if pending => Err(FrameError::reply(e)),
            Err(e) => {
                self.pending = None;
                self.text_size = 0;
                Ok(codec::Step::Item(Err(e), used))
            }
        }
    }
}

