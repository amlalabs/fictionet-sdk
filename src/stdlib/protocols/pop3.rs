//! POP3: reading and writing commands and replies, with no I/O.
//!
//! `Command`, `Request`, and `Reply` implement `Wire`. `Inputs` and `Outputs`
//! decode the two directions. Reply expectations are framing state, not an
//! authenticated mail session. There is no mailbox server layer or TLS transport.
//!
//! POP3 is how a mail client downloads mail from its server. The client
//! connects over TCP, usually to port 110, and sends commands one per
//! line, such as `USER alice` or `RETR 1`. The server answers each with a
//! status line that starts `+OK` or `-ERR`. Some answers carry a body
//! after the status line: a message, a list of messages, or a list of
//! capabilities. The body is sent a line at a time and ends with a line
//! holding a single dot. A body line that starts with a dot gets a second
//! dot in front of it, so it is never read as the end. This module follows
//! RFC 1939 (POP3), RFC 2449 (`CAPA` and response codes such as
//! `[IN-USE]`), RFC 2595 (`STLS`) and RFC 3206 (the `SYS` and `AUTH`
//! response codes).
//!
//! A mail server is a [layer](fictionet::stdlib::layer) over a byte stream
//! that reads it with a [`Stream`](fictionet::stdlib::codec::Stream) of
//! [`Inputs`] to interpret each [`Request`] and write a [`Reply`]; it calls
//! `stream.decoder().expect_line()` to read an AUTH answer.
//! Clients use [`Stream<Outputs>`](fictionet::stdlib::codec::Stream) and queue
//! whether each reply has a body with [`Outputs::expect`]. CRLF is required.
//! Bad or overlong commands are error items. Overlong command remainders are
//! skipped through LF, including at EOF. Short partial lines at EOF end the
//! stream. Bad status lines end the stream when a body was expected; other bad
//! status lines are error items. Bodies are bounded by [`MAX_BODY`] and their
//! wire lines by [`MAX_DATA_LINE`]. Mailboxes, authentication, and message
//! storage belong to world code.
//!
//! During AUTH (RFC 5034), select one raw line between items with
//! [`Inputs::expect_line`] or [`Outputs::expect_line`]. A challenge (`+`
//! alone or `+ ` and data) leaves AUTH's reply expectation queued. A final
//! status line consumes it.
//!
//! ```
//! use fictionet::stdlib::{codec::{Stream, Wire}, protocols::pop3::{Inputs, Input, Request, Reply, Outputs, Output}};
//!
//! let mut commands = Stream::new(Inputs::new());
//! assert_eq!(commands.push(b"USER alice\r\n"), 12);
//! let Some(Ok(Ok(Input::Command(command)))) = commands.next() else { panic!() };
//! assert_eq!(Request::from_command(&command).unwrap(), Request::User("alice".into()));
//! let mut out = Vec::new();
//! Reply::ok("alice is welcome").write(&mut out).unwrap();
//! let mut replies = Stream::new(Outputs::new());
//! replies.decoder().expect(false).unwrap();
//! assert_eq!(replies.push(&out), out.len());
//! assert_eq!(replies.next(), Some(Ok(Ok(Output::Reply(Reply::ok("alice is welcome"))))));
//! ```

extern crate alloc;

use self::alloc::{collections::VecDeque, string::String, vec::Vec};
use fictionet::stdlib::codec::ascii::{self, hex_value as hex};
use fictionet::stdlib::codec::{self, Decode, Wire};
use std::num::NonZeroU32;

/// The TCP port POP3 servers listen on.
pub const PORT: u16 = 110;
/// The longest command line, counting its CRLF (RFC 2449, section 4).
/// RFC 1939 also held each argument to 40 bytes. RFC 2449 lifts that
/// limit, so an argument is held only by the length of the line.
pub const MAX_COMMAND_LINE: usize = 255;
/// The shortest command keyword. A keyword is printable ASCII other than
/// space (RFC 2449, section 3).
pub const MIN_KEYWORD: usize = 3;
/// The longest command keyword.
pub const MAX_KEYWORD: usize = 4;
/// The longest status line, the first line of a reply, counting its CRLF
/// (RFC 2449, section 4).
pub const MAX_REPLY_LINE: usize = 512;
/// The longest line of a reply's body, as sent, counting its CRLF. RFC 1939
/// sets no limit. RFC 5322 allows mail lines of 1000 bytes, and this is
/// well above that.
pub const MAX_DATA_LINE: usize = 4096;
/// The most bytes a reply's body may hold, after the dots added in front
/// of lines are taken off, counting the CRLF of every line.
pub const MAX_BODY: usize = 8 << 20;
/// The longest response code, the text between the brackets: what fits in
/// a `+OK` status line with no text. RFC 2449 sets no limit of its own, so
/// a code is held only by the length of its line. A `-ERR` line has room
/// for one byte less.
pub const MAX_CODE: usize = MAX_REPLY_LINE - 8;
/// The longest raw line [`Inputs::expect_line`] and [`Outputs::expect_line`]
/// select, excluding CRLF. The base64
/// lines of an `AUTH` exchange have no limit of their own (RFC 5034,
/// section 4), and this is well above what common mechanisms send.
pub const MAX_AUTH_LINE: usize = 16 << 10;
/// The longest unique-id a `UIDL` listing may give (RFC 1939, section 7).
pub const MAX_UID: usize = 70;

/// Response codes from RFC 2449 and RFC 3206. A server puts one in
/// brackets after the status, as in `-ERR [IN-USE] Mailbox locked`.
pub mod code {
    /// The user may not log in again so soon (RFC 2449).
    pub const LOGIN_DELAY: &str = "LOGIN-DELAY";
    /// The mailbox is locked by another session (RFC 2449).
    pub const IN_USE: &str = "IN-USE";
    /// A passing problem on the server. Trying later may work (RFC 3206).
    pub const SYS_TEMP: &str = "SYS/TEMP";
    /// A lasting problem on the server (RFC 3206).
    pub const SYS_PERM: &str = "SYS/PERM";
    /// The credentials were wrong (RFC 3206).
    pub const AUTH: &str = "AUTH";
}

/// One command line, split into its keyword and the text after it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Command {
    /// The keyword, such as `RETR`, in upper case. Keywords are three or
    /// four printable ASCII characters other than space.
    pub keyword: String,
    /// Everything after the space that follows the keyword, or `None` if
    /// nothing follows it.
    pub argument: Option<String>,
}

/// Why bytes are not a POP3 command, reply or listing, or a value cannot
/// be written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The command line exceeded [`MAX_COMMAND_LINE`], or [`MAX_AUTH_LINE`]
    /// in raw mode. A server answers with `-ERR` and reads the next line.
    LineTooLong,
    /// The command line was not UTF-8, or held a control character.
    BadCharacter,
    /// The keyword was not three or four printable ASCII characters.
    BadKeyword,
    /// An argument the command needs is not there.
    MissingArgument,
    /// There are more arguments than the command takes.
    ExtraArgument,
    /// Arguments were not split by single spaces.
    ArgumentSpacing,
    /// A number was not decimal digits, did not fit, or was a message
    /// number of 0.
    BadNumber,
    /// An `APOP` digest was not 32 hex digits.
    BadDigest,
    /// The status line did not start with `+OK` or `-ERR` followed by a
    /// space or the end of the line, or its text was not UTF-8 without
    /// NUL, CR, or LF. A raw AUTH challenge ending in bare LF also gives
    /// this.
    BadStatus,
    /// A body line used bare LF or contained an embedded CR. The whole
    /// reply is rejected at its dot terminator.
    BadBodyLine,
    /// A scan or unique-id listing is invalid or oversized.
    Listing,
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
            Error::LineTooLong => "command line too long",
            Error::BadCharacter => "bad character in command line",
            Error::BadKeyword => "bad command keyword",
            Error::MissingArgument => "missing argument",
            Error::ExtraArgument => "too many arguments",
            Error::ArgumentSpacing => "arguments must be split by single spaces",
            Error::BadNumber => "bad number",
            Error::BadDigest => "digest must be 32 hex digits",
            Error::BadStatus => "status is not +OK or -ERR",
            Error::BadBodyLine => "body line requires CRLF without embedded CR",
            Error::Listing => "invalid POP3 listing",
            Error::Framing(_) => "POP3 framing failed",
            Error::Incomplete => "incomplete POP3 value",
            Error::Trailing => "bytes after POP3 value",
            Error::Unwritable => "POP3 value cannot be written without changing it",
        })
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Error::Framing(e) => Some(e),
            _ => None,
        }
    }
}

impl Command {
    fn parse_line(line: &[u8]) -> Result<Command, Error> {
        if line.len() > MAX_COMMAND_LINE - 2 {
            return Err(Error::LineTooLong);
        }
        let s = std::str::from_utf8(line).map_err(|_| Error::BadCharacter)?;
        if s.chars().any(char::is_control) {
            return Err(Error::BadCharacter);
        }
        let (keyword, argument) = match s.split_once(' ') {
            Some((k, a)) => (k, Some(a)),
            None => (s, None),
        };
        if !(MIN_KEYWORD..=MAX_KEYWORD).contains(&keyword.len())
            || !keyword.bytes().all(|c| c.is_ascii_graphic())
        {
            return Err(Error::BadKeyword);
        }
        Ok(Command {
            keyword: keyword.to_ascii_uppercase(),
            argument: argument.filter(|a| !a.is_empty()).map(String::from),
        })
    }
}

/// A command this module knows, with its arguments read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Request {
    /// `USER name`: the mailbox to log in to.
    User(String),
    /// `PASS string`: the password, after `USER`. It is the whole rest of
    /// the line, spaces included (RFC 1939, section 7).
    Pass(String),
    /// `APOP name digest`: log in with the MD5 digest of the greeting's
    /// timestamp and a shared secret, in place of `USER` and `PASS`.
    Apop {
        /// The mailbox.
        name: String,
        /// The 16-byte digest, sent as 32 hex digits.
        digest: [u8; 16],
    },
    /// `STAT`: how many messages there are, and their size.
    Stat,
    /// `LIST [msg]`: the size of one message, or of every message.
    List(Option<NonZeroU32>),
    /// `RETR msg`: one whole message.
    Retr(NonZeroU32),
    /// `DELE msg`: mark a message to be deleted at `QUIT`.
    Dele(NonZeroU32),
    /// `NOOP`: do nothing.
    Noop,
    /// `RSET`: unmark every message marked for deletion.
    Rset,
    /// `QUIT`: delete marked messages and close.
    Quit,
    /// `TOP msg n`: a message's headers and the first `lines` lines of its
    /// body.
    Top {
        /// The message.
        msg: NonZeroU32,
        /// How many lines of the body to send.
        lines: u32,
    },
    /// `UIDL [msg]`: the unique-id of one message, or of every message.
    Uidl(Option<NonZeroU32>),
    /// `CAPA`: the server's capabilities (RFC 2449).
    Capa,
    /// `STLS`: start TLS on this connection (RFC 2595). Bytes a decoder
    /// still holds after this command came in the clear, so a server
    /// starts a new [`Inputs`] stream once TLS is up.
    Stls,
    /// An unknown keyword, such as `AUTH`. The writer refuses keywords
    /// that would parse as a known request.
    Other(Command),
}

impl Request {
    /// Reads a command's arguments. A keyword this module does not know
    /// gives [`Request::Other`].
    pub fn from_command(c: &Command) -> Result<Request, Error> {
        let keyword = c.keyword.to_ascii_uppercase();
        let arg = c.argument.as_deref().filter(|a| !a.is_empty());
        let args = || split_args(arg);
        let none = || match arg {
            None => Ok(()),
            Some(_) => Err(Error::ExtraArgument),
        };
        Ok(match keyword.as_str() {
            "USER" => {
                let [name] = exact(args()?)?;
                Request::User(name.to_string())
            }
            "PASS" => Request::Pass(arg.ok_or(Error::MissingArgument)?.to_string()),
            "APOP" => {
                let [name, digest] = exact(args()?)?;
                Request::Apop {
                    name: name.to_string(),
                    digest: parse_digest(digest)?,
                }
            }
            "STAT" => none().map(|()| Request::Stat)?,
            "LIST" => Request::List(optional(args()?)?.map(message).transpose()?),
            "RETR" => {
                let [m] = exact(args()?)?;
                Request::Retr(message(m)?)
            }
            "DELE" => {
                let [m] = exact(args()?)?;
                Request::Dele(message(m)?)
            }
            "NOOP" => none().map(|()| Request::Noop)?,
            "RSET" => none().map(|()| Request::Rset)?,
            "QUIT" => none().map(|()| Request::Quit)?,
            "TOP" => {
                let [m, n] = exact(args()?)?;
                let lines = decimal(n)
                    .and_then(|n| u32::try_from(n).ok())
                    .ok_or(Error::BadNumber)?;
                Request::Top {
                    msg: message(m)?,
                    lines,
                }
            }
            "UIDL" => Request::Uidl(optional(args()?)?.map(message).transpose()?),
            "CAPA" => none().map(|()| Request::Capa)?,
            "STLS" => none().map(|()| Request::Stls)?,
            _ => Request::Other(c.clone()),
        })
    }

    /// Builds a command without changing credentials or arguments.
    /// Refuses fields that exceed the command limit or parse differently.
    pub fn to_command(&self) -> Result<Command, Error> {
        let short = |s: &str| {
            if s.len() > MAX_COMMAND_LINE {
                Err(Error::Unwritable)
            } else {
                Ok(s.to_string())
            }
        };
        let with = |keyword: &str, argument: Option<String>| Command {
            keyword: keyword.to_string(),
            argument,
        };
        let command = match self {
            Self::User(name) => with("USER", Some(short(name)?)),
            Self::Pass(password) => with("PASS", Some(short(password)?)),
            Self::Apop { name, digest } => {
                let name = short(name)?;
                let hex: String = digest.iter().map(|b| format!("{b:02x}")).collect();
                with("APOP", Some(format!("{name} {hex}")))
            }
            Self::Stat => with("STAT", None),
            Self::List(m) => with("LIST", m.map(|m| m.to_string())),
            Self::Retr(m) => with("RETR", Some(m.to_string())),
            Self::Dele(m) => with("DELE", Some(m.to_string())),
            Self::Noop => with("NOOP", None),
            Self::Rset => with("RSET", None),
            Self::Quit => with("QUIT", None),
            Self::Top { msg, lines } => with("TOP", Some(format!("{msg} {lines}"))),
            Self::Uidl(m) => with("UIDL", m.map(|m| m.to_string())),
            Self::Capa => with("CAPA", None),
            Self::Stls => with("STLS", None),
            Self::Other(c) => {
                c.validate()?;
                c.clone()
            }
        };
        command.validate()?;
        if Self::from_command(&command).as_ref() != Ok(self) {
            return Err(Error::Unwritable);
        }
        Ok(command)
    }

    /// Whether a `+OK` answer to this request carries a body: `LIST` and
    /// `UIDL` with no argument, `RETR`, `TOP` and `CAPA`. A `-ERR` answer
    /// never does. Pass this to [`Outputs::expect`].
    pub fn multi_line(&self) -> bool {
        matches!(
            self,
            Request::List(None)
                | Request::Uidl(None)
                | Request::Retr(_)
                | Request::Top { .. }
                | Request::Capa
        )
    }
}

/// One reply: the status line and, for some commands, a body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reply {
    /// Whether the status was `+OK` rather than `-ERR`.
    pub ok: bool,
    /// The response code, without its brackets, such as `SYS/TEMP`
    /// (RFC 2449, section 8).
    pub code: Option<String>,
    /// UTF-8 text after the status and response code, without NUL or CR/LF.
    pub text: String,
    /// The body, for a reply that has one, with the extra dots taken off.
    /// Every line in it ends with CRLF.
    pub body: Option<Vec<u8>>,
}

impl Reply {
    /// A `+OK` reply with this text.
    pub fn ok(text: &str) -> Reply {
        Reply {
            ok: true,
            code: None,
            text: text.to_string(),
            body: None,
        }
    }

    /// A `-ERR` reply with this text.
    pub fn err(text: &str) -> Reply {
        Reply {
            ok: false,
            code: None,
            text: text.to_string(),
            body: None,
        }
    }

    /// The reply with a response code, such as [`code::IN_USE`].
    pub fn with_code(mut self, code: &str) -> Reply {
        self.code = Some(code.to_string());
        self
    }

    /// The reply with a body. The writer requires CRLF on every line.
    pub fn with_body(mut self, body: Vec<u8>) -> Reply {
        self.body = Some(body);
        self
    }

    /// The answer to `STAT`: how many messages, and their size in bytes.
    pub fn stat(count: u32, octets: u64) -> Reply {
        Reply::ok(&format!("{count} {octets}"))
    }

    fn parse_line(line: &[u8]) -> Result<Reply, Error> {
        let (ok, rest) = if let Some(r) = line.strip_prefix(b"+OK") {
            (true, r)
        } else if let Some(r) = line.strip_prefix(b"-ERR") {
            (false, r)
        } else {
            return Err(Error::BadStatus);
        };
        let rest = match rest {
            [] => rest,
            [b' ', t @ ..] => t,
            _ => return Err(Error::BadStatus),
        };
        let rest = core::str::from_utf8(rest).map_err(|_| Error::BadStatus)?;
        if rest.bytes().any(|b| matches!(b, 0 | b'\r' | b'\n')) {
            return Err(Error::BadStatus);
        }
        let (code, text) = match split_code(rest.as_bytes()) {
            Some((code, text)) => (
                Some(
                    core::str::from_utf8(code)
                        .map_err(|_| Error::BadStatus)?
                        .to_string(),
                ),
                core::str::from_utf8(text)
                    .map_err(|_| Error::BadStatus)?
                    .to_string(),
            ),
            None => (None, rest.to_string()),
        };
        Ok(Reply {
            ok,
            code,
            text,
            body: None,
        })
    }

    /// Whether the reply's response code is `code` or a more detailed form
    /// of it. Codes are compared without regard to case, and levels after
    /// `code` are ignored, as RFC 2449, section 8 asks of clients. So a
    /// reply with `[sys/temp/disk]` has the code [`code::SYS_TEMP`] and the
    /// code `SYS`. An empty `code` matches nothing.
    pub fn has_code(&self, code: &str) -> bool {
        let Some(own) = self.code.as_deref() else {
            return false;
        };
        let (own, want) = (own.as_bytes(), code.as_bytes());
        !want.is_empty()
            && own
                .get(..want.len())
                .is_some_and(|head| head.eq_ignore_ascii_case(want))
            && matches!(own.get(want.len()), None | Some(b'/'))
    }

    /// The body's lines, without their line ends, one at a time. A reply
    /// with no body has none.
    pub fn lines(&self) -> impl Iterator<Item = &[u8]> {
        self.body.as_deref().into_iter().flat_map(body_lines)
    }

    /// The timestamp a server's greeting offers for `APOP`, such as
    /// `<1896.697170952@dbc.mit.edu>`, brackets included. It is the first
    /// `<` and the next `>`, with only printable ASCII other than space
    /// between them (RFC 2449, section 3).
    pub fn timestamp(&self) -> Option<&str> {
        let start = self.text.find('<')?;
        let end = start.checked_add(self.text.get(start..)?.find('>')?)?;
        let stamp = self.text.get(start..=end)?;
        stamp.bytes().all(|c| c.is_ascii_graphic()).then_some(stamp)
    }

    /// The count and size an answer to `STAT` gives. Text after the size's
    /// digits is allowed and ignored (RFC 1939, section 5).
    pub fn drop_listing(&self) -> Option<(u32, u64)> {
        let mut parts = self.text.splitn(2, ' ');
        let count = u32::try_from(decimal(parts.next()?)?).ok()?;
        Some((count, leading_decimal(parts.next()?)?))
    }
}

/// Reads a scan listing, `msg octets`: one line of the answer to `LIST`,
/// or the text of the answer to `LIST msg`. Text after the size's digits
/// is allowed and ignored (RFC 1939, section 5).
fn parse_scan_listing(line: &[u8]) -> Option<(NonZeroU32, u64)> {
    let s = std::str::from_utf8(line).ok()?;
    let (msg, rest) = s.split_once(' ')?;
    Some((message(msg).ok()?, leading_decimal(rest)?))
}

/// Reads a unique-id listing, `msg uid`: one line of the answer to
/// `UIDL`, or the text of the answer to `UIDL msg`. The unique-id is 1 to
/// [`MAX_UID`] printable ASCII characters other than space.
fn parse_unique_id_listing(line: &[u8]) -> Option<(NonZeroU32, String)> {
    let s = std::str::from_utf8(line).ok()?;
    let (msg, uid) = s.split_once(' ')?;
    if uid.is_empty() || uid.len() > MAX_UID || !uid.bytes().all(|c| c.is_ascii_graphic()) {
        return None;
    }
    Some((message(msg).ok()?, uid.to_string()))
}

/// A command's arguments: how many there are, and the first few. No
/// command takes more than two, so the rest are only counted.
struct Args<'a> {
    first: [&'a str; 3],
    count: usize,
}

/// Splits an argument at single spaces, without keeping more than three
/// pieces, however many spaces it holds.
fn split_args(arg: Option<&str>) -> Result<Args<'_>, Error> {
    let mut out = Args {
        first: [""; 3],
        count: 0,
    };
    for piece in arg.into_iter().flat_map(|a| a.split(' ')) {
        if piece.is_empty() {
            return Err(Error::ArgumentSpacing);
        }
        if let Some(slot) = out.first.get_mut(out.count) {
            *slot = piece;
        }
        out.count = out.count.saturating_add(1);
    }
    Ok(out)
}

/// Exactly `N` arguments.
fn exact<const N: usize>(args: Args<'_>) -> Result<[&str; N], Error> {
    match args.count.cmp(&N) {
        std::cmp::Ordering::Less => Err(Error::MissingArgument),
        std::cmp::Ordering::Greater => Err(Error::ExtraArgument),
        std::cmp::Ordering::Equal => args
            .first
            .get(..N)
            .and_then(|a| a.try_into().ok())
            .ok_or(Error::MissingArgument),
    }
}

/// No arguments or one.
fn optional(args: Args<'_>) -> Result<Option<&str>, Error> {
    match args.count {
        0 => Ok(None),
        1 => Ok(Some(args.first[0])),
        _ => Err(Error::ExtraArgument),
    }
}

/// A message number: decimal, 1 or more.
fn message(s: &str) -> Result<NonZeroU32, Error> {
    decimal(s)
        .and_then(|n| u32::try_from(n).ok())
        .and_then(NonZeroU32::new)
        .ok_or(Error::BadNumber)
}

/// Decimal digits only, no sign, fitting in a `u64`. Leading zeros are
/// allowed, however many there are.
fn decimal(s: &str) -> Option<u64> {
    ascii::decimal(s.as_bytes(), usize::MAX, u64::MAX)
}

/// The decimal digits `s` starts with, one or more, read as by `decimal`.
/// What follows them is ignored.
fn leading_decimal(s: &str) -> Option<u64> {
    let digits = s.bytes().take_while(u8::is_ascii_digit).count();
    decimal(s.get(..digits)?)
}

fn parse_digest(s: &str) -> Result<[u8; 16], Error> {
    let b = s.as_bytes();
    if b.len() != 32 {
        return Err(Error::BadDigest);
    }
    let mut out = [0u8; 16];
    for (o, pair) in out.iter_mut().zip(b.as_chunks::<2>().0) {
        let hi = hex(pair[0]).ok_or(Error::BadDigest)?;
        let lo = hex(pair[1]).ok_or(Error::BadDigest)?;
        *o = hi << 4 | lo;
    }
    Ok(out)
}

/// Splits a response code off the start of status text: the code without
/// its brackets, and the text after it with one space taken off. It gives
/// `None` if the text does not start with a code. The status line holds
/// the code to [`MAX_CODE`] bytes.
fn split_code(rest: &[u8]) -> Option<(&[u8], &[u8])> {
    let after = rest.strip_prefix(b"[")?;
    let end = after.iter().position(|&c| c == b']')?;
    let (inner, tail) = (after.get(..end)?, after.get(end + 1..)?);
    if !inner
        .split(|&c| c == b'/')
        .all(|l| !l.is_empty() && l.iter().all(|&c| rchar(c)))
    {
        return None;
    }
    Some((inner, tail.strip_prefix(b" ").unwrap_or(tail)))
}

/// Whether a byte may be in one level of a response code (RFC 2449,
/// section 9): printable ASCII other than `/` and `]`.
fn rchar(c: u8) -> bool {
    (0x21..=0x7f).contains(&c) && c != b'/' && c != b']'
}

/// A body's lines: split at LF, with the CR before each LF dropped. A last
/// line with no LF counts as a line, and loses a CR at its end too.
/// This only inspects content for [`Reply::lines`]; it does not write it.
fn body_lines(body: &[u8]) -> impl Iterator<Item = &[u8]> {
    let body = (!body.is_empty()).then(|| body.strip_suffix(b"\n").unwrap_or(body));
    body.into_iter()
        .flat_map(|b| b.split(|&c| c == b'\n'))
        .map(|l| l.strip_suffix(b"\r").unwrap_or(l))
}

/// Maximum queued reply expectations in [`Outputs`]. This is a local limit.
pub const MAX_EXPECTATIONS: usize = 1024;
/// Maximum retained reply bytes and expectation entries in [`Outputs`].
pub const MAX_REPLY_HELD: usize = MAX_BODY + MAX_REPLY_LINE + MAX_EXPECTATIONS;

/// Why [`Inputs`] or [`Outputs`] cannot continue. It ends the stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrameError {
    /// A line exceeded its limit or ended before CRLF.
    Line(codec::LineError),
    /// The body exceeded [`MAX_BODY`].
    BodyTooLong,
    /// Storage for a bounded body could not be allocated.
    Allocation,
    /// EOF interrupted a multiline response.
    Incomplete,
    /// Input arrived without a queued reply expectation.
    MissingExpectation,
    /// The expectation queue reached [`MAX_EXPECTATIONS`].
    ExpectationsFull,
    /// A malformed status line made a multiline reply's boundary uncertain.
    BadStatus,
    /// A raw line was requested while a line or body was in progress.
    State,
}

impl core::fmt::Display for FrameError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Line(_) => f.write_str("POP3 line framing failed"),
            Self::BodyTooLong => f.write_str("POP3 body exceeds its limit"),
            Self::Allocation => f.write_str("POP3 body allocation failed"),
            Self::Incomplete => f.write_str("incomplete POP3 body"),
            Self::MissingExpectation => f.write_str("POP3 reply needs an expectation"),
            Self::ExpectationsFull => f.write_str("POP3 expectation queue is full"),
            Self::BadStatus => Error::BadStatus.fmt(f),
            Self::State => f.write_str("POP3 raw line requires a line boundary"),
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

impl Command {
    fn validate(&self) -> Result<(), Error> {
        let size = self.keyword.len().checked_add(
            self.argument
                .as_ref()
                .map_or(0, |a| a.len().saturating_add(1)),
        );
        if size.is_none_or(|n| n > MAX_COMMAND_LINE - 2)
            || !(MIN_KEYWORD..=MAX_KEYWORD).contains(&self.keyword.len())
            || !self
                .keyword
                .bytes()
                .all(|b| b.is_ascii_graphic() && !b.is_ascii_lowercase())
            || self
                .argument
                .as_ref()
                .is_some_and(|a| a.is_empty() || a.chars().any(char::is_control))
        {
            return Err(Error::Unwritable);
        }
        Ok(())
    }
}

impl Wire for Command {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one command with CRLF. Refuses trailing bytes,
    /// controls, invalid UTF-8, invalid keywords, and oversized lines.
    /// Keywords become uppercase; empty arguments become `None`.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let mut lines = codec::Lines::new(MAX_COMMAND_LINE - 2, codec::Ending::Crlf);
        match pop_line(&mut lines, bytes, true, false).map_err(Error::Framing)? {
            codec::Step::Item(line, used) if used == bytes.len() => {
                let line = line.map_err(|_| Error::BadCharacter)?;
                Command::parse_line(&line)
            }
            codec::Step::Item(_, _) => Err(Error::Trailing),
            _ => Err(Error::Incomplete),
        }
    }

    /// Appends one command with CRLF. Refuses invalid or lowercase
    /// keywords, empty arguments, control characters, and oversized lines.
    /// Errors leave `out` unchanged.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        self.validate()?;
        let size = self
            .keyword
            .len()
            .checked_add(self.argument.as_ref().map_or(0, String::len))
            .and_then(|n| n.checked_add(usize::from(self.argument.is_some())))
            .and_then(|n| n.checked_add(2))
            .ok_or(Error::Unwritable)?;
        out.try_reserve(size).map_err(|_| Error::Unwritable)?;
        out.extend_from_slice(self.keyword.as_bytes());
        if let Some(arg) = &self.argument {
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

    /// Reads exactly one status line, or a status and a dot-terminated body.
    /// Refuses trailing bytes, invalid status text, missing CRLF, embedded
    /// CR in bodies, and line or body overflow. Bracketed text is a code
    /// only when it fits RFC 2449's grammar. Text may follow `]` directly
    /// or after one space; other bracketed text stays plain text.
    ///
    /// The supplied slice defines the whole value. Bytes after its status
    /// line must form its body. Stream callers must use [`Outputs::expect`]
    /// because a stream has no such enclosing boundary.
    fn parse(mut bytes: &[u8]) -> Result<Self, Error> {
        let body = bytes
            .iter()
            .take(MAX_REPLY_LINE)
            .position(|&b| b == b'\n')
            .is_some_and(|n| n.saturating_add(1) < bytes.len());
        let mut replies = Outputs::new();
        replies.expect(body).map_err(Error::Framing)?;
        loop {
            match replies.decode(bytes, true).map_err(|e| match e {
                FrameError::BadStatus => Error::BadStatus,
                e => Error::Framing(e),
            })? {
                codec::Step::Item(reply, used) => {
                    let Output::Reply(reply) = reply? else {
                        return Err(Error::Incomplete);
                    };
                    if used != bytes.len() {
                        return Err(Error::Trailing);
                    }
                    return Ok(reply);
                }
                codec::Step::Skip(used) => bytes = bytes.get(used..).ok_or(Error::Incomplete)?,
                _ => return Err(Error::Incomplete),
            }
        }
    }

    /// Appends the status and dot-stuffed body. Refuses invalid codes,
    /// ambiguous text, NUL or CR/LF in status text, and bodies on `-ERR`.
    /// Body lines must already end in CRLF without embedded CR. Line and
    /// body limits apply. Errors leave `out` unchanged.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let status = if self.ok {
            b"+OK".as_slice()
        } else {
            b"-ERR".as_slice()
        };
        if self.text.len() > MAX_REPLY_LINE - 2
            || self.text.bytes().any(|b| matches!(b, 0 | b'\r' | b'\n'))
            || (!self.ok && self.body.is_some())
            || self.body.as_ref().is_some_and(|b| b.len() > MAX_BODY)
        {
            return Err(Error::Unwritable);
        }
        let mut size = status.len();
        let mut space = !self.text.is_empty();
        if let Some(code) = &self.code {
            if code.len() > MAX_CODE
                || !code
                    .split('/')
                    .all(|s| !s.is_empty() && s.bytes().all(rchar))
            {
                return Err(Error::Unwritable);
            }
            size = size.checked_add(code.len() + 3).ok_or(Error::Unwritable)?;
            let room = (MAX_REPLY_LINE - 2)
                .checked_sub(size)
                .ok_or(Error::Unwritable)?;
            if self.text.len() == room && !self.text.starts_with(' ') {
                space = false;
            }
        } else if split_code(self.text.as_bytes()).is_some() {
            return Err(Error::Unwritable);
        }
        size = size
            .checked_add(self.text.len() + usize::from(space) + 2)
            .filter(|&n| n <= MAX_REPLY_LINE)
            .ok_or(Error::Unwritable)?;
        if let Some(body) = &self.body {
            let body_size = codec::dot_body::encoded_len(body, MAX_BODY, |content, stuffed| {
                !content.contains(&b'\r') && stuffed <= MAX_DATA_LINE
            })
            .ok_or(Error::Unwritable)?;
            size = size.checked_add(body_size).ok_or(Error::Unwritable)?;
        }
        out.try_reserve(size).map_err(|_| Error::Unwritable)?;
        out.extend_from_slice(status);
        if let Some(code) = &self.code {
            out.extend_from_slice(b" [");
            out.extend_from_slice(code.as_bytes());
            out.push(b']');
        }
        if space {
            out.push(b' ');
        }
        out.extend_from_slice(self.text.as_bytes());
        out.extend_from_slice(b"\r\n");
        if let Some(body) = &self.body {
            codec::dot_body::write(body, out);
        }
        Ok(())
    }
}

impl Wire for Request {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a command and its arguments. Refuses invalid command framing,
    /// spacing, counts, message numbers, and APOP digests.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        Self::from_command(&Command::parse(bytes)?)
    }

    /// Appends one request. Refuses invalid or oversized credentials and
    /// `Other` values that change when parsed. Errors leave `out` unchanged.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        self.to_command()?.write(out)
    }
}

/// One LIST entry, without a line ending.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScanListing {
    /// The nonzero message number.
    pub message: NonZeroU32,
    /// Message size in octets.
    pub octets: u64,
}

impl Wire for ScanListing {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads `msg octets`. Refuses missing or overflowing numbers, a zero
    /// message number, CR/LF, and lines over [`MAX_DATA_LINE`] minus CRLF.
    /// Text after the size's digits is ignored, as RFC 1939 permits.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() > MAX_DATA_LINE - 2 || bytes.iter().any(|b| matches!(b, b'\r' | b'\n')) {
            return Err(Error::Listing);
        }
        let (message, octets) = parse_scan_listing(bytes).ok_or(Error::Listing)?;
        Ok(Self { message, octets })
    }

    /// Appends decimal numbers separated by a space. Refuses allocation
    /// failure and leaves `out` unchanged. Every value fits the line limit.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let line = format!("{} {}", self.message, self.octets);
        out.try_reserve(line.len()).map_err(|_| Error::Unwritable)?;
        out.extend_from_slice(line.as_bytes());
        Ok(())
    }
}

/// One UIDL entry, without a line ending.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UniqueIdListing {
    /// The nonzero message number.
    pub message: NonZeroU32,
    /// One to [`MAX_UID`] printable ASCII bytes other than space.
    pub id: String,
}

impl Wire for UniqueIdListing {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads `msg uid`. Refuses zero or overflowing message numbers,
    /// empty or oversized IDs, spaces in IDs, and non-printable ASCII.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() > MAX_DATA_LINE - 2 {
            return Err(Error::Listing);
        }
        let (message, id) = parse_unique_id_listing(bytes).ok_or(Error::Listing)?;
        Ok(Self { message, id })
    }

    /// Appends a message number and ID. Refuses empty or oversized IDs,
    /// spaces, and non-printable ASCII. Errors leave `out` unchanged.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.id.is_empty()
            || self.id.len() > MAX_UID
            || !self.id.bytes().all(|b| b.is_ascii_graphic())
        {
            return Err(Error::Unwritable);
        }
        let message = self.message.to_string();
        let size = message
            .len()
            .checked_add(1)
            .and_then(|n| n.checked_add(self.id.len()))
            .ok_or(Error::Unwritable)?;
        out.try_reserve(size).map_err(|_| Error::Unwritable)?;
        out.extend_from_slice(message.as_bytes());
        out.push(b' ');
        out.extend_from_slice(self.id.as_bytes());
        Ok(())
    }
}

fn pop_line(
    lines: &mut codec::Lines,
    input: &[u8],
    eof: bool,
    recover_long: bool,
) -> Result<codec::Step<Result<Vec<u8>, codec::LineError>>, FrameError> {
    let step = match lines.decode(input, eof) {
        Ok(step) => step,
        Err(never) => match never {},
    };
    match step {
        codec::Step::Item(Err(e @ codec::LineError::Unterminated), _) => Err(FrameError::Line(e)),
        codec::Step::Item(Err(e @ codec::LineError::TooLong { .. }), _) if !recover_long => {
            Err(FrameError::Line(e))
        }
        step => Ok(step),
    }
}

/// One client command or raw AUTH answer from [`Inputs`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Input {
    /// A parsed command.
    Command(Command),
    /// A raw line without CRLF, selected by [`Inputs::expect_line`].
    Line(Vec<u8>),
}

/// One server reply or raw AUTH challenge from [`Outputs`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Output {
    /// A complete reply, including its body when expected.
    Reply(Reply),
    /// An AUTH challenge without CRLF, selected by [`Outputs::expect_line`].
    Line(Vec<u8>),
}

/// Reads POP3 commands over CRLF lines bounded by [`MAX_COMMAND_LINE`].
///
/// This retains RFC 2449's command limit, which extends RFC 1939.
/// Syntax errors, bare LF, and overlong lines are error items; the decoder
/// skips the rest of an overlong line through LF, then reads the next line.
/// Every line error except [`codec::LineError::TooLong`] maps to
/// [`Error::BadCharacter`]: a missing CR is invalid command framing,
/// while unterminated lines end the stream through [`FrameError::Line`]
/// before this item mapping.
/// An overlong line cut off at EOF is skipped after its error item, then
/// ends cleanly. No input is retained.
/// Call [`expect_line`](Self::expect_line) between items for one raw AUTH
/// answer, bounded by [`MAX_AUTH_LINE`] bytes excluding CRLF. Input capacity
/// is always `MAX_AUTH_LINE + 2`, so mode changes fit the same buffer.
pub struct Inputs {
    lines: codec::Lines,
    raw_line: bool,
    partial: bool,
    skipping: bool,
}

impl Default for Inputs {
    fn default() -> Self {
        Self::new()
    }
}

impl Inputs {
    /// Creates a decoder with no pending command.
    pub fn new() -> Self {
        Self {
            lines: codec::Lines::new(MAX_COMMAND_LINE - 2, codec::Ending::Crlf),
            raw_line: false,
            partial: false,
            skipping: false,
        }
    }

    /// Selects one raw AUTH answer or cancellation line, without parsing it.
    /// Call between items. Refuses a partial line, a line still being skipped,
    /// or an already selected raw line, without changing the mode.
    pub fn expect_line(&mut self) -> Result<(), FrameError> {
        if self.partial || self.skipping || self.raw_line {
            return Err(FrameError::State);
        }
        self.raw_line = true;
        self.lines = codec::Lines::new(MAX_AUTH_LINE, codec::Ending::Crlf);
        Ok(())
    }
}

impl Decode for Inputs {
    type Item = Result<Input, Error>;
    type Error = FrameError;
    const NAME: &'static str = "POP3 commands";

    fn capacity(&self) -> usize {
        MAX_AUTH_LINE + 2
    }

    fn decode(&mut self, input: &[u8], eof: bool) -> Result<codec::Step<Self::Item>, FrameError> {
        Ok(match pop_line(&mut self.lines, input, eof, true)? {
            codec::Step::Item(line, used) => {
                self.partial = false;
                self.skipping = matches!(line, Err(codec::LineError::TooLong { .. }))
                    && input.get(used.saturating_sub(1)) != Some(&b'\n');
                let raw = core::mem::take(&mut self.raw_line);
                if !self.skipping {
                    self.lines = codec::Lines::new(MAX_COMMAND_LINE - 2, codec::Ending::Crlf);
                }
                codec::Step::Item(
                    line.map_err(|e| match e {
                        codec::LineError::TooLong { .. } => Error::LineTooLong,
                        _ => Error::BadCharacter,
                    })
                    .and_then(|b| {
                        if raw {
                            Ok(Input::Line(b))
                        } else {
                            Command::parse_line(&b).map(Input::Command)
                        }
                    }),
                    used,
                )
            }
            codec::Step::Skip(used) => {
                self.skipping = input.get(used.saturating_sub(1)) != Some(&b'\n');
                if !self.skipping {
                    self.lines = codec::Lines::new(MAX_COMMAND_LINE - 2, codec::Ending::Crlf);
                }
                codec::Step::Skip(used)
            }
            codec::Step::Need => {
                self.partial = !input.is_empty();
                codec::Step::Need
            }
            codec::Step::End => codec::Step::End,
        })
    }
}

/// Reads POP3 replies using the world's bounded expectation queue.
///
/// Call [`expect`](Self::expect) for each reply, including `expect(false)`
/// for the greeting. A `-ERR` consumes an expectation without reading a body.
/// An empty queue never implies a reply mode. Queue changes happen between
/// items. The active response keeps the expectation consumed at its status.
/// During AUTH, call [`expect_line`](Self::expect_line) between items,
/// before each line that may be a challenge. The next line is read in one of
/// two ways, then the decoder returns to status mode. A challenge (`+`
/// alone, or `+ ` and data, RFC 5034 section 4) is [`Output::Line`] and
/// consumes no expectation; the queued one remains for AUTH's final reply.
/// Any other line is that final `+OK` or `-ERR`, read as a status line: it
/// consumes the expectation and gives [`Output::Reply`], or the error item
/// or stream error a bad status line gives. A server may refuse AUTH with
/// no challenge at all, so the client cannot know which comes. Challenges
/// use [`MAX_AUTH_LINE`] excluding CRLF; a status line still uses
/// [`MAX_REPLY_LINE`]. Input capacity is always `MAX_AUTH_LINE + 2`.
///
/// CRLF is required. Status lines use RFC 1939's [`MAX_REPLY_LINE`]. Body
/// lines use the local [`MAX_DATA_LINE`], including stuffing and CRLF;
/// RFC 1939 supplies no body-line maximum. Dot-stuffing is removed and
/// [`MAX_BODY`] bounds the assembled body. Scanning is linear.
/// A malformed status line is an error item for a single-line expectation,
/// and ends the stream for a multiline expectation. A bad body line rejects
/// its whole reply at the terminator with [`Error::BadBodyLine`].
/// This covers bare LF and embedded CR. A bare LF after an AUTH challenge
/// yields [`Error::BadStatus`] and leaves the queued expectation for the
/// final reply. Line overflow, unterminated lines, and incomplete bodies
/// end the stream. Retained state is bounded by [`MAX_REPLY_HELD`].
///
/// ```
/// use fictionet::stdlib::{codec::Stream, protocols::pop3::{Outputs, Output}};
/// let mut replies = Stream::new(Outputs::new());
/// replies.decoder().expect(true).unwrap();
/// let bytes = b"+OK message\r\n..x\r\n.\r\n";
/// assert_eq!(replies.push(bytes), bytes.len());
/// let Output::Reply(reply) = replies.next().unwrap().unwrap().unwrap() else { panic!() };
/// assert_eq!(reply.body, Some(b".x\r\n".to_vec()));
/// ```
pub struct Outputs {
    lines: codec::Lines,
    expected: VecDeque<bool>,
    raw_line: bool,
    partial: bool,
    pending: Option<Reply>,
    body: codec::dot_body::Accumulator<Error>,
}

impl Default for Outputs {
    fn default() -> Self {
        Self::new()
    }
}

impl Outputs {
    /// Creates a decoder with an empty expectation queue.
    pub fn new() -> Self {
        Self {
            lines: codec::Lines::new(MAX_REPLY_LINE - 2, codec::Ending::Crlf),
            expected: VecDeque::new(),
            raw_line: false,
            partial: false,
            pending: None,
            body: codec::dot_body::Accumulator::new(MAX_BODY),
        }
    }

    /// Queues whether a successful reply has a body. Refuses a full queue
    /// without changing it. Call between items as each command is sent.
    pub fn expect(&mut self, multi_line: bool) -> Result<(), FrameError> {
        if self.expected.len() >= MAX_EXPECTATIONS {
            return Err(FrameError::ExpectationsFull);
        }
        self.expected.push_back(multi_line);
        Ok(())
    }

    /// Selects one raw AUTH challenge line without consuming a reply expectation.
    /// Call between items, before a line that may be a challenge. If the line
    /// is AUTH's final `+OK` or `-ERR` instead, it is read as a reply and
    /// consumes the expectation. Refuses an active body, a partial line, or
    /// an already selected raw line without changing state.
    pub fn expect_line(&mut self) -> Result<(), FrameError> {
        if self.pending.is_some() || self.partial || self.raw_line {
            return Err(FrameError::State);
        }
        self.raw_line = true;
        self.lines = codec::Lines::new(MAX_AUTH_LINE, codec::Ending::Crlf);
        Ok(())
    }

    /// Number of queued expectations, excluding the active body.
    pub fn expected(&self) -> usize {
        self.expected.len()
    }
}

impl Decode for Outputs {
    type Item = Result<Output, Error>;
    type Error = FrameError;
    const NAME: &'static str = "POP3 replies";

    fn capacity(&self) -> usize {
        MAX_AUTH_LINE + 2
    }

    fn held(&self) -> usize {
        self.expected
            .len()
            .saturating_add(self.pending.as_ref().map_or(0, |r| {
                r.text
                    .len()
                    .saturating_add(r.code.as_ref().map_or(0, String::len))
            }))
            .saturating_add(self.body.held())
    }

    fn decode(&mut self, input: &[u8], eof: bool) -> Result<codec::Step<Self::Item>, FrameError> {
        if !self.raw_line && self.pending.is_none() && self.expected.is_empty() && !input.is_empty()
        {
            return Err(FrameError::MissingExpectation);
        }
        let (line, used) = match pop_line(&mut self.lines, input, eof, false)? {
            codec::Step::Item(line, used) => (line, used),
            codec::Step::Need if eof && self.pending.is_some() => {
                return Err(FrameError::Incomplete);
            }
            codec::Step::Need => {
                self.partial = !input.is_empty();
                return Ok(codec::Step::Need);
            }
            codec::Step::Skip(used) => return Ok(codec::Step::Skip(used)),
            codec::Step::End => return Ok(codec::Step::End),
        };
        self.partial = false;
        if core::mem::take(&mut self.raw_line) {
            self.lines = codec::Lines::new(MAX_REPLY_LINE - 2, codec::Ending::Crlf);
            // The line as sent, without its LF or CRLF. A challenge is `+`
            // alone or `+ ` and data (RFC 5034, section 4). Anything else is
            // the final status line and takes AUTH's expectation.
            let sent = input.get(..used).unwrap_or_default();
            let sent = sent.strip_suffix(b"\n").unwrap_or(sent);
            let sent = sent.strip_suffix(b"\r").unwrap_or(sent);
            if sent == b"+" || sent.starts_with(b"+ ") {
                return Ok(codec::Step::Item(
                    line.map(Output::Line).map_err(|_| Error::BadStatus),
                    used,
                ));
            }
            // A status line is held to its own limit, as in status mode.
            if sent.len() > MAX_REPLY_LINE - 2 {
                return Err(FrameError::Line(codec::LineError::TooLong {
                    max: MAX_REPLY_LINE - 2,
                }));
            }
        }
        if self.pending.is_none() {
            let multi = self
                .expected
                .pop_front()
                .ok_or(FrameError::MissingExpectation)?;
            let reply = line.map_err(|_| Error::BadStatus).and_then(|b| {
                if b.iter().any(|b| matches!(b, 0 | b'\r')) || core::str::from_utf8(&b).is_err() {
                    return Err(Error::BadStatus);
                }
                Reply::parse_line(&b)
            });
            match reply {
                Ok(reply) if reply.ok && multi => {
                    self.pending = Some(reply);
                    self.lines = codec::Lines::new(MAX_DATA_LINE - 2, codec::Ending::Crlf);
                    return Ok(codec::Step::Skip(used));
                }
                Err(_) if multi => return Err(FrameError::BadStatus),
                reply => {
                    return Ok(codec::Step::Item(reply.map(Output::Reply), used));
                }
            }
        }
        let step = self.body.push(
            line.as_deref().map_err(|_| Error::BadBodyLine),
            used,
            |content| Ok(content.contains(&b'\r').then_some(Error::BadBodyLine)),
            |error| match error {
                codec::ReserveError::TooLong { .. } => FrameError::BodyTooLong,
                codec::ReserveError::Allocation => FrameError::Allocation,
            },
        )?;
        if let codec::Step::Item(body, used) = step {
            let reply = self.pending.take().ok_or(Error::BadStatus);
            self.lines = codec::Lines::new(MAX_REPLY_LINE - 2, codec::Ending::Crlf);
            return Ok(codec::Step::Item(
                body.and_then(|body| reply.map(|reply| Output::Reply(reply.with_body(body)))),
                used,
            ));
        }
        Ok(codec::Step::Skip(used))
    }
}

