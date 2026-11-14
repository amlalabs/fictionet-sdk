//! IMAP: reading and writing commands and responses, with no I/O.
//!
//! `Command` and `Response` implement `Wire`. `Inputs` and `Responses` decode
//! commands, literals, and replies. Their framing modes do not implement an
//! authenticated mailbox session, a server layer, storage, or TLS.
//!
//! IMAP is how mail clients read mail kept on a server, usually over TCP
//! port 143. A client sends commands. Each is a line that starts with a
//! tag the client picks, then a command name and its arguments. The
//! server sends untagged responses, lines that start with `*`, which carry
//! data and news. It ends each command with a tagged response: the same
//! tag, then `OK`, `NO` or `BAD`. This module follows RFC 3501 (IMAP4rev1)
//! and RFC 9051 (IMAP4rev2), with the non-synchronizing literals of RFC
//! 7888 and the binary literals of RFC 3516.
//!
//! An argument is an atom (`INBOX`, `1:*`, `\Seen`, `BODY[HEADER]`), a
//! quoted string (`"Sent Items"`), a parenthesized list, or a literal. A
//! literal is `{n}` at the end of a line, then exactly n bytes, and the
//! line goes on after them. For a synchronizing literal, `{n}`, the client
//! waits for a continuation request (a line that starts with `+`) before
//! it sends the bytes. For a non-synchronizing one, `{n+}`, it does not
//! wait. A binary literal, `~{n}`, may also hold NUL bytes.
//!
//! A mailbox is a [layer](fictionet::stdlib::layer) over a byte stream that
//! reads it with a [`Stream`](fictionet::stdlib::codec::Stream) of [`Inputs`];
//! between items it calls `stream.decoder().refuse_literal()` to refuse a
//! pending literal or `stream.decoder().expect_line()` for AUTHENTICATE and
//! IDLE. Each item is a [`Command`], a literal continuation, or a syntax error.
//! Send a [`Response`] for each command. Clients read
//! [`Stream<Responses>`](fictionet::stdlib::codec::Stream). Mailboxes,
//! messages, and command execution belong to world code.
//!
//! Readers require CRLF and bound lines, literals, messages, and nesting.
//! Syntax errors at known boundaries allow the next command. An oversized
//! synchronizing literal can be refused while the client waits; other
//! overflows end the stream. Commands apply RFC 9051's non-synchronizing
//! literal limit. Server responses cannot use non-synchronizing literals.
//! Select raw AUTHENTICATE answers or IDLE `DONE` with
//! [`Inputs::expect_line`] between items.
//!
//! Status writers always put a space after the status word, even when
//! the text is empty. Readers accept an omitted space only if adding it
//! still fits [`MAX_TEXT`]; otherwise they return [`Error::TooLong`].
//! Writers refuse oversized responses without changing the output.
//!
//! ```
//! use fictionet::stdlib::{codec::{Stream, Wire}, protocols::imap::{Inputs, Input, Response, Status}};
//!
//! let mut stream = Stream::new(Inputs::new());
//! let line = b"a1 LOGIN alice {6}\r\n";
//! assert_eq!(stream.push(line), line.len());
//! assert!(matches!(stream.next(), Some(Ok(Ok(Input::Continue { size: 6, .. })))));
//! assert_eq!(Response::continue_req("Ready").to_bytes().unwrap(), b"+ Ready\r\n");
//! assert_eq!(stream.push(b"secret\r\n"), 8);
//! let Some(Ok(Ok(Input::Command(command)))) = stream.next() else { panic!() };
//! assert_eq!(command.tag, "a1");
//! assert!(command.is("login"));
//! assert_eq!(command.args[1].as_bytes(), Some(&b"secret"[..]));
//! assert_eq!(Response::tagged("a1", Status::Ok, "LOGIN completed").to_bytes().unwrap(),
//!            b"a1 OK LOGIN completed\r\n");
//! ```

extern crate alloc;

use self::alloc::{string::String, sync::Arc, vec::Vec};
use fictionet::stdlib::codec::Side;
use fictionet::stdlib::codec::{self, Decode, Wire};

/// The TCP port IMAP servers listen on.
pub const PORT: u16 = 143;
/// The most bytes a command or response may hold outside its literals:
/// every line, with its line ending, and every literal's `{n}`.
pub const MAX_TEXT: usize = 64 * 1024;
/// The longest literal a reader takes.
pub const MAX_LITERAL: usize = 1024 * 1024;
/// The most bytes one command or response may hold, literals included.
pub const MAX_MESSAGE: usize = 4 * 1024 * 1024;
/// The longest quoted string a reader takes, counted after escapes are
/// undone. Longer strings must use [`Value::Literal`] or [`Value::Binary`].
pub const MAX_QUOTED: usize = 8 * 1024;
/// How deeply parenthesized lists may nest.
pub const MAX_DEPTH: usize = 32;

/// One argument of a command or one item of a data response.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    /// A bare word, such as `INBOX`, `NIL`, `42`, `1:*`, `\Seen` or
    /// `BODY[HEADER.FIELDS (FROM)]`. The section in square brackets after
    /// `BODY`, `BODY.PEEK`, `BINARY`, `BINARY.PEEK` or `BINARY.SIZE` may
    /// hold spaces, parentheses and quoted strings; a reader writes a
    /// literal there, such as a header name sent as `{4}`, as a quoted
    /// string. Anywhere else `[` is an ordinary character, as in `foo[`.
    /// The writer refuses strings that cannot remain atoms.
    Atom(String),
    /// A UTF-8 string in double quotes, with escapes undone. NUL, CR,
    /// LF, invalid UTF-8, and lengths over [`MAX_QUOTED`] are refused.
    Quoted(Vec<u8>),
    /// A string sent as a literal. NUL and lengths over [`MAX_LITERAL`]
    /// are refused. Non-synchronizing commands also obey [`MAX_NON_SYNC`].
    Literal {
        /// The literal's bytes.
        data: Vec<u8>,
        /// Whether it was `{n+}`, which the client sends without waiting.
        /// Servers always write `{n}`, so this is false in responses.
        non_sync: bool,
    },
    /// A binary literal, `~{n}` (RFC 3516 and RFC 9051 `literal8`), as
    /// in APPEND and in a FETCH `BINARY[...]` response. It may hold any
    /// bytes, NUL included, up to [`MAX_LITERAL`].
    Binary {
        /// The literal's bytes.
        data: Vec<u8>,
        /// Whether it was `~{n+}`, which the client sends without
        /// waiting. This must be false in responses.
        non_sync: bool,
    },
    /// A parenthesized list. Nesting beyond [`MAX_DEPTH`] is refused.
    ///
    /// In a response, the lists at the start of a list are written next
    /// to each other with no space, as IMAP wants for the body parts of a
    /// multipart BODYSTRUCTURE, `((...)(...) "MIXED")`, and for the
    /// addresses in an ENVELOPE, `((...)(...))`. Every other item is set
    /// off by a space. A response reader takes lists with or without a
    /// space between them.
    List(Vec<Value>),
}

impl Value {
    /// An atom.
    pub fn atom(s: &str) -> Value {
        Value::Atom(s.to_string())
    }

    /// A quoted string when the bytes are UTF-8 without NUL, CR, or LF and
    /// fit [`MAX_QUOTED`]. Otherwise, a synchronizing [`Value::Literal`].
    /// The writer still refuses NUL and lengths over [`MAX_LITERAL`].
    /// Use [`Value::Binary`] for bytes that include NUL.
    pub fn string(b: &[u8]) -> Value {
        if b.len() <= MAX_QUOTED && text_str(b).is_ok() {
            Value::Quoted(b.to_vec())
        } else {
            Value::Literal {
                data: b.to_vec(),
                non_sync: false,
            }
        }
    }

    /// A number, as an atom.
    pub fn number(n: u64) -> Value {
        Value::Atom(n.to_string())
    }

    /// `NIL`, the empty value.
    pub fn nil() -> Value {
        Value::atom("NIL")
    }

    /// The bytes of an atom, quoted string or literal of either kind. Check
    /// [`Value::is_nil`] first where `NIL` may come.
    pub fn as_bytes(&self) -> Option<&[u8]> {
        match self {
            Value::Atom(a) => Some(a.as_bytes()),
            Value::Quoted(b) | Value::Literal { data: b, .. } | Value::Binary { data: b, .. } => {
                Some(b)
            }
            Value::List(_) => None,
        }
    }

    /// The bytes of [`Value::as_bytes`], if they are UTF-8.
    pub fn as_str(&self) -> Option<&str> {
        std::str::from_utf8(self.as_bytes()?).ok()
    }

    /// The number an atom of digits holds, if it fits in a `u64`.
    pub fn as_number(&self) -> Option<u64> {
        let Value::Atom(a) = self else { return None };
        if a.is_empty() || !a.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        a.parse().ok()
    }

    /// The items of a list.
    pub fn as_list(&self) -> Option<&[Value]> {
        match self {
            Value::List(items) => Some(items),
            _ => None,
        }
    }

    /// Whether this is the atom `NIL`, in any case.
    pub fn is_nil(&self) -> bool {
        matches!(self, Value::Atom(a) if a.eq_ignore_ascii_case("NIL"))
    }
}

/// A command from a client: `tag SP name *(SP argument) CRLF`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Command {
    /// The client's tag, which the tagged response repeats.
    pub tag: String,
    /// The command name, in upper case, such as `LOGIN` or `UID`.
    pub name: String,
    /// The arguments, in order. For `UID FETCH`, the first is `FETCH`.
    pub args: Vec<Value>,
}

impl Command {
    /// A command with `tag`, `name` and `args`.
    pub fn new(tag: &str, name: &str, args: Vec<Value>) -> Command {
        Command {
            tag: tag.to_string(),
            name: name.to_ascii_uppercase(),
            args,
        }
    }

    /// Whether the command's name is `name`, in any case.
    pub fn is(&self, name: &str) -> bool {
        self.name.eq_ignore_ascii_case(name)
    }

    fn parse_message(b: &[u8]) -> Result<Command, Error> {
        let tag = tag_of(b);
        if b.len() > MAX_MESSAGE {
            return Err(Error::TooLong);
        }
        let syntax = |reason| Error::Syntax {
            tag: tag.clone(),
            reason,
        };
        let mut c = Cursor { b, i: 0, lits: 0 };
        let t = c.take_while(tag_char);
        if t.is_empty() {
            return Err(syntax("a command starts with a tag"));
        }
        let tag_s = ascii(t);
        if c.peek() != Some(b' ') {
            return Err(syntax("a space must follow the tag"));
        }
        c.i += 1;
        let name = c.take_while(atom_char);
        if name.is_empty() {
            return Err(syntax("a command name must follow the tag"));
        }
        let name = ascii(name).to_ascii_uppercase();
        let args = parse_values(&mut c, true).map_err(|e| e.into_error(tag.clone()))?;
        if b.len().saturating_sub(c.lits) > MAX_TEXT {
            return Err(Error::TooLong);
        }
        Ok(Command {
            tag: tag_s,
            name,
            args,
        })
    }

    /// Finds continuation boundaries in one complete encoded command.
    /// Each offset is just after a synchronizing literal's marker and CRLF.
    /// Send bytes up to each offset, then wait for the peer's continuation.
    /// Refuses any input rejected by this command's exact parser.
    pub fn continuation_offsets(bytes: &[u8]) -> Result<Vec<usize>, Error> {
        Self::parse(bytes)?;
        let mut commands = Inputs::new();
        let mut offsets = Vec::new();
        let mut at = 0usize;
        loop {
            match commands
                .decode(bytes.get(at..).ok_or(Error::Incomplete)?, true)
                .map_err(Error::Framing)?
            {
                codec::Step::Item(Ok(Input::Continue { .. }), used) => {
                    at = at.checked_add(used).ok_or(Error::Incomplete)?;
                    offsets.push(at);
                }
                codec::Step::Skip(used) => at = at.checked_add(used).ok_or(Error::Incomplete)?,
                codec::Step::Item(Ok(Input::Command(_)), _) => return Ok(offsets),
                codec::Step::Item(Err(e), _) => return Err(e),
                _ => return Err(Error::Incomplete),
            }
        }
    }
}

/// The state a status response reports.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    /// The command worked, or (untagged) a note.
    Ok,
    /// The command failed.
    No,
    /// The command was not understood, or (untagged) a protocol error.
    Bad,
    /// The greeting of a connection that is already logged in. Untagged
    /// only.
    Preauth,
    /// The server is closing the connection. Untagged only.
    Bye,
}

impl Status {
    /// The status as it is written: `OK`, `NO`, `BAD`, `PREAUTH` or `BYE`.
    pub fn as_str(self) -> &'static str {
        match self {
            Status::Ok => "OK",
            Status::No => "NO",
            Status::Bad => "BAD",
            Status::Preauth => "PREAUTH",
            Status::Bye => "BYE",
        }
    }

    fn from_word(w: &[u8]) -> Option<Status> {
        [
            Status::Ok,
            Status::No,
            Status::Bad,
            Status::Preauth,
            Status::Bye,
        ]
        .into_iter()
        .find(|s| w.eq_ignore_ascii_case(s.as_str().as_bytes()))
    }
}

/// A response from a server.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Response {
    /// A continuation request, `+ text`: the server waits for more from
    /// the client, such as a literal's bytes or an AUTHENTICATE answer.
    Continue {
        /// The text after `+ `, which may be base64.
        text: String,
    },
    /// A status response, such as `a1 OK [READ-WRITE] SELECT completed`
    /// or `* BYE logging out`.
    Status {
        /// The tag of the command it ends, or `None` for `*`. A writer
        /// refuses tagged `PREAUTH` or `BYE`.
        tag: Option<String>,
        /// The status.
        status: Status,
        /// The response code inside square brackets, such as
        /// `UIDVALIDITY 3857529045`, without the brackets.
        code: Option<String>,
        /// The human-readable text after the code.
        text: String,
    },
    /// An untagged data response, such as `* 23 EXISTS`: the items after
    /// `* `. A first atom that reads as a status word is refused. An empty
    /// list is written as `*`, which this module also accepts when reading.
    Data(Vec<Value>),
}

impl Response {
    /// A tagged status response that ends command `tag`.
    pub fn tagged(tag: &str, status: Status, text: &str) -> Response {
        Response::Status {
            tag: Some(tag.to_string()),
            status,
            code: None,
            text: text.to_string(),
        }
    }

    /// An untagged status response, such as a greeting or `BYE`.
    pub fn untagged(status: Status, text: &str) -> Response {
        Response::Status {
            tag: None,
            status,
            code: None,
            text: text.to_string(),
        }
    }

    /// This response with a response code, if it is a status response.
    pub fn with_code(mut self, code: &str) -> Response {
        if let Response::Status { code: c, .. } = &mut self {
            *c = Some(code.to_string());
        }
        self
    }

    /// The greeting a server sends first: `* OK text`.
    pub fn greeting(text: &str) -> Response {
        Response::untagged(Status::Ok, text)
    }

    /// `* BYE text`, sent before the server closes the connection.
    pub fn bye(text: &str) -> Response {
        Response::untagged(Status::Bye, text)
    }

    /// A continuation request, `+ text`.
    pub fn continue_req(text: &str) -> Response {
        Response::Continue {
            text: text.to_string(),
        }
    }

    /// `* CAPABILITY` and the capabilities, such as `IMAP4rev2`.
    pub fn capability(caps: &[&str]) -> Response {
        let mut v = vec![Value::atom("CAPABILITY")];
        v.extend(caps.iter().map(|c| Value::atom(c)));
        Response::Data(v)
    }

    /// `* n EXISTS`: the mailbox holds `n` messages.
    pub fn exists(n: u32) -> Response {
        Response::Data(vec![Value::number(n.into()), Value::atom("EXISTS")])
    }

    /// `* n RECENT` (IMAP4rev1 only).
    pub fn recent(n: u32) -> Response {
        Response::Data(vec![Value::number(n.into()), Value::atom("RECENT")])
    }

    /// `* n EXPUNGE`: message `n` is gone.
    pub fn expunge(n: u32) -> Response {
        Response::Data(vec![Value::number(n.into()), Value::atom("EXPUNGE")])
    }

    /// `* FLAGS (...)`: the flags the mailbox knows, such as `\Seen`.
    pub fn flags(flags: &[&str]) -> Response {
        let list = flags.iter().map(|f| Value::atom(f)).collect();
        Response::Data(vec![Value::atom("FLAGS"), Value::List(list)])
    }

    /// `* LIST (attributes) delimiter mailbox`. A missing delimiter is
    /// `NIL`, and so is a control character, which the delimiter's
    /// quoted form cannot hold. The mailbox goes out as an atom only when
    /// IMAP allows one there; a name with a space, `%`, `*` or `\` goes
    /// out quoted, as does `NIL`. Names that cannot be quoted use a
    /// synchronizing literal, as in [`Value::string`]. The writer refuses
    /// NUL and lengths over [`MAX_LITERAL`] in those names.
    pub fn list(attributes: &[&str], delimiter: Option<char>, mailbox: &[u8]) -> Response {
        let attrs = attributes.iter().map(|a| Value::atom(a)).collect();
        let delim = match delimiter {
            Some(d) if !d.is_control() => Value::string(d.to_string().as_bytes()),
            _ => Value::nil(),
        };
        let astring = mailbox.iter().all(|&b| atom_char(b) || b == b']')
            && !mailbox.eq_ignore_ascii_case(b"NIL");
        let name = if astring && atom_ok(mailbox) {
            Value::Atom(ascii(mailbox))
        } else {
            Value::string(mailbox)
        };
        Response::Data(vec![Value::atom("LIST"), Value::List(attrs), delim, name])
    }

    /// `* SEARCH` and the matching message numbers.
    pub fn search(numbers: &[u32]) -> Response {
        let mut v = vec![Value::atom("SEARCH")];
        v.extend(numbers.iter().map(|&n| Value::number(n.into())));
        Response::Data(v)
    }

    /// `* n FETCH (items)`, where `items` alternate names and values.
    pub fn fetch(n: u32, items: Vec<Value>) -> Response {
        Response::Data(vec![
            Value::number(n.into()),
            Value::atom("FETCH"),
            Value::List(items),
        ])
    }

    fn parse_message(b: &[u8]) -> Result<Response, Error> {
        let tag = tag_of(b);
        if b.len() > MAX_MESSAGE {
            return Err(Error::TooLong);
        }
        let syntax = |reason| Error::Syntax {
            tag: tag.clone(),
            reason,
        };
        let first_lf = b.iter().position(|&x| x == b'\n');
        let first = content(&b[..first_lf.map_or(b.len(), |p| p + 1)]);
        let kind = classify(first);
        if kind == Kind::Data {
            if b.first() != Some(&b'*') {
                return Err(syntax("a response starts with *, + or a tag and a status"));
            }
            let mut c = Cursor { b, i: 1, lits: 0 };
            // A server never waits for a continuation request.
            let values =
                parse_values(&mut c, false).map_err(|e| match e.into_error(tag.clone()) {
                    Error::LiteralTooLarge { tag, size, .. } => Error::LiteralTooLarge {
                        tag,
                        size,
                        waiting: false,
                    },
                    e => e,
                })?;
            if b.len().saturating_sub(c.lits) > MAX_TEXT {
                return Err(Error::TooLong);
            }
            return Ok(Response::Data(values));
        }
        if b.len() > MAX_TEXT {
            return Err(Error::TooLong);
        }
        if !b.ends_with(b"\r\n") || first_lf != Some(b.len() - 1) {
            return Err(syntax("a status line must be one line ending in CRLF"));
        }
        let line = &b[..b.len() - 2];
        if kind == Kind::Continue {
            let text = match line.get(1..) {
                Some([]) | None => "",
                Some([b' ', rest @ ..]) => text_str(rest).map_err(syntax)?,
                Some(_) => return Err(syntax("a space must follow +")),
            };
            return Ok(Response::Continue {
                text: text.to_string(),
            });
        }
        // classify() found a tag or `*`, a space, a status word, and then
        // a space or the end of the line.
        let sp = line.iter().position(|&x| x == b' ').unwrap_or(line.len());
        let rtag = if &line[..sp] == b"*" {
            None
        } else {
            Some(ascii(&line[..sp]))
        };
        let rest = line.get(sp + 1..).unwrap_or(&[]);
        let w = rest.iter().position(|&x| x == b' ').unwrap_or(rest.len());
        let status = Status::from_word(&rest[..w]).ok_or_else(|| syntax("unknown status"))?;
        if rtag.is_some() && matches!(status, Status::Preauth | Status::Bye) {
            return Err(syntax("PREAUTH and BYE are never tagged"));
        }
        let (code, text) = resp_text(rest.get(w + 1..).unwrap_or(&[])).map_err(syntax)?;
        Ok(Response::Status {
            tag: rtag,
            status,
            code,
            text,
        })
    }
}

/// Why bytes are not a command or response, or a value cannot be written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// The command or response breaks the grammar. The stream goes on
    /// after it, and a server answers `tag BAD`, or `* BAD` with no tag.
    Syntax {
        /// The tag at the start of the line, if there is a well-formed
        /// one.
        tag: Option<String>,
        /// What is wrong.
        reason: &'static str,
    },
    /// A literal is longer than [`MAX_LITERAL`], or would push its
    /// command past [`MAX_MESSAGE`].
    LiteralTooLarge {
        /// The tag at the start of the command, if there is one.
        tag: Option<String>,
        /// The size the literal announced.
        size: u64,
        /// Whether the sender waits for a continuation request before it
        /// sends the bytes. If so, the decoder drops the command and the
        /// stream goes on: the server answers `tag NO` or `tag BAD`, and
        /// the client never sends them. If not, the stream is broken.
        waiting: bool,
    },
    /// A command or response holds more than [`MAX_TEXT`] bytes outside
    /// its literals, or more than [`MAX_MESSAGE`] in all.
    TooLong,
    /// Line framing or assembly failed while reading one value.
    Framing(FrameError),
    /// No complete value was present.
    Incomplete,
    /// Bytes follow the value.
    Trailing,
    /// The value cannot fit its wire grammar and limits without changing.
    Unwritable,
}

impl Error {
    /// The tag of the command the error is about, if known.
    pub fn tag(&self) -> Option<&str> {
        match self {
            Error::Syntax { tag, .. } | Error::LiteralTooLarge { tag, .. } => tag.as_deref(),
            Error::TooLong
            | Error::Framing(_)
            | Error::Incomplete
            | Error::Trailing
            | Error::Unwritable => None,
        }
    }
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::Syntax { reason, .. } => write!(f, "IMAP syntax error: {reason}"),
            Error::LiteralTooLarge { size, .. } => {
                write!(f, "literal of {size} bytes is too large")
            }
            Error::TooLong => write!(f, "IMAP command or response is too long"),
            Error::Framing(_) => f.write_str("IMAP framing failed"),
            Error::Incomplete => f.write_str("incomplete IMAP value"),
            Error::Trailing => f.write_str("bytes after IMAP value"),
            Error::Unwritable => f.write_str("IMAP value cannot be written without changing it"),
        }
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

/// One command, literal continuation, or raw line from [`Inputs`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Input {
    /// A whole command.
    Command(Command),
    /// The client sent `{size}` and waits for a continuation request.
    /// Send one, such as [`Response::continue_req`], and read the next item,
    /// or call [`Inputs::refuse_literal`] and answer `tag NO`.
    /// Every line ending in `{size}` requests a continuation, even if its
    /// start breaks the grammar; the whole command then yields [`Error::Syntax`].
    Continue {
        /// The command tag, if well-formed. Continuations share one copy.
        tag: Option<Arc<str>>,
        /// The literal's size, at most [`MAX_LITERAL`].
        size: usize,
    },
    /// A raw line without CRLF, selected by [`Inputs::expect_line`].
    Line(Vec<u8>),
}

/// What a response's first line says it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Continue,
    Status,
    Data,
}

/// Sorts a response by its first line, without the line ending.
fn classify(line: &[u8]) -> Kind {
    if line.first() == Some(&b'+') {
        return Kind::Continue;
    }
    let n = if line.first() == Some(&b'*') {
        1
    } else {
        line.iter().take_while(|&&x| tag_char(x)).count()
    };
    if n == 0 || line.get(n) != Some(&b' ') {
        return Kind::Data;
    }
    let rest = &line[n + 1..];
    let w = rest.iter().position(|&x| x == b' ').unwrap_or(rest.len());
    if Status::from_word(&rest[..w]).is_some() {
        Kind::Status
    } else {
        Kind::Data
    }
}

/// A line without its LF, and without a CR before it.
fn content(line: &[u8]) -> &[u8] {
    let line = line.strip_suffix(b"\n").unwrap_or(line);
    line.strip_suffix(b"\r").unwrap_or(line)
}

/// The literal a line announces at its end: `{n}` or `{n+}`, then CRLF.
/// A size too large for a `u64` reads as `u64::MAX`.
fn marker(line: &[u8], allow_non_sync: bool) -> Option<(u64, bool)> {
    let s = line.strip_suffix(b"\r\n")?.strip_suffix(b"}")?;
    let (s, non_sync) = match s.strip_suffix(b"+") {
        Some(s) if allow_non_sync => (s, true),
        Some(_) => return None,
        None => (s, false),
    };
    let digits = s.iter().rev().take_while(|b| b.is_ascii_digit()).count();
    let open = s.len().checked_sub(digits + 1)?;
    if digits == 0 || s[open] != b'{' {
        return None;
    }
    Some((number(&s[s.len() - digits..]), non_sync))
}

/// The value of ASCII digits, or `u64::MAX` if it does not fit.
fn number(digits: &[u8]) -> u64 {
    digits.iter().fold(0u64, |n, &d| {
        n.checked_mul(10)
            .and_then(|n| n.checked_add(u64::from(d - b'0')))
            .unwrap_or(u64::MAX)
    })
}

/// A byte an atom may hold (RFC 9051 `ATOM-CHAR`).
fn atom_char(b: u8) -> bool {
    (0x21..=0x7e).contains(&b)
        && !matches!(b, b'(' | b')' | b'{' | b'%' | b'*' | b'"' | b'\\' | b']')
}

/// A byte a tag may hold: `ASTRING-CHAR` except `+`.
fn tag_char(b: u8) -> bool {
    (atom_char(b) || b == b']') && b != b'+'
}

/// A byte an argument word may hold outside a section. It is wider than
/// `ATOM-CHAR`, to take flags, sequence sets and list patterns.
fn word_char(b: u8) -> bool {
    (0x21..=0x7e).contains(&b) && !matches!(b, b'(' | b')' | b'{' | b'"')
}

/// The words a section in square brackets follows (RFC 9051 `fetch-att`
/// and `msg-att-static`).
const SECTIONED: &[&[u8]] = &[
    b"BODY",
    b"BODY.PEEK",
    b"BINARY",
    b"BINARY.PEEK",
    b"BINARY.SIZE",
];

/// Reads the word at the cursor. After one of [`SECTIONED`], a `[` opens
/// a section that runs to its `]` and may hold spaces, parentheses,
/// quoted strings and, when `literals` is `Some`, literals, which go into
/// the word as quoted strings. `Some(true)` takes non-synchronizing ones
/// too. With `None` a literal is an error, so a word that reads back the
/// same is one a writer may send as an atom.
fn scan_word(c: &mut Cursor<'_>, literals: Option<bool>) -> Result<String, Fault> {
    let start = c.i;
    let mut out = String::new();
    while let Some(x) = c.peek() {
        if x == b'['
            && SECTIONED
                .iter()
                .any(|w| c.b[start..c.i].eq_ignore_ascii_case(w))
        {
            c.i += 1;
            out.push('[');
            scan_section(c, &mut out, literals)?;
            out.push(']');
        } else if word_char(x) {
            c.i += 1;
            out.push(char::from(x));
        } else {
            break;
        }
    }
    Ok(out)
}

/// Reads a section after its `[`, through its `]`, into `out`.
fn scan_section(c: &mut Cursor<'_>, out: &mut String, literals: Option<bool>) -> Result<(), Fault> {
    loop {
        match c.peek() {
            Some(b']') => {
                c.i += 1;
                return Ok(());
            }
            Some(b'"') => push_quoted(out, &parse_quoted(c)?),
            Some(b'{') if literals.is_some() => {
                let (data, _) = parse_literal(c, literals == Some(true), false)?;
                let quotable =
                    data.len() <= MAX_QUOTED && !data.iter().any(|&b| matches!(b, b'\r' | b'\n'));
                if !quotable || std::str::from_utf8(&data).is_err() {
                    return Err(Fault::Syntax(
                        "a literal in a section must be a short line of UTF-8",
                    ));
                }
                push_quoted(out, &data);
            }
            Some(x) if (0x20..=0x7e).contains(&x) && x != b'{' => {
                c.i += 1;
                out.push(char::from(x));
            }
            _ => return Err(Fault::Syntax("an atom has [ without ]")),
        }
    }
}

/// Adds `"s"` to `out`, with `"` and `\` escaped. `s` is UTF-8.
fn push_quoted(out: &mut String, s: &[u8]) {
    out.push('"');
    for ch in String::from_utf8_lossy(s).chars() {
        if ch == '"' || ch == '\\' {
            out.push('\\');
        }
        out.push(ch);
    }
    out.push('"');
}

/// Whether `s` is written as an atom.
fn atom_ok(s: &[u8]) -> bool {
    let mut c = Cursor {
        b: s,
        i: 0,
        lits: 0,
    };
    !s.is_empty() && matches!(scan_word(&mut c, None), Ok(w) if c.i == s.len() && w.as_bytes() == s)
}

/// The well-formed tag at the start of `b`, if it has one.
fn tag_of(b: &[u8]) -> Option<String> {
    let n = b
        .iter()
        .take(MAX_TEXT)
        .take_while(|&&x| tag_char(x))
        .count();
    (n > 0 && b.get(n) == Some(&b' ')).then(|| ascii(&b[..n]))
}

fn ascii(b: &[u8]) -> String {
    b.iter().map(|&x| char::from(x)).collect()
}

/// Text from a response line: no NUL, CR or LF, and UTF-8.
fn text_str(b: &[u8]) -> Result<&str, &'static str> {
    if b.iter().any(|&x| matches!(x, 0 | b'\r' | b'\n')) {
        return Err("text holds NUL, CR or LF");
    }
    std::str::from_utf8(b).map_err(|_| "text is not UTF-8")
}

/// The closing bracket of a response code, if the text begins with one.
fn response_code_end(text: &[u8]) -> Option<usize> {
    if text.first() != Some(&b'[') {
        return None;
    }
    let close = text.iter().position(|&x| x == b']')?;
    (close > 1 && matches!(text.get(close + 1), None | Some(b' '))).then_some(close)
}

/// The code and text after a status word and its space.
fn resp_text(rest: &[u8]) -> Result<(Option<String>, String), &'static str> {
    if let Some(close) = response_code_end(rest) {
        let code = text_str(&rest[1..close])?;
        let text = text_str(rest.get(close + 2..).unwrap_or(&[]))?;
        return Ok((Some(code.to_string()), text.to_string()));
    }
    Ok((None, text_str(rest)?.to_string()))
}

/// What went wrong inside a command or response.
enum Fault {
    Syntax(&'static str),
    TooLarge { size: u64, non_sync: bool },
}

impl Fault {
    fn into_error(self, tag: Option<String>) -> Error {
        match self {
            Fault::Syntax(reason) => Error::Syntax { tag, reason },
            Fault::TooLarge { size, non_sync } => Error::LiteralTooLarge {
                tag,
                size,
                waiting: !non_sync,
            },
        }
    }
}

struct Cursor<'a> {
    b: &'a [u8],
    i: usize,
    /// Bytes of the literals read so far.
    lits: usize,
}

impl<'a> Cursor<'a> {
    fn peek(&self) -> Option<u8> {
        self.b.get(self.i).copied()
    }

    fn take_while(&mut self, f: fn(u8) -> bool) -> &'a [u8] {
        let b: &'a [u8] = self.b;
        let start = self.i.min(b.len());
        let n = b[start..].iter().take_while(|&&x| f(x)).count();
        self.i = start + n;
        &b[start..start + n]
    }

    /// Whether only the final CRLF is left.
    fn at_end(&self) -> bool {
        self.b.get(self.i..) == Some(b"\r\n")
    }
}

/// Reads `*(SP value)` and the final CRLF, which must end the bytes.
/// Lists are read with a stack, not by recursion. A command is read with
/// `client` set: it may hold non-synchronizing literals. In a response a
/// list may follow a list with no space between them, as the parts of a
/// multipart body and the addresses of an envelope do.
fn parse_values(c: &mut Cursor<'_>, client: bool) -> Result<Vec<Value>, Fault> {
    let mut levels: Vec<Vec<Value>> = vec![Vec::new()];
    loop {
        let after_list = matches!(levels.last().and_then(|l| l.last()), Some(Value::List(_)));
        let adjacent = !client && after_list && c.peek() == Some(b'(');
        if levels.len() == 1 {
            if c.at_end() {
                c.i += 2;
                break;
            }
            if !adjacent {
                if c.peek() != Some(b' ') {
                    return Err(Fault::Syntax("expected a space or the end of the line"));
                }
                c.i += 1;
            }
        } else {
            if c.peek() == Some(b')') {
                c.i += 1;
                let list = levels.pop().unwrap_or_default();
                if let Some(parent) = levels.last_mut() {
                    parent.push(Value::List(list));
                }
                continue;
            }
            if levels.last().is_some_and(|l| !l.is_empty()) && !adjacent {
                if c.peek() != Some(b' ') {
                    return Err(Fault::Syntax("expected a space or ) in a list"));
                }
                c.i += 1;
            }
        }
        let v = match c.peek() {
            Some(b'(') => {
                if levels.len() > MAX_DEPTH {
                    return Err(Fault::Syntax("lists nest too deeply"));
                }
                c.i += 1;
                levels.push(Vec::new());
                continue;
            }
            Some(b'"') => Value::Quoted(parse_quoted(c)?),
            Some(b'{') => {
                let (data, non_sync) = parse_literal(c, client, false)?;
                Value::Literal { data, non_sync }
            }
            Some(b'~') if c.b.get(c.i + 1) == Some(&b'{') => {
                c.i += 1;
                let (data, non_sync) = parse_literal(c, client, true)?;
                Value::Binary { data, non_sync }
            }
            _ => {
                let w = scan_word(c, Some(client))?;
                if w.is_empty() {
                    return Err(Fault::Syntax("expected a value"));
                }
                Value::Atom(w)
            }
        };
        if let Some(l) = levels.last_mut() {
            l.push(v);
        }
    }
    Ok(levels.pop().unwrap_or_default())
}

fn parse_quoted(c: &mut Cursor<'_>) -> Result<Vec<u8>, Fault> {
    c.i += 1;
    let mut out = Vec::new();
    loop {
        let Some(x) = c.peek() else {
            return Err(Fault::Syntax("a quoted string has no closing quote"));
        };
        c.i += 1;
        match x {
            b'"' if std::str::from_utf8(&out).is_err() => {
                return Err(Fault::Syntax("a quoted string is not UTF-8"));
            }
            b'"' => return Ok(out),
            b'\\' => match c.peek() {
                Some(e @ (b'"' | b'\\')) => {
                    out.push(e);
                    c.i += 1;
                }
                _ => return Err(Fault::Syntax("only \\\" and \\\\ may be escaped")),
            },
            0 | b'\r' | b'\n' => return Err(Fault::Syntax("a quoted string holds NUL, CR or LF")),
            _ => out.push(x),
        }
        if out.len() > MAX_QUOTED {
            return Err(Fault::Syntax("a quoted string is too long"));
        }
    }
}

/// Reads a literal from its `{`: its bytes, and whether it was
/// non-synchronizing. Only a `binary` one, after `~`, may hold NUL.
fn parse_literal(
    c: &mut Cursor<'_>,
    allow_non_sync: bool,
    binary: bool,
) -> Result<(Vec<u8>, bool), Fault> {
    c.i += 1;
    let digits = c.take_while(|b| b.is_ascii_digit());
    if digits.is_empty() {
        return Err(Fault::Syntax("a literal's size must follow {"));
    }
    let size = number(digits);
    let non_sync = c.peek() == Some(b'+');
    if non_sync {
        if !allow_non_sync {
            return Err(Fault::Syntax(
                "a server literal cannot be non-synchronizing",
            ));
        }
        c.i += 1;
    }
    if c.b.get(c.i..).is_none_or(|r| !r.starts_with(b"}\r\n")) {
        return Err(Fault::Syntax("a literal's size must end with } and CRLF"));
    }
    c.i += 3;
    if size > MAX_LITERAL as u64 {
        return Err(Fault::TooLarge { size, non_sync });
    }
    let n = size as usize;
    let data =
        c.b.get(c.i..c.i.saturating_add(n))
            .ok_or(Fault::Syntax("a literal is cut short"))?;
    if !binary && data.contains(&0) {
        return Err(Fault::Syntax("a literal holds NUL"));
    }
    c.i += n;
    c.lits += n;
    Ok((data.to_vec(), non_sync))
}

/// The longest non-synchronizing literal a client sends, unless the
/// server says it takes longer ones (RFC 9051, section 4.3).
/// [`Inputs`] enforces this limit without enabling the LITERAL+ extension.
pub const MAX_NON_SYNC: usize = 4096;

/// Local maximum line size, including CRLF, for the shared decoders.
/// RFC 9051 defines no universal line maximum. The aggregate text limit
/// [`MAX_TEXT`] also applies across all lines of one message.
pub const MAX_LINE: usize = MAX_TEXT;
/// Maximum assembled bytes and cached tag bytes in a shared decoder.
pub const MAX_HELD: usize = MAX_MESSAGE + MAX_LINE;

/// Why [`Inputs`] or [`Responses`] cannot continue. It ends the stream.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FrameError {
    /// A line exceeded its limit, ended early, or broke literal framing.
    Line(codec::LineError),
    /// A command or response held more than [`MAX_TEXT`] bytes outside
    /// its literals, or more than [`MAX_MESSAGE`] in all.
    TooLong,
    /// A literal the sender does not wait to send is longer than
    /// [`MAX_NON_SYNC`] or [`MAX_LITERAL`], or would push its command or
    /// response past [`MAX_MESSAGE`].
    LiteralTooLarge {
        /// The tag at the start of the command, if there is one.
        tag: Option<String>,
        /// The size the literal announced.
        size: u64,
    },
    /// Storage for a bounded message could not be allocated.
    Allocation,
    /// EOF interrupted a literal or the command or response containing it.
    Incomplete,
    /// A raw line was requested while a command or literal was in progress.
    State,
}

impl core::fmt::Display for FrameError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Line(_) => f.write_str("IMAP line framing failed"),
            Self::TooLong => f.write_str("IMAP command or response is too long"),
            Self::LiteralTooLarge { size, .. } => write!(f, "literal of {size} bytes is too large"),
            Self::Allocation => f.write_str("IMAP assembly allocation failed"),
            Self::Incomplete => f.write_str("incomplete IMAP literal or message"),
            Self::State => f.write_str("IMAP raw line requires a command boundary"),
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

    /// Reads one whole command with counted literals and final CRLF.
    /// Refuses trailing bytes, invalid grammar, non-synchronizing literals
    /// over [`MAX_NON_SYNC`], and text, literal, message, or nesting overflow.
    /// Section literals must be short lines of UTF-8. Their quoted form
    /// may exceed the writer's text limit.
    fn parse(mut bytes: &[u8]) -> Result<Self, Error> {
        let mut commands = Inputs::new();
        loop {
            match commands.decode(bytes, true).map_err(Error::Framing)? {
                codec::Step::Item(Ok(Input::Continue { .. }), used) | codec::Step::Skip(used) => {
                    bytes = bytes.get(used..).ok_or(Error::Incomplete)?;
                }
                codec::Step::Item(command, used) => {
                    let command = command?;
                    if used != bytes.len() {
                        return Err(Error::Trailing);
                    }
                    return match command {
                        Input::Command(command) => Ok(command),
                        Input::Continue { .. } | Input::Line(_) => Err(Error::Incomplete),
                    };
                }
                _ => return Err(Error::Incomplete),
            }
        }
    }

    /// Appends a complete command. Refuses invalid tags, names, values,
    /// normalization, and all text, literal, message, or nesting overflows.
    /// Errors leave `out` unchanged. Use [`Self::continuation_offsets`] on
    /// the encoded bytes to wait before synchronizing literal payloads.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let mut writer = Writer::new(Side::Client);
        writer.token(&self.tag, tag_char)?;
        writer.text(b" ")?;
        writer.token(&self.name, atom_char)?;
        if self.name.bytes().any(|b| b.is_ascii_lowercase()) {
            return Err(Error::Unwritable);
        }
        writer.args(&self.args)?;
        writer.text(b"\r\n")?;
        out.try_reserve(writer.out.len())
            .map_err(|_| Error::Unwritable)?;
        out.extend_from_slice(&writer.out);
        Ok(())
    }
}

impl Wire for Response {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one whole response with CRLF framing and counted literal bytes.
    /// Refuses trailing bytes, invalid grammar, non-synchronizing literals,
    /// and text, literal, message, or nesting overflow. Limits apply to the
    /// input, even if adding a status separator or quoting section literals
    /// would make the writer's output longer.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        fictionet::stdlib::codec::decode_exact(
            Responses::new(),
            bytes,
            |e| e,
            Error::Framing,
            Error::Incomplete,
            Error::Trailing,
        )
    }

    /// Appends one response. Refuses invalid tags, codes, text, values,
    /// tagged BYE or PREAUTH, non-synchronizing literals, normalization,
    /// and all size or nesting overflows. Always writes a space after a
    /// status word. Errors leave `out` unchanged.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let mut writer = Writer::new(Side::Server);
        match self {
            Self::Continue { text } => {
                writer.text(b"+ ")?;
                writer.response_text(text)?;
            }
            Self::Status {
                tag,
                status,
                code,
                text,
            } => {
                if let Some(tag) = tag {
                    if matches!(status, Status::Preauth | Status::Bye) {
                        return Err(Error::Unwritable);
                    }
                    writer.token(tag, tag_char)?;
                } else {
                    writer.text(b"*")?;
                }
                writer.text(b" ")?;
                writer.text(status.as_str().as_bytes())?;
                writer.text(b" ")?;
                if let Some(code) = code {
                    if code.is_empty() || code.len() > MAX_TEXT || code.contains(']') {
                        return Err(Error::Unwritable);
                    }
                    writer.text(b"[")?;
                    writer.response_text(code)?;
                    writer.text(b"] ")?;
                } else if response_code_end(text.as_bytes()).is_some() {
                    return Err(Error::Unwritable);
                }
                writer.response_text(text)?;
            }
            Self::Data(values) => {
                if matches!(values.first(), Some(Value::Atom(a)) if Status::from_word(a.as_bytes()).is_some())
                {
                    return Err(Error::Unwritable);
                }
                writer.text(b"*")?;
                writer.args(values)?;
            }
        }
        writer.text(b"\r\n")?;
        out.try_reserve(writer.out.len())
            .map_err(|_| Error::Unwritable)?;
        out.extend_from_slice(&writer.out);
        Ok(())
    }
}

// One bounded serializer for command arguments and response data.
struct Writer {
    out: Vec<u8>,
    text: usize,
    side: Side,
}

impl Writer {
    fn new(side: Side) -> Self {
        Self {
            out: Vec::new(),
            text: 0,
            side,
        }
    }

    fn append(&mut self, bytes: &[u8], literal: bool) -> Result<(), Error> {
        codec::reserve_bytes(&mut self.out, bytes.len(), MAX_MESSAGE)
            .map_err(|_| Error::Unwritable)?;
        if !literal {
            self.text = self
                .text
                .checked_add(bytes.len())
                .filter(|&n| n <= MAX_TEXT)
                .ok_or(Error::Unwritable)?;
        }
        self.out.extend_from_slice(bytes);
        Ok(())
    }

    fn text(&mut self, bytes: &[u8]) -> Result<(), Error> {
        self.append(bytes, false)
    }

    fn token(&mut self, value: &str, allowed: fn(u8) -> bool) -> Result<(), Error> {
        if value.is_empty() || value.len() > MAX_TEXT || !value.bytes().all(allowed) {
            return Err(Error::Unwritable);
        }
        self.text(value.as_bytes())
    }

    fn response_text(&mut self, value: &str) -> Result<(), Error> {
        if value.len() > MAX_TEXT || text_str(value.as_bytes()).is_err() {
            return Err(Error::Unwritable);
        }
        self.text(value.as_bytes())
    }

    fn args(&mut self, values: &[Value]) -> Result<(), Error> {
        for value in values {
            self.text(b" ")?;
            self.value(value)?;
        }
        Ok(())
    }

    fn value(&mut self, value: &Value) -> Result<(), Error> {
        let mut stack: Vec<(std::slice::Iter<'_, Value>, bool, bool)> = Vec::new();
        let mut next = Some(value);
        loop {
            if let Some(value) = next.take() {
                match value {
                    Value::List(items) => {
                        if stack.len() >= MAX_DEPTH {
                            return Err(Error::Unwritable);
                        }
                        self.text(b"(")?;
                        stack.push((items.iter(), true, true));
                    }
                    Value::Atom(atom) => {
                        if atom.len() > MAX_TEXT || !atom_ok(atom.as_bytes()) {
                            return Err(Error::Unwritable);
                        }
                        self.text(atom.as_bytes())?;
                    }
                    Value::Quoted(bytes) => {
                        if bytes.len() > MAX_QUOTED || text_str(bytes).is_err() {
                            return Err(Error::Unwritable);
                        }
                        self.text(b"\"")?;
                        for byte in bytes {
                            if matches!(byte, b'"' | b'\\') {
                                self.text(b"\\")?;
                            }
                            self.text(std::slice::from_ref(byte))?;
                        }
                        self.text(b"\"")?;
                    }
                    Value::Literal { data, non_sync } => self.literal(data, *non_sync, false)?,
                    Value::Binary { data, non_sync } => self.literal(data, *non_sync, true)?,
                }
            }
            let Some((iter, first, run)) = stack.last_mut() else {
                return Ok(());
            };
            match iter.next() {
                Some(item) => {
                    let open = matches!(item, Value::List(_));
                    let space = !(*first || (self.side == Side::Server && *run && open));
                    *first = false;
                    *run &= open;
                    next = Some(item);
                    if space {
                        self.text(b" ")?;
                    }
                }
                None => {
                    stack.pop();
                    self.text(b")")?;
                }
            }
        }
    }

    fn literal(&mut self, data: &[u8], non_sync: bool, binary: bool) -> Result<(), Error> {
        if data.len() > MAX_LITERAL
            || (non_sync && (self.side == Side::Server || data.len() > MAX_NON_SYNC))
            || (!binary && data.contains(&0))
        {
            return Err(Error::Unwritable);
        }
        if binary {
            self.text(b"~")?;
        }
        self.text(b"{")?;
        self.text(data.len().to_string().as_bytes())?;
        if non_sync {
            self.text(b"+")?;
        }
        self.text(b"}\r\n")?;
        self.append(data, true)
    }
}

enum MailFrame {
    Continue { tag: Option<Arc<str>>, size: usize },
    Message(Vec<u8>),
}

// Lines own only the scan cursor. Counted literal bytes bypass Lines and
// enter this bounded assembly only when a Skip consumes them.
struct MessageLines {
    lines: codec::Lines,
    message: Vec<u8>,
    text: usize,
    remaining: usize,
    response: bool,
    partial: bool,
    kind: Option<Kind>,
    tag: Option<Arc<str>>,
    waiting: bool,
}

impl MessageLines {
    fn new(response: bool) -> Self {
        Self {
            lines: codec::Lines::new(MAX_LINE - 2, codec::Ending::Crlf),
            message: Vec::new(),
            text: 0,
            remaining: 0,
            response,
            partial: false,
            kind: None,
            tag: None,
            waiting: false,
        }
    }

    fn reset(&mut self) {
        self.lines = codec::Lines::new(MAX_LINE - 2, codec::Ending::Crlf);
        self.message = Vec::new();
        self.text = 0;
        self.remaining = 0;
        self.partial = false;
        self.kind = None;
        self.tag = None;
        self.waiting = false;
    }

    fn held(&self) -> usize {
        self.message
            .len()
            .saturating_add(self.tag.as_ref().map_or(0, |tag| tag.len()))
    }

    fn append(&mut self, bytes: &[u8]) -> Result<(), FrameError> {
        codec::reserve_bytes(&mut self.message, bytes.len(), MAX_MESSAGE).map_err(|error| {
            match error {
                codec::ReserveError::TooLong { .. } => FrameError::TooLong,
                codec::ReserveError::Allocation => FrameError::Allocation,
            }
        })?;
        self.message.extend_from_slice(bytes);
        Ok(())
    }

    fn decode(
        &mut self,
        input: &[u8],
        eof: bool,
    ) -> Result<codec::Step<Result<MailFrame, Error>>, FrameError> {
        if self.remaining != 0 {
            if input.is_empty() {
                return if eof {
                    Err(FrameError::Incomplete)
                } else {
                    Ok(codec::Step::Need)
                };
            }
            let used = self.remaining.min(input.len());
            let part = input.get(..used).unwrap_or_default();
            self.append(part)?;
            self.remaining = self.remaining.saturating_sub(used);
            self.waiting = false;
            return Ok(codec::Step::Skip(used));
        }
        let step = match self.lines.decode(input, eof) {
            Ok(step) => step,
            Err(never) => match never {},
        };
        let (mut line, used) = match step {
            codec::Step::Item(Ok(line), used) => (line, used),
            codec::Step::Item(Err(codec::LineError::BareLf), used) => {
                let mut candidate = input
                    .get(..used)
                    .unwrap_or_default()
                    .strip_suffix(b"\n")
                    .unwrap_or_default()
                    .to_vec();
                candidate.extend_from_slice(b"\r\n");
                let literals = !self.response
                    || self.kind.unwrap_or_else(|| classify(content(&candidate))) == Kind::Data;
                if literals && marker(&candidate, !self.response).is_some() {
                    return Err(FrameError::Line(codec::LineError::BareLf));
                }
                let error = Error::Syntax {
                    tag: self
                        .tag
                        .as_deref()
                        .map(String::from)
                        .or_else(|| tag_of(&candidate)),
                    reason: "a line must end with CRLF",
                };
                self.reset();
                return Ok(codec::Step::Item(Err(error), used));
            }
            codec::Step::Item(Err(e), _) => return Err(FrameError::Line(e)),
            codec::Step::Need if eof && !self.message.is_empty() => {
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
        self.waiting = false;
        if self.message.is_empty() {
            self.kind = Some(classify(&line));
            self.tag = tag_of(&line).map(Arc::from);
        }
        line.extend_from_slice(b"\r\n");
        self.text = self
            .text
            .checked_add(line.len())
            .filter(|&n| n <= MAX_TEXT)
            .ok_or(FrameError::TooLong)?;
        let end = self
            .message
            .len()
            .checked_add(line.len())
            .filter(|&n| n <= MAX_MESSAGE)
            .ok_or(FrameError::TooLong)?;
        let literal = (!self.response || self.kind == Some(Kind::Data))
            .then(|| marker(&line, !self.response))
            .flatten();
        if let Some((size, non_sync)) = literal {
            let limit = if non_sync { MAX_NON_SYNC } else { MAX_LITERAL };
            let count = usize::try_from(size)
                .ok()
                .filter(|&n| n <= limit)
                .filter(|&n| end.checked_add(n).is_some_and(|total| total <= MAX_MESSAGE));
            let Some(count) = count else {
                let tag = self.tag.as_deref().map(String::from);
                if !self.response && !non_sync {
                    self.reset();
                    let error = Error::LiteralTooLarge {
                        tag,
                        size,
                        waiting: true,
                    };
                    return Ok(codec::Step::Item(Err(error), used));
                }
                return Err(FrameError::LiteralTooLarge { tag, size });
            };
            self.append(&line)?;
            self.remaining = count;
            if !self.response && !non_sync {
                self.waiting = true;
                return Ok(codec::Step::Item(
                    Ok(MailFrame::Continue {
                        tag: self.tag.clone(),
                        size: count,
                    }),
                    used,
                ));
            }
            return Ok(codec::Step::Skip(used));
        }
        self.append(&line)?;
        let message = core::mem::take(&mut self.message);
        self.reset();
        Ok(codec::Step::Item(Ok(MailFrame::Message(message)), used))
    }
}

/// Reads commands and literal continuation events over [`codec::Lines`].
///
/// CRLF is required outside literals. Lines are bounded by [`MAX_LINE`],
/// aggregate text by [`MAX_TEXT`], each literal by [`MAX_LITERAL`], and
/// the assembly by [`MAX_MESSAGE`]. Non-synchronizing literals also obey
/// [`MAX_NON_SYNC`]. Literal bytes may contain CRLF and bypass Lines.
/// Retained state is bounded by [`MAX_HELD`]. Bytewise input takes linear time.
///
/// Syntax failures at known message boundaries are error items. An oversized
/// synchronizing literal is also an item: the client is still waiting, so
/// the world can refuse it. Line overflow, oversized non-synchronizing
/// literals, and EOF during an assembly end the stream. After a continuation
/// event, send the continuation and read on, or call
/// [`refuse_literal`](Self::refuse_literal) between items.
/// For AUTHENTICATE answers and IDLE's `DONE`, call
/// [`expect_line`](Self::expect_line) between items. It returns one
/// [`Input::Line`] under the same [`MAX_LINE`] limit, then resumes commands.
///
/// ```
/// use fictionet::stdlib::{codec::Stream, protocols::imap::{Inputs, Input}};
/// let mut stream = Stream::new(Inputs::new());
/// let bytes = b"a LOGIN user {3}\r\nabc\r\n";
/// assert_eq!(stream.push(bytes), bytes.len());
/// assert!(matches!(stream.next(), Some(Ok(Ok(Input::Continue { size: 3, .. })))));
/// assert!(matches!(stream.next(), Some(Ok(Ok(Input::Command(_))))));
/// ```
pub struct Inputs {
    framing: MessageLines,
    raw_line: bool,
}

impl Default for Inputs {
    fn default() -> Self {
        Self::new()
    }
}

impl Inputs {
    /// Creates a command decoder with no pending literal.
    pub fn new() -> Self {
        Self {
            framing: MessageLines::new(false),
            raw_line: false,
        }
    }

    /// Selects one raw AUTHENTICATE answer or IDLE `DONE` line.
    /// Call between items. Refuses a partial command, a pending literal, or
    /// an already selected raw line without changing the mode. Literal-looking
    /// text in this line is returned unchanged, without a continuation event.
    pub fn expect_line(&mut self) -> Result<(), FrameError> {
        if self.raw_line
            || self.framing.partial
            || !self.framing.message.is_empty()
            || self.framing.waiting
            || self.framing.remaining != 0
        {
            return Err(FrameError::State);
        }
        self.raw_line = true;
        Ok(())
    }

    /// Drops the command at its synchronizing literal boundary.
    /// Returns false unless the last continuation is still waiting.
    /// Unread bytes remain in the stream and will be read as commands.
    pub fn refuse_literal(&mut self) -> bool {
        if !self.framing.waiting {
            return false;
        }
        self.framing.reset();
        true
    }
}

impl Decode for Inputs {
    type Item = Result<Input, Error>;
    type Error = FrameError;
    const NAME: &'static str = "IMAP commands";

    fn capacity(&self) -> usize {
        MAX_LINE
    }

    fn held(&self) -> usize {
        self.framing.held()
    }

    fn decode(&mut self, input: &[u8], eof: bool) -> Result<codec::Step<Self::Item>, FrameError> {
        if self.raw_line {
            let step = match self.framing.lines.decode(input, eof) {
                Ok(step) => step,
                Err(never) => match never {},
            };
            return Ok(match step {
                codec::Step::Item(line, used) => {
                    self.raw_line = false;
                    self.framing.reset();
                    let line = match line {
                        Ok(line) => Ok(Input::Line(line)),
                        Err(codec::LineError::BareLf) => Err(Error::Syntax {
                            tag: None,
                            reason: "a line must end with CRLF",
                        }),
                        Err(e) => return Err(FrameError::Line(e)),
                    };
                    codec::Step::Item(line, used)
                }
                codec::Step::Need => {
                    self.framing.partial = !input.is_empty();
                    codec::Step::Need
                }
                codec::Step::Skip(used) => codec::Step::Skip(used),
                codec::Step::End => codec::Step::End,
            });
        }
        Ok(match self.framing.decode(input, eof)? {
            codec::Step::Item(frame, used) => codec::Step::Item(
                frame.and_then(|frame| match frame {
                    MailFrame::Continue { tag, size } => Ok(Input::Continue { tag, size }),
                    MailFrame::Message(bytes) => Command::parse_message(&bytes).map(Input::Command),
                }),
                used,
            ),
            codec::Step::Skip(used) => codec::Step::Skip(used),
            codec::Step::Need => codec::Step::Need,
            codec::Step::End => codec::Step::End,
        })
    }
}

/// Reads responses over CRLF lines and counted literals.
///
/// Uses the same line, literal, assembly, and retained-state limits as
/// [`Inputs`]. Server literals must use `{n}`, never `{n+}`, and do not
/// generate continuation events. A data response ending in `{n+}` is a
/// syntax error item; the following line remains a separate response.
/// A status or continuation response ending in `{n}` is ordinary text.
/// Malformed complete responses are error items. Line overflow, oversized
/// literals, and incomplete assemblies end the stream.
pub struct Responses {
    framing: MessageLines,
}

impl Default for Responses {
    fn default() -> Self {
        Self::new()
    }
}

impl Responses {
    /// Creates a response decoder with no pending literal.
    pub fn new() -> Self {
        Self {
            framing: MessageLines::new(true),
        }
    }
}

impl Decode for Responses {
    type Item = Result<Response, Error>;
    type Error = FrameError;
    const NAME: &'static str = "IMAP responses";

    fn capacity(&self) -> usize {
        MAX_LINE
    }

    fn held(&self) -> usize {
        self.framing.held()
    }

    fn decode(&mut self, input: &[u8], eof: bool) -> Result<codec::Step<Self::Item>, FrameError> {
        Ok(match self.framing.decode(input, eof)? {
            codec::Step::Item(frame, used) => codec::Step::Item(
                frame.and_then(|frame| match frame {
                    MailFrame::Message(bytes) => Response::parse_message(&bytes),
                    MailFrame::Continue { .. } => Err(Error::Syntax {
                        tag: None,
                        reason: "unexpected continuation event",
                    }),
                }),
                used,
            ),
            codec::Step::Skip(used) => codec::Step::Skip(used),
            codec::Step::Need => codec::Step::Need,
            codec::Step::End => codec::Step::End,
        })
    }
}

