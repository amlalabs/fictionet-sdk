use crate::{Error, Limits, Literals, Request, Response, number};
use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};

/// What the next line can contain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// A command, with this non-synchronizing literal policy.
    Request(Literals),
    /// A response. Status text never introduces a literal.
    Response,
    /// IDLE termination or SASL response.
    Line,
}

/// One complete frame including the last CRLF.
#[derive(Clone, Debug)]
pub struct Frame {
    bytes: Vec<u8>,
    limits: Limits,
}

impl Frame {
    /// All octets, including any literals.
    #[must_use]
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Parse a command and check quoted strings against the negotiated mode.
    ///
    /// # Errors
    /// Returns a syntax, encoding or resource error.
    pub fn request(&self, utf8: bool) -> Result<Request, Error> {
        Request::parse(&values(&self.bytes, self.limits, utf8)?)
    }

    /// Parse a server reply.
    ///
    /// # Errors
    /// Returns a syntax, encoding or resource error.
    pub fn response(&self) -> Result<Response, Error> {
        Response::parse(&self.bytes, self.limits)
    }
}

/// Result after one input octet.
#[derive(Clone, Debug)]
pub enum Progress {
    /// More input required.
    More,
    /// Send a continuation before reading the literal, even for zero.
    Continue(usize),
    /// The decoder is ready for the next frame.
    Complete(Frame),
}

/// Framing state for one direction. Discard after any framing error.
#[derive(Clone, Debug)]
pub struct Decoder {
    limits: Limits,
    bytes: Vec<u8>,
    line: usize,
    left: usize,
    cr: bool,
}

impl Decoder {
    /// Begin at a frame boundary.
    #[must_use]
    pub const fn new(limits: Limits) -> Self {
        Self {
            limits,
            bytes: Vec::new(),
            line: 0,
            left: 0,
            cr: false,
        }
    }

    /// Consume one octet. Keep the same mode until completion.
    ///
    /// # Errors
    /// A malformed line, forbidden literal or exceeded bound loses framing.
    pub fn push(&mut self, mode: Mode, c: u8) -> Result<Progress, Error> {
        if self.bytes.len() >= self.limits.frame {
            return Err(Error::Limit);
        }
        self.bytes.push(c);
        if self.left != 0 {
            self.left -= 1;
            return Ok(Progress::More);
        }
        if self.bytes.len() - self.line > self.limits.line {
            return Err(Error::Limit);
        }
        if self.cr != (c == b'\n') || c == 0 {
            return Err(Error::LineEnding);
        }
        self.cr = c == b'\r';
        if c != b'\n' {
            return Ok(Progress::More);
        }
        let end = self.bytes.len() - 2;
        let line = &self.bytes[self.line..end];
        let literal = match mode {
            Mode::Line => false,
            Mode::Request(_) => true,
            Mode::Response => self.line != 0 || data_line(line),
        };
        if literal
            && line.ends_with(b"}")
            && let Some(start) = line.iter().rposition(|&b| b == b'{')
        {
            let count = &line[start + 1..line.len() - 1];
            let plus = count.ends_with(b"+");
            let count = if plus {
                &count[..count.len() - 1]
            } else {
                count
            };
            let n = number(text(count)?)?;
            if plus {
                match mode {
                    Mode::Request(Literals::Minus) if n <= 4096 => (),
                    Mode::Request(Literals::Plus) => (),
                    _ => return Err(Error::TooBig),
                }
            }
            if n > self.limits.literal as u64
                || n > (self.limits.frame - self.bytes.len()).saturating_sub(2) as u64
            {
                return Err(Error::Limit);
            }
            self.left = n as usize;
            self.line = self.bytes.len() + self.left;
            if !plus && matches!(mode, Mode::Request(_)) {
                return Ok(Progress::Continue(self.left));
            }
            return Ok(Progress::More);
        }
        self.line = 0;
        Ok(Progress::Complete(Frame {
            bytes: core::mem::take(&mut self.bytes),
            limits: self.limits,
        }))
    }
}

fn data_line(line: &[u8]) -> bool {
    let Some(rest) = line.strip_prefix(b"* ") else {
        return false;
    };
    let key = rest.split(|&b| b == b' ').next().unwrap_or_default();
    for k in [b"OK".as_slice(), b"NO", b"BAD", b"PREAUTH", b"BYE"] {
        if key.eq_ignore_ascii_case(k) {
            return false;
        }
    }
    true
}

pub fn text(bytes: &[u8]) -> Result<&str, Error> {
    core::str::from_utf8(bytes).map_err(|_| Error::Encoding)
}

/// IMAP data, retaining the distinction between NIL, "NIL" and literal data.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    /// Atom, flag, sequence set, response number or section designator.
    Atom(String),
    /// Unescaped quoted string.
    Quoted(String),
    /// Ordinary non-NUL literal.
    Literal(Vec<u8>),
    /// Literal8, possibly containing NUL.
    Binary(Vec<u8>),
    /// Parenthesized values.
    List(Vec<Self>),
}

impl Value {
    pub(crate) fn atom(&self) -> Result<&str, Error> {
        match self {
            Self::Atom(a) => Ok(a),
            _ => Err(Error::Syntax),
        }
    }
    pub(crate) fn string(&self) -> Result<&str, Error> {
        match self {
            Self::Atom(a) | Self::Quoted(a) => Ok(a),
            Self::Literal(b) => text(b),
            _ => Err(Error::Syntax),
        }
    }
    pub(crate) fn list(&self) -> Result<&[Self], Error> {
        match self {
            Self::List(a) => Ok(a),
            _ => Err(Error::Syntax),
        }
    }
    pub(crate) fn is(&self, name: &str) -> bool {
        matches!(self,Self::Atom(a) if a.eq_ignore_ascii_case(name))
    }
}

struct Reader<'a> {
    rest: &'a [u8],
    tokens: usize,
    utf8: bool,
}

pub fn values(bytes: &[u8], limits: Limits, utf8: bool) -> Result<Vec<Value>, Error> {
    let mut reader = Reader {
        rest: bytes.strip_suffix(b"\r\n").ok_or(Error::Syntax)?,
        tokens: limits.tokens,
        utf8,
    };
    let result = reader.group(limits.depth.min(32))?;
    if reader.rest.is_empty() {
        Ok(result)
    } else {
        Err(Error::Syntax)
    }
}

impl Reader<'_> {
    fn group(&mut self, depth: usize) -> Result<Vec<Value>, Error> {
        let mut out = Vec::new();
        while !self.rest.is_empty() && !self.rest.starts_with(b")") {
            if self.tokens == 0 {
                return Err(Error::Limit);
            }
            self.tokens -= 1;
            if !out.is_empty() {
                if self.rest.starts_with(b" ") {
                    self.rest = &self.rest[1..];
                } else if !(self.rest.starts_with(b"(")
                    && matches!(out.last(), Some(Value::List(_))))
                {
                    return Err(Error::Syntax);
                }
            }
            let v = match self.rest {
                [b'(', tail @ ..] => {
                    if depth == 0 {
                        return Err(Error::Limit);
                    }
                    self.rest = tail;
                    let list = self.group(depth - 1)?;
                    self.rest = self.rest.strip_prefix(b")").ok_or(Error::Syntax)?;
                    Value::List(list)
                }
                [b'"', ..] => self.quoted()?,
                [b'{', ..] => self.literal(false)?,
                [b'~', b'{', ..] => self.literal(true)?,
                _ => self.token()?,
            };
            out.push(v);
        }
        Ok(out)
    }

    fn quoted(&mut self) -> Result<Value, Error> {
        let mut data = Vec::new();
        let mut escaped = false;
        for i in 1..self.rest.len() {
            let c = self.rest[i];
            if escaped {
                if c != b'\\' && c != b'"' {
                    return Err(Error::Syntax);
                }
                escaped = false;
            } else if c == b'\\' {
                escaped = true;
                continue;
            } else if c == b'"' {
                self.rest = &self.rest[i + 1..];
                return Ok(Value::Quoted(
                    String::from_utf8(data).map_err(|_| Error::Encoding)?,
                ));
            }
            if !self.utf8 && !c.is_ascii() {
                return Err(Error::Encoding);
            }
            if matches!(c, 0 | 13 | 10) {
                return Err(Error::Syntax);
            }
            data.push(c);
        }
        Err(Error::Syntax)
    }

    fn literal(&mut self, binary: bool) -> Result<Value, Error> {
        let stop = self
            .rest
            .iter()
            .position(|&b| b == b'}')
            .ok_or(Error::Syntax)?;
        let digits = &self.rest[1 + usize::from(binary)..stop];
        let n = number(text(digits.strip_suffix(b"+").unwrap_or(digits))?)?;
        let body = self.rest[stop + 1..]
            .strip_prefix(b"\r\n")
            .ok_or(Error::Syntax)?;
        if n > body.len() as u64 {
            return Err(Error::Syntax);
        }
        let (data, rest) = body.split_at(n as usize);
        self.rest = rest;
        if binary {
            return Ok(Value::Binary(data.to_vec()));
        }
        if data.contains(&0) {
            return Err(Error::Syntax);
        }
        Ok(Value::Literal(data.to_vec()))
    }

    fn token(&mut self) -> Result<Value, Error> {
        let mut n = 0;
        let mut section = false;
        for &c in self.rest {
            if !section && b" ()".contains(&c) {
                break;
            }
            if c == b'[' && n <= 11 && !section {
                let head = text(&self.rest[..n])?.to_ascii_uppercase();
                section = matches!(
                    head.as_str(),
                    "BODY" | "BODY.PEEK" | "BINARY" | "BINARY.PEEK" | "BINARY.SIZE"
                );
            }
            if c == b']' {
                section = false;
            }
            if !(c.is_ascii_graphic() || (section && c == b' '))
                || c == b'{'
                || (!section && c == b'"')
            {
                return Err(Error::Syntax);
            }
            n += 1;
        }
        if n == 0 || section {
            return Err(Error::Syntax);
        }
        let s = text(&self.rest[..n])?.to_string();
        self.rest = &self.rest[n..];
        Ok(Value::Atom(s))
    }
}

pub fn encode(v: &[Value], policy: Option<Literals>) -> Result<Vec<Vec<u8>>, Error> {
    let mut w = Writer {
        policy,
        parts: Vec::new(),
        out: Vec::new(),
    };
    w.group(v, 0)?;
    w.out.extend_from_slice(b"\r\n");
    w.parts.push(w.out);
    Ok(w.parts)
}

struct Writer {
    policy: Option<Literals>,
    parts: Vec<Vec<u8>>,
    out: Vec<u8>,
}

impl Writer {
    fn group(&mut self, vs: &[Value], depth: usize) -> Result<(), Error> {
        if depth > 32 {
            return Err(Error::Limit);
        }
        // Address lists, namespace descriptions and multipart bodies
        // start with adjacent tuples. The next field needs a space.
        let mut tuples = self.policy.is_none() && depth != 0;
        for (i, v) in vs.iter().enumerate() {
            tuples &= matches!(v, Value::List(_));
            if i != 0 && !tuples {
                self.out.push(b' ');
            }
            match v {
                Value::Atom(s) => {
                    let mut reader = Reader {
                        rest: s.as_bytes(),
                        tokens: 1,
                        utf8: true,
                    };
                    reader.token()?;
                    if !reader.rest.is_empty() {
                        return Err(Error::Syntax);
                    }
                    self.out.extend_from_slice(s.as_bytes());
                }
                Value::Quoted(s) => {
                    self.out.push(b'"');
                    for c in s.bytes() {
                        if matches!(c, 0 | 10 | 13) {
                            return Err(Error::Syntax);
                        }
                        if c == b'"' || c == b'\\' {
                            self.out.push(b'\\');
                        }
                        self.out.push(c);
                    }
                    self.out.push(b'"');
                }
                Value::Literal(b) | Value::Binary(b) => {
                    if matches!(v, Value::Binary(_)) {
                        self.out.push(b'~');
                    } else if b.contains(&0) {
                        return Err(Error::Syntax);
                    }
                    self.literal(b);
                }
                Value::List(l) => {
                    self.out.push(b'(');
                    self.group(l, depth + 1)?;
                    self.out.push(b')');
                }
            }
        }
        Ok(())
    }

    fn literal(&mut self, b: &[u8]) {
        let plus = match self.policy {
            Some(Literals::Plus) => "+",
            Some(Literals::Minus) if b.len() <= 4096 => "+",
            _ => "",
        };
        self.out
            .extend_from_slice(format!("{{{}{plus}}}\r\n", b.len()).as_bytes());
        if self.policy.is_some() && plus.is_empty() {
            self.parts.push(core::mem::take(&mut self.out));
        }
        self.out.extend_from_slice(b);
    }
}
