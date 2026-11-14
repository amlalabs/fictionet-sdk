//! SIP: reading and writing Session Initiation Protocol messages, with no
//! I/O.
//!
//! `Message` implements `Wire`, and `Messages` decodes TCP message framing.
//! There is no transaction or dialog state machine, retransmission scheduler,
//! SIP server layer, authentication, or media transport.
//!
//! SIP is how VoIP phones, PBXs and proxies set up calls. A phone sends a
//! request such as INVITE, REGISTER or OPTIONS to a SIP URI like
//! `sip:bob@biloxi.com`, and the other side answers with a status such as
//! `180 Ringing` or `200 OK`. Messages look like HTTP: a start line, header
//! fields, a blank line and a body, which is usually an SDP offer. They go
//! over UDP or TCP, usually on port 5060. This module follows RFC 3261.
//!
//! Nothing here reads a socket. A world that plays a phone or a proxy reads
//! a UDP message with [`Message::read_datagram`]. Over TCP, it pushes bytes
//! into [`Stream<Messages>`](fictionet::stdlib::codec::Stream), which splits messages by
//! their Content-Length. Either way, it reads the headers it needs with
//! [`Message::vias`], [`Message::from`], [`Message::cseq`] and the others,
//! builds its answer (often with [`Message::reply`]), and sends the bytes
//! [`Wire::write`] produces. Bodies stay as bytes. Which users exist,
//! and whether a call is answered, is up to world code.
//!
//! Every reader checks lengths and characters, because the agent can send
//! any bytes it likes. Header values are read when asked for, so a message
//! with one malformed header can still be answered, as a real phone would.
//! Writers check what they write and return an error instead of bytes that
//! would not read back.
//!
//! SIP accepts only CRLF and writers always emit CRLF. Empty CRLF
//! keep-alive lines are skipped between messages. Lines exclude their
//! endings and are bounded by [`MAX_LINE`]. The whole head, including
//! endings, is bounded by [`MAX_HEAD`]; the header count by [`MAX_HEADERS`];
//! bodies by [`MAX_BODY`]. Stream messages, including bodiless responses,
//! require Content-Length (or compact `l`). No status overrides it.
//! [`Message::parse`] requires a length and refuses trailing bytes.
//! [`Message::read_datagram`] uses the rest of the datagram as the body
//! when no length is present, and discards bytes after a declared body.
//!
//! A malformed start line or unrelated header with a trusted message
//! boundary is an error item. An over-limit line, head, or body, or an
//! untrusted Content-Length is a stream error. Bare LF also ends the
//! stream because it cannot establish a SIP message boundary. Header-count
//! errors are items. The driver reports truncated input at EOF.
//! Bodies remain bytes; SDP belongs to [`fictionet::stdlib::protocols::sdp`].
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::protocols::sip::{Message, Uri};
//!
//! let datagram = b"OPTIONS sip:carol@chicago.com SIP/2.0\r\n\
//!     Via: SIP/2.0/UDP pc33.atlanta.com;branch=z9hG4bKhjhs8ass877\r\n\
//!     Max-Forwards: 70\r\n\
//!     To: <sip:carol@chicago.com>\r\n\
//!     From: Alice <sip:alice@atlanta.com>;tag=1928301774\r\n\
//!     Call-ID: a84b4c76e66710\r\n\
//!     CSeq: 63104 OPTIONS\r\n\
//!     Contact: <sip:alice@pc33.atlanta.com>\r\n\
//!     Accept: application/sdp\r\n\
//!     Content-Length: 0\r\n\r\n";
//! let request = Message::read_datagram(datagram).unwrap();
//! assert_eq!(request.method(), Some("OPTIONS"));
//! let uri = Uri::parse(request.request_uri().unwrap().as_bytes()).unwrap();
//! assert_eq!(uri.user.as_deref(), Some("carol"));
//! assert_eq!(request.from().unwrap().tag(), Some("1928301774"));
//! assert_eq!(request.cseq().unwrap().seq, 63104);
//!
//! // Carol's phone answers. The reply copies Via, From, To, Call-ID and CSeq.
//! let mut reply = request.reply(200, "OK");
//! reply.push_header("Allow", "INVITE, ACK, CANCEL, OPTIONS, BYE");
//! reply.push_header("Content-Length", "0");
//! let bytes = reply.to_bytes().unwrap();
//! assert!(bytes.starts_with(
//!     b"SIP/2.0 200 OK\r\nVia: SIP/2.0/UDP pc33.atlanta.com;branch=z9hG4bKhjhs8ass877\r\n"
//! ));
//! assert!(bytes.ends_with(b"Allow: INVITE, ACK, CANCEL, OPTIONS, BYE\r\nContent-Length: 0\r\n\r\n"));
//! assert_eq!(Message::parse(&bytes).unwrap().status(), Some(200));
//! ```

use fictionet::stdlib::codec::ascii::{
    self, is_sip_token_byte as is_token_byte, trim_ows_str as trim_ws,
};
use fictionet::stdlib::codec::head_body::{self, Header, Scanner};
use fictionet::stdlib::codec::{Decode, LineError, Step, Wire};

/// The port SIP servers listen on, for UDP and TCP.
pub const PORT: u16 = 5060;
/// The port SIP servers listen on for TLS.
pub const TLS_PORT: u16 = 5061;
/// The only protocol version this module reads and writes.
pub const VERSION: &str = "SIP/2.0";
/// The longest head a message may have: the start line, the header lines
/// and the blank line after them.
pub const MAX_HEAD: usize = 65_536;
/// The most content bytes in one codec start or header line, excluding CRLF.
pub const MAX_LINE: usize = MAX_HEAD - 2;
/// The longest body a message may carry.
pub const MAX_BODY: usize = 1_048_576;
/// The longest message: the longest head and the longest body.
pub const MAX_MESSAGE: usize = MAX_HEAD + MAX_BODY;
/// The most header fields one message may have, counting folded lines as
/// part of the field they continue.
pub const MAX_HEADERS: usize = 256;
/// The most comma-separated values one read may return.
pub const MAX_VALUES: usize = 256;
/// The most parameters a URI or a header value may have, and the most
/// headers a URI may have.
pub const MAX_PARAMS: usize = 64;

/// Compact header names and the full names they stand for. RFC 3261
/// section 7.3.3 defines c, e, f, i, k, l, m, s, t and v. The others come
/// from later RFCs.
const COMPACT: [(u8, &str); 19] = [
    (b'a', "Accept-Contact"),
    (b'b', "Referred-By"),
    (b'c', "Content-Type"),
    (b'd', "Request-Disposition"),
    (b'e', "Content-Encoding"),
    (b'f', "From"),
    (b'i', "Call-ID"),
    (b'j', "Reject-Contact"),
    (b'k', "Supported"),
    (b'l', "Content-Length"),
    (b'm', "Contact"),
    (b'o', "Event"),
    (b'r', "Refer-To"),
    (b's', "Subject"),
    (b't', "To"),
    (b'u', "Allow-Events"),
    (b'v', "Via"),
    (b'x', "Session-Expires"),
    (b'y', "Identity"),
];

/// The full name a compact header name stands for, such as `Via` for `v`,
/// in either case. Any other name comes back as it is.
pub fn full_name(name: &str) -> &str {
    if let [b] = name.as_bytes() {
        let b = b.to_ascii_lowercase();
        if let Some((_, full)) = COMPACT.iter().find(|(c, _)| *c == b) {
            return full;
        }
    }
    name
}

/// The compact form of a full header name, such as `v` for `Via`, if it
/// has one. Case does not matter.
pub fn compact_name(name: &str) -> Option<&'static str> {
    const LETTERS: &str = "abcdefijklmorstuvxy";
    let i = COMPACT
        .iter()
        .position(|(_, full)| full.eq_ignore_ascii_case(name))?;
    LETTERS.get(i..i + 1)
}

/// Whether two header names name the same field: equal but for case, or
/// one the compact form of the other.
pub fn same_name(a: &str, b: &str) -> bool {
    full_name(a).eq_ignore_ascii_case(full_name(b))
}

/// Why bytes are not a SIP message, or why a value cannot be read or
/// written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Input ended before a complete wire unit arrived.
    Incomplete,
    /// Bytes remain after the wire unit.
    Trailing,
    /// Writing would change a field or the body's framing.
    Unwritable,
    /// The head or the body is longer than [`MAX_HEAD`] or [`MAX_BODY`],
    /// or a header value to read or write is longer than [`MAX_HEAD`].
    TooLong,
    /// More header fields than [`MAX_HEADERS`], or more values than
    /// [`MAX_VALUES`].
    TooMany,
    /// A CR or LF in the head that is not part of a CRLF pair.
    LineEnding,
    /// The message head or header value is not UTF-8.
    Utf8,
    /// The request line or status line is malformed.
    StartLine,
    /// The start line is well formed, but its version is not SIP/2.0. A
    /// server answers this with 505.
    Version,
    /// A header line has no colon or a bad name, or the first one starts
    /// with a space, as if it continued a field before it.
    HeaderLine,
    /// A header value holds a control character.
    HeaderValue,
    /// A Content-Length is not a number, or there are two.
    ContentLength,
    /// A message has no Content-Length or compact `l`. Exact messages
    /// and streams require a length. RFC 3261 section 18.3 requires one
    /// over TCP.
    MissingContentLength,
    /// A header a read needs is absent. It names the header.
    Missing(&'static str),
    /// A header's value does not follow its grammar, or a header that may
    /// appear once appears twice. It names the header.
    HeaderSyntax(&'static str),
    /// A SIP URI is malformed.
    Uri,
}

fictionet::error_display!(Error, f, {
    Error::Incomplete => f.write_str("incomplete wire unit"),
    Error::Trailing => f.write_str("bytes after wire unit"),
    Error::Unwritable => f.write_str("value cannot be written without changing it"),
    Error::TooLong => write!(
        f,
        "head or header value over {MAX_HEAD} bytes or body over {MAX_BODY} bytes"
    ),
    Error::TooMany => write!(f, "over {MAX_HEADERS} headers or {MAX_VALUES} values"),
    Error::LineEnding => f.write_str("CR or LF outside a CRLF pair"),
    Error::Utf8 => f.write_str("head or header value is not UTF-8"),
    Error::StartLine => f.write_str("malformed request or status line"),
    Error::Version => f.write_str("version is not SIP/2.0"),
    Error::HeaderLine => f.write_str("malformed header line"),
    Error::HeaderValue => f.write_str("control character in a header value"),
    Error::ContentLength => f.write_str("bad Content-Length"),
    Error::MissingContentLength => f.write_str("no Content-Length"),
    Error::Missing(name) => write!(f, "no {name} header"),
    Error::HeaderSyntax(name) => write!(f, "malformed {name}"),
    Error::Uri => f.write_str("malformed SIP URI"),
});

/// The first line of a message: a request line or a status line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StartLine {
    /// A request: the `method` and the Request-URI, `uri`, as written.
    Request {
        /// The request method.
        method: String,
        /// The request URI as written.
        uri: String,
    },
    /// A response: the status `code`, 100 to 699, and the `reason` phrase.
    Status {
        /// The status code.
        code: u16,
        /// The reason phrase.
        reason: String,
    },
}

/// One SIP message: a start line, header fields in order, and a body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Message {
    /// The request line or status line.
    pub start: StartLine,
    /// The header fields, in the order they came.
    pub headers: Vec<Header>,
    /// The body's bytes, unread.
    pub body: Vec<u8>,
}

impl Message {
    /// A request with no headers and no body.
    pub fn request(method: &str, uri: &str) -> Message {
        Message {
            start: StartLine::Request {
                method: method.to_string(),
                uri: uri.to_string(),
            },
            headers: Vec::new(),
            body: Vec::new(),
        }
    }

    /// A response with no headers and no body.
    pub fn response(code: u16, reason: &str) -> Message {
        Message {
            start: StartLine::Status {
                code,
                reason: reason.to_string(),
            },
            headers: Vec::new(),
            body: Vec::new(),
        }
    }

    /// Reads one UDP datagram with CRLF lines, per RFC 3261 section 18.3.
    /// With Content-Length or compact `l`, the body is that many bytes;
    /// bytes after it are discarded. Without a length, the body is the
    /// rest of the datagram. Refuses malformed heads, duplicate lengths,
    /// incomplete heads or declared bodies, and heads, lines, bodies, or
    /// header counts over their named limits.
    ///
    /// This reader preserves the headers. To write a message received
    /// without Content-Length, set that header to the body length first.
    pub fn read_datagram(datagram: &[u8]) -> Result<Message, Error> {
        let mut scanner = Scanner::new(MAX_LINE, MAX_HEAD, true);
        let end = scanner
            .scan_head(datagram)
            .map_err(framing_error)?
            .ok_or(Error::Incomplete)?;
        let (mut message, length) = parse_head(datagram.get(..end).ok_or(Error::Incomplete)?)?;
        let rest = datagram.get(end..).ok_or(Error::Incomplete)?;
        let body = match length {
            Some(length) => rest.get(..length).ok_or(Error::Incomplete)?,
            None if rest.len() > MAX_BODY => return Err(Error::TooLong),
            None => rest,
        };
        message.body = body.to_vec();
        Ok(message)
    }

    /// The method, for a request.
    pub fn method(&self) -> Option<&str> {
        match &self.start {
            StartLine::Request { method, .. } => Some(method),
            StartLine::Status { .. } => None,
        }
    }

    /// The Request-URI as written, for a request. [`Uri::parse`] reads it
    /// when it is a SIP URI.
    pub fn request_uri(&self) -> Option<&str> {
        match &self.start {
            StartLine::Request { uri, .. } => Some(uri),
            StartLine::Status { .. } => None,
        }
    }

    /// The status code, for a response.
    pub fn status(&self) -> Option<u16> {
        match &self.start {
            StartLine::Status { code, .. } => Some(*code),
            StartLine::Request { .. } => None,
        }
    }

    /// The reason phrase, for a response.
    pub fn reason(&self) -> Option<&str> {
        match &self.start {
            StartLine::Status { reason, .. } => Some(reason),
            StartLine::Request { .. } => None,
        }
    }

    /// The headers named `name`, in order. Case does not matter, and a
    /// compact name matches its full name.
    pub fn headers_named<'a, 'n>(
        &'a self,
        name: &'n str,
    ) -> impl Iterator<Item = &'a Header> + use<'a, 'n> {
        self.headers
            .iter()
            .filter(move |h| same_name(&h.name, name))
    }

    /// The value of the first header named `name`.
    pub fn header(&self, name: &str) -> Option<&str> {
        self.headers_named(name).next().map(|h| h.value.as_str())
    }

    /// The comma-separated values of every header named `name`, in order,
    /// trimmed. Commas inside quoted strings and angle brackets do not
    /// split. RFC 3261 section 7.3.1 makes several headers with one name
    /// the same as one header listing their values. An unclosed quote or
    /// bracket is [`Error::HeaderSyntax`].
    pub fn values(&self, name: &str) -> Result<Vec<&str>, Error> {
        let mut out = Vec::new();
        for h in self.headers_named(name) {
            split_commas(&h.value, &mut out, "comma-separated value")?;
        }
        Ok(out)
    }

    /// Adds a header at the end.
    pub fn push_header(&mut self, name: &str, value: &str) {
        self.headers.push(Header::new(name, value));
    }

    /// Adds a header from a wire value. Refuses a failed value write or
    /// invalid UTF-8, and leaves the headers unchanged on error.
    /// The message writer checks the header name, text, and size limits.
    pub fn push_value(
        &mut self,
        name: &str,
        value: &impl Wire<WriteError = Error>,
    ) -> Result<(), Error> {
        let value = String::from_utf8(value.to_bytes()?).map_err(|_| Error::Utf8)?;
        self.headers.push(Header {
            name: name.to_string(),
            value,
        });
        Ok(())
    }

    /// Sets the header named `name` to `value`: the first one is changed
    /// and any others are removed. With none, it is added at the end.
    pub fn set_header(&mut self, name: &str, value: &str) {
        head_body::set_header(&mut self.headers, name, value, same_name);
    }

    /// Removes every header named `name`, and says how many there were.
    pub fn remove_header(&mut self, name: &str) -> usize {
        head_body::remove_header(&mut self.headers, name, same_name)
    }

    /// The Via headers' values, top one first. Each says where a request
    /// has been, and where its response goes back. A Via header with no
    /// value, or with an empty item in its list, is [`Error::HeaderSyntax`].
    pub fn vias(&self) -> Result<Vec<Via>, Error> {
        let mut parts = Vec::new();
        for h in self.headers_named("Via") {
            split_list(&h.value, &mut parts, "Via")?;
        }
        parts.into_iter().map(Via::read_value).collect()
    }

    /// The From header: who sent the request.
    pub fn from(&self) -> Result<NameAddr, Error> {
        NameAddr::read_value(self.single("From")?).map_err(|_| Error::HeaderSyntax("From"))
    }

    /// The To header: whom the request is for.
    pub fn to(&self) -> Result<NameAddr, Error> {
        NameAddr::read_value(self.single("To")?).map_err(|_| Error::HeaderSyntax("To"))
    }

    /// The Call-ID, the same in every message of a call: a word, or two
    /// words joined by `@` (RFC 3261 section 25.1). A word is printable
    /// ASCII but for `,`, `;`, `=`, `@`, `#`, `$`, `&`, `^` and `|`.
    pub fn call_id(&self) -> Result<&str, Error> {
        let v = self.single("Call-ID")?;
        let mut words = v.split('@');
        let first = words.next().unwrap_or("");
        let second = words.next();
        if !is_word(first) || second.is_some_and(|w| !is_word(w)) || words.next().is_some() {
            return Err(Error::HeaderSyntax("Call-ID"));
        }
        Ok(v)
    }

    /// The CSeq: a sequence number and the request's method.
    pub fn cseq(&self) -> Result<CSeq, Error> {
        CSeq::read_value(self.single("CSeq")?)
    }

    /// The Contact headers' addresses, or [`Contacts::All`] for `*`. With
    /// no Contact header, the list is empty. A Contact header with no
    /// value, or with an empty item in its list, is [`Error::HeaderSyntax`],
    /// since RFC 3261 gives it at least one and no empty ones.
    pub fn contacts(&self) -> Result<Contacts, Error> {
        let mut parts = Vec::new();
        for h in self.headers_named("Contact") {
            split_list(&h.value, &mut parts, "Contact")?;
        }
        Contacts::from_values(&parts)
    }

    /// The Content-Length, if the message has one. Two Content-Length
    /// headers are [`Error::ContentLength`], even if they agree, since RFC
    /// 3261 section 7.3.1 lets only list headers repeat.
    pub fn content_length(&self) -> Result<Option<usize>, Error> {
        let mut found = self.headers_named("Content-Length");
        let Some(h) = found.next() else {
            return Ok(None);
        };
        if found.next().is_some() {
            return Err(Error::ContentLength);
        }
        parse_content_length(&h.value).map(Some)
    }

    /// A response to this request, with its Via, From, To, Call-ID and CSeq
    /// headers copied in order, as RFC 3261 section 8.2.6.2 says. A 100
    /// copies Timestamp too, as section 8.2.6.1 says; adding a delay to it
    /// is up to the caller. Adding a tag to To, and a Contact or
    /// Record-Route, is up to the caller.
    pub fn reply(&self, code: u16, reason: &str) -> Message {
        let mut reply = Message::response(code, reason);
        const COPIED: [&str; 5] = ["Via", "From", "To", "Call-ID", "CSeq"];
        let copied = |h: &&Header| {
            COPIED.iter().any(|n| same_name(&h.name, n))
                || (code == 100 && same_name(&h.name, "Timestamp"))
        };
        reply.headers = self.headers.iter().filter(copied).cloned().collect();
        reply
    }

    /// The value of the one header named `name`.
    fn single(&self, name: &'static str) -> Result<&str, Error> {
        let mut found = self.headers_named(name);
        let h = found.next().ok_or(Error::Missing(name))?;
        if found.next().is_some() {
            return Err(Error::HeaderSyntax(name));
        }
        Ok(&h.value)
    }
}

/// Reads complete SIP units with bounded line and body framing.
///
/// Use with [`Stream<Messages>`](fictionet::stdlib::codec::Stream). Items are `Result<Message, Error>`.
/// A bad start line or header is an error item once a trusted body length
/// and the complete unit are available. Invalid lengths and byte limits
/// end the stream. Bare LF is a stream error: only CRLF ends SIP lines,
/// so framing cannot resume after it. Partial units return [`Step::Need`],
/// including at EOF. The driver reports truncation and returns stream
/// errors once.
///
/// [`Scanner`] scans incrementally; each head byte is scanned a fixed number
/// of times. The driver retains the whole unit, so
/// [`fictionet::stdlib::codec::Stream::with_next`] includes its head and body.
/// Capacity is [`MAX_MESSAGE`]; no input bytes are held in decoder state.
/// Body framing follows Content-Length automatically, from the headers.
/// Each call yields at most one unit and returns control to the caller.
///
/// ```
/// use fictionet::stdlib::{codec::{Stream, Wire}, protocols::sip::{Message, Messages}};
///
/// let bytes = b"SIP/2.0 200 OK\r\nContent-Length: 0\r\n\r\n";
/// let message = <Message as Wire>::parse(bytes)?;
/// let mut stream = Stream::new(Messages::new());
/// assert_eq!(stream.push(bytes), bytes.len());
/// assert_eq!(stream.next(), Some(Ok(Ok(message))));
/// stream.end();
/// assert_eq!(stream.next(), None);
/// # Ok::<(), fictionet::stdlib::protocols::sip::Error>(())
/// ```
pub struct Messages {
    scanner: Scanner,
}

impl core::fmt::Debug for Messages {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Messages")
            .field("scanner", &self.scanner)
            .finish_non_exhaustive()
    }
}

impl Default for Messages {
    fn default() -> Self {
        Self::new()
    }
}

impl Messages {
    /// Creates a decoder using [`MAX_LINE`], [`MAX_HEAD`], and [`MAX_BODY`].
    pub fn new() -> Self {
        Self {
            scanner: Scanner::new(MAX_LINE, MAX_HEAD, true),
        }
    }
}

impl Decode for Messages {
    type Item = Result<Message, Error>;
    type Error = Error;
    const NAME: &'static str = "SIP";

    fn capacity(&self) -> usize {
        MAX_MESSAGE
    }

    fn decode(&mut self, input: &[u8], _eof: bool) -> Result<Step<Self::Item>, Error> {
        if self.scanner.is_start() {
            let mut skip = 0usize;
            while input.get(skip..).is_some_and(|b| b.starts_with(b"\r\n")) {
                skip = skip.checked_add(2).ok_or(Error::TooLong)?;
            }
            if skip != 0 {
                self.scanner = Scanner::new(MAX_LINE, MAX_HEAD, true);
                return Ok(Step::Skip(skip));
            }
        }
        let Some((head, used)) = self.scanner.scan(input, frame_body_length, framing_error)? else {
            return Ok(Step::Need);
        };
        let body = &input[head..used];
        let message =
            parse_head(input.get(..head).ok_or(Error::TooLong)?).map(|(mut message, _)| {
                message.body = body.to_vec();
                message
            });
        Ok(Step::Item(message, used))
    }
}

// Find the length independently of message syntax. This lets a malformed
// start line or unrelated header be returned as an item at a known boundary.
// Only offsets and lengths survive Need; header strings are never cached.
fn frame_body_length(head: &[u8]) -> Result<usize, Error> {
    let mut lines = head
        .split(|&b| b == b'\n')
        .map(|line| line.strip_suffix(b"\r").unwrap_or(line));
    let _ = lines.next();
    head_body::content_length(
        lines,
        |name| name.eq_ignore_ascii_case(b"Content-Length") || name.eq_ignore_ascii_case(b"l"),
        parse_content_length,
        false,
        Error::ContentLength,
    )?
    .ok_or(Error::MissingContentLength)
}

#[inline]
fn framing_error(error: LineError) -> Error {
    match error {
        LineError::TooLong { .. } => Error::TooLong,
        _ => Error::LineEnding,
    }
}

fn read_wire(bytes: &[u8]) -> Result<Message, Error> {
    if bytes.len() > MAX_MESSAGE {
        return Err(Error::TooLong);
    }
    fictionet::stdlib::codec::decode_exact(
        Messages::new(),
        bytes,
        |e| e,
        |e| e,
        Error::Incomplete,
        Error::Trailing,
    )
}

impl Wire for Message {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one complete SIP message with CRLF lines. Leading CRLF
    /// keep-alives are skipped. Content-Length or compact `l` is required
    /// and selects the body, even for status 1xx, 204, and 304.
    /// Refuses missing or duplicate lengths, malformed or incomplete input,
    /// trailing bytes, and heads or bodies over their named limits.
    /// The canonical CRLF head must also fit [`MAX_HEAD`] and [`MAX_LINE`].
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let message = read_wire(bytes)?;
        message_size(&message)?;
        Ok(message)
    }

    /// Appends a CRLF message without changing any field. Leaves `out`
    /// unchanged on error. Content-Length fields are preserved, including
    /// spelling, position, and digits. Set them to match the body before
    /// writing. Values that need trimming or header injection are refused.
    /// A body length mismatch is [`Error::Unwritable`]. Refuses invalid
    /// methods, URIs, status codes outside 100 to 699, bad header names
    /// or controls, and heads, lines, bodies, or header counts over their
    /// named limits. Missing and duplicate Content-Length are refused.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let total = message_size(self)?;
        out.try_reserve(total).map_err(|_| Error::TooLong)?;
        match &self.start {
            StartLine::Request { method, uri } => {
                out.extend_from_slice(method.as_bytes());
                out.push(b' ');
                out.extend_from_slice(uri.as_bytes());
                out.push(b' ');
                out.extend_from_slice(VERSION.as_bytes());
            }
            StartLine::Status { code, reason } => {
                out.extend_from_slice(VERSION.as_bytes());
                out.extend_from_slice(format!(" {code} {reason}").as_bytes());
            }
        }
        out.extend_from_slice(b"\r\n");
        head_body::write_headers(&self.headers, out);
        out.extend_from_slice(&self.body);
        Ok(())
    }
}

fn message_size(message: &Message) -> Result<usize, Error> {
    let too_long = Error::TooLong;
    if message.body.len() > MAX_BODY {
        return Err(too_long);
    }
    if message.headers.len() > MAX_HEADERS {
        return Err(Error::TooMany);
    }
    // Count before formatting or copying caller-owned strings.
    let start = match &message.start {
        StartLine::Request { method, uri } => method
            .len()
            .checked_add(uri.len())
            .and_then(|n| n.checked_add(VERSION.len()))
            .and_then(|n| n.checked_add(2))
            .ok_or(too_long)?,
        StartLine::Status { code, reason } => {
            if !(100..=699).contains(code) {
                return Err(Error::StartLine);
            }
            reason
                .len()
                .checked_add(VERSION.len())
                .and_then(|n| n.checked_add(5))
                .ok_or(too_long)?
        }
    };
    let head = head_body::head_size(start, &message.headers, MAX_LINE, MAX_HEAD, too_long)?;
    let total = head.checked_add(message.body.len()).ok_or(too_long)?;
    match &message.start {
        StartLine::Request { method, uri } if !is_token(method) || !valid_uri_text(uri) => {
            return Err(Error::StartLine);
        }
        StartLine::Status { reason, .. } if !valid_value(reason) => return Err(Error::StartLine),
        _ => {}
    }
    for header in &message.headers {
        if !is_token(&header.name) {
            return Err(Error::HeaderLine);
        }
        if !valid_field(&header.value) {
            return Err(Error::HeaderValue);
        }
        if trim_ws(&header.value) != header.value {
            return Err(Error::Unwritable);
        }
    }
    let length = message
        .content_length()?
        .ok_or(Error::MissingContentLength)?;
    if length != message.body.len() {
        return Err(Error::Unwritable);
    }
    Ok(total)
}

/// A SIP URI's scheme.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scheme {
    /// `sip:`.
    Sip,
    /// `sips:`, which asks for TLS on every hop.
    Sips,
}

/// A parameter: `;name` or `;name=value`. In a header value, the value is
/// kept as written, so a quoted string keeps its quotes;
/// [`Param::unquoted`] reads it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Param {
    /// The parameter's name.
    pub name: String,
    /// The value after `=`, if there is one.
    pub value: Option<String>,
}

impl Param {
    /// A parameter with this name and value.
    pub fn new(name: &str, value: Option<&str>) -> Param {
        Param {
            name: name.to_string(),
            value: value.map(str::to_string),
        }
    }

    /// The value with quotes and backslash escapes taken out, if it has a
    /// value.
    pub fn unquoted(&self) -> Option<String> {
        self.value.as_deref().map(unquote)
    }
}

/// A SIP or SIPS URI (RFC 3261 section 19.1), such as
/// `sip:alice:secret@atlanta.com:5060;transport=tcp?subject=lunch`. Each
/// part is kept as written, so `%20` stays `%20`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Uri {
    /// `sip` or `sips`.
    pub scheme: Scheme,
    /// The user part, before `@`, if there is one.
    pub user: Option<String>,
    /// The password after the user and `:`. RFC 3261 advises against it.
    pub password: Option<String>,
    /// A host name, an IPv4 address, or an IPv6 address in brackets.
    pub host: String,
    /// The port, if one is given.
    pub port: Option<u16>,
    /// The URI parameters, such as `transport` and `lr`.
    pub params: Vec<Param>,
    /// The headers after `?`, as names and values.
    pub headers: Vec<(String, String)>,
}

impl Uri {
    /// A URI with this scheme and host, and nothing else.
    pub fn new(scheme: Scheme, host: &str) -> Uri {
        Uri {
            scheme,
            user: None,
            password: None,
            host: host.to_string(),
            port: None,
            params: Vec::new(),
            headers: Vec::new(),
        }
    }

    fn read_value(s: &str) -> Result<Uri, Error> {
        if s.len() > MAX_HEAD {
            return Err(Error::TooLong);
        }
        let colon = s.find(':').ok_or(Error::Uri)?;
        let scheme = match &s[..colon] {
            x if x.eq_ignore_ascii_case("sip") => Scheme::Sip,
            x if x.eq_ignore_ascii_case("sips") => Scheme::Sips,
            _ => return Err(Error::Uri),
        };
        let rest = &s[colon + 1..];
        let (userinfo, rest) = match rest.find('@') {
            Some(i) => (Some(&rest[..i]), &rest[i + 1..]),
            None => (None, rest),
        };
        let (user, password) = match userinfo {
            None => (None, None),
            Some(info) => {
                let (u, p) = match info.find(':') {
                    Some(i) => (&info[..i], Some(&info[i + 1..])),
                    None => (info, None),
                };
                if u.is_empty() || !escaped_ok(u, is_user_char) {
                    return Err(Error::Uri);
                }
                if p.is_some_and(|p| !escaped_ok(p, is_password_char)) {
                    return Err(Error::Uri);
                }
                (Some(u.to_string()), p.map(str::to_string))
            }
        };
        let (main, header_part) = match rest.find('?') {
            Some(i) => (&rest[..i], Some(&rest[i + 1..])),
            None => (rest, None),
        };
        let mut parts = main.split(';');
        let (host, port) = parse_hostport(parts.next().unwrap_or("")).ok_or(Error::Uri)?;
        let mut params = Vec::new();
        for p in parts {
            if params.len() >= MAX_PARAMS {
                return Err(Error::Uri);
            }
            let (name, value) = match p.find('=') {
                Some(i) => (&p[..i], Some(&p[i + 1..])),
                None => (p, None),
            };
            if !valid_uri_param(name, value)
                || params.iter().any(|q: &Param| uri_name_eq(&q.name, name))
            {
                return Err(Error::Uri);
            }
            params.push(Param::new(name, value));
        }
        let mut headers = Vec::new();
        if let Some(hp) = header_part {
            for item in hp.split('&') {
                if headers.len() >= MAX_PARAMS {
                    return Err(Error::Uri);
                }
                let i = item.find('=').ok_or(Error::Uri)?;
                let (name, value) = (&item[..i], &item[i + 1..]);
                if !valid_uri_header(name, value) {
                    return Err(Error::Uri);
                }
                headers.push((name.to_string(), value.to_string()));
            }
        }
        Ok(Uri {
            scheme,
            user,
            password,
            host,
            port,
            params,
            headers,
        })
    }

    fn format_value(&self) -> Result<String, Error> {
        if self.params.len() > MAX_PARAMS || self.headers.len() > MAX_PARAMS {
            return Err(Error::Uri);
        }
        let parts = [
            self.user.as_deref(),
            self.password.as_deref(),
            Some(self.host.as_str()),
        ];
        let params = self
            .params
            .iter()
            .flat_map(|p| [p.name.len(), p.value.as_deref().map_or(0, str::len)]);
        let headers = self.headers.iter().flat_map(|(n, v)| [n.len(), v.len()]);
        if !fits(
            parts
                .iter()
                .map(|p| p.map_or(0, str::len))
                .chain(params)
                .chain(headers),
        ) {
            return Err(Error::TooLong);
        }
        let mut out = String::from(match self.scheme {
            Scheme::Sip => "sip:",
            Scheme::Sips => "sips:",
        });
        match (&self.user, &self.password) {
            (Some(u), p) => {
                if u.is_empty() || !escaped_ok(u, is_user_char) {
                    return Err(Error::Uri);
                }
                out.push_str(u);
                if let Some(p) = p {
                    if !escaped_ok(p, is_password_char) {
                        return Err(Error::Uri);
                    }
                    out.push(':');
                    out.push_str(p);
                }
                out.push('@');
            }
            (None, Some(_)) => return Err(Error::Uri),
            (None, None) => {}
        }
        if !valid_host(&self.host) {
            return Err(Error::Uri);
        }
        out.push_str(&self.host);
        if let Some(port) = self.port {
            out.push_str(&format!(":{port}"));
        }
        for (i, p) in self.params.iter().enumerate() {
            if !valid_uri_param(&p.name, p.value.as_deref())
                || self.params[..i]
                    .iter()
                    .any(|q| uri_name_eq(&q.name, &p.name))
            {
                return Err(Error::Uri);
            }
            out.push(';');
            out.push_str(&p.name);
            if let Some(v) = &p.value {
                out.push('=');
                out.push_str(v);
            }
        }
        for (i, (name, value)) in self.headers.iter().enumerate() {
            if !valid_uri_header(name, value) {
                return Err(Error::Uri);
            }
            out.push(if i == 0 { '?' } else { '&' });
            out.push_str(name);
            out.push('=');
            out.push_str(value);
        }
        if out.len() > MAX_HEAD {
            return Err(Error::TooLong);
        }
        Ok(out)
    }

    /// The parameter named `name`, in any case. A `%` escape of a
    /// character that need not be escaped matches the character, so
    /// `%6C%72` is `lr` (RFC 3261 section 19.1.4).
    pub fn param(&self, name: &str) -> Option<&Param> {
        self.params.iter().find(|p| uri_name_eq(&p.name, name))
    }
}

/// A name and address, as in From, To and Contact:
/// `"Display Name" <sip:user@host>;tag=abc`. The URI is kept as written
/// and may have any scheme; [`NameAddr::sip_uri`] reads a SIP one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NameAddr {
    /// The display name, with quotes and escapes taken out. An empty one
    /// reads as `None`.
    pub display: Option<String>,
    /// The URI, as written.
    pub uri: String,
    /// The header parameters after the address, such as `tag`, `q` and
    /// `expires`.
    pub params: Vec<Param>,
}

impl NameAddr {
    /// An address with this URI and no display name or parameters.
    pub fn new(uri: &str) -> NameAddr {
        NameAddr {
            display: None,
            uri: uri.to_string(),
            params: Vec::new(),
        }
    }

    fn read_value(s: &str) -> Result<NameAddr, Error> {
        if s.len() > MAX_HEAD {
            return Err(Error::TooLong);
        }
        Self::parse_inner(s).ok_or(Error::HeaderSyntax("address"))
    }

    fn parse_inner(s: &str) -> Option<NameAddr> {
        if !valid_field(s) {
            return None;
        }
        let s = trim_ws(s);
        let b = s.as_bytes();
        let (display, uri, rest) = if b.first() == Some(&b'"') {
            let end = quoted_end(b, 0)?;
            let display = unquote(&s[..end]);
            let after = trim_ws(&s[end..]).strip_prefix('<')?;
            let close = after.find('>')?;
            (Some(display), &after[..close], &after[close + 1..])
        } else if let Some(lt) = s.find('<') {
            let words = &s[..lt];
            if !words.bytes().all(|c| is_token_byte(c) || is_ws(c)) {
                return None;
            }
            let mut display = String::with_capacity(words.len());
            for w in words.split([' ', '\t']).filter(|w| !w.is_empty()) {
                if !display.is_empty() {
                    display.push(' ');
                }
                display.push_str(w);
            }
            let after = &s[lt + 1..];
            let close = after.find('>')?;
            (Some(display), &after[..close], &after[close + 1..])
        } else {
            let end = s.find(';').unwrap_or(s.len());
            (None, trim_ws(&s[..end]), &s[end..])
        };
        if !valid_uri_text(uri) {
            return None;
        }
        let params = parse_gen_params(rest, false)?;
        let display = display.filter(|d| !d.is_empty());
        Some(NameAddr {
            display,
            uri: uri.to_string(),
            params,
        })
    }

    fn format_value(&self) -> Result<String, Error> {
        let bad = Error::HeaderSyntax("address");
        if !fits([self.raw_len()]) {
            return Err(Error::TooLong);
        }
        let mut out = String::new();
        if let Some(d) = self.display.as_deref().filter(|d| !d.is_empty()) {
            if d.contains(['\r', '\n']) {
                return Err(bad);
            }
            out.push('"');
            for c in d.chars() {
                if c == '"' || c == '\\' || (c.is_ascii_control() && c != '\t') {
                    out.push('\\');
                }
                out.push(c);
            }
            out.push_str("\" ");
        }
        if !valid_uri_text(&self.uri) {
            return Err(bad);
        }
        out.push('<');
        out.push_str(&self.uri);
        out.push('>');
        write_gen_params(&mut out, &self.params, false).ok_or(bad)?;
        if out.len() > MAX_HEAD {
            return Err(Error::TooLong);
        }
        Ok(out)
    }

    /// The length of the parts, before quotes and separators are added.
    fn raw_len(&self) -> usize {
        let params = self.params.iter().map(|p| {
            p.name
                .len()
                .saturating_add(p.value.as_deref().map_or(0, str::len))
        });
        let display = self.display.as_deref().map_or(0, str::len);
        params.fold(
            display.saturating_add(self.uri.len()),
            usize::saturating_add,
        )
    }

    /// The URI read as a SIP or SIPS URI.
    pub fn sip_uri(&self) -> Result<Uri, Error> {
        Uri::read_value(&self.uri)
    }

    /// The first parameter named `name`, in any case.
    pub fn param(&self, name: &str) -> Option<&Param> {
        self.params
            .iter()
            .find(|p| p.name.eq_ignore_ascii_case(name))
    }

    /// The `tag` parameter's value: half of what names a dialog.
    pub fn tag(&self) -> Option<&str> {
        self.param("tag")?.value.as_deref()
    }
}

/// The Contact header's values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Contacts {
    /// `*`: every binding, as in a REGISTER that removes them all.
    All,
    /// The addresses listed, which may be none.
    List(Vec<NameAddr>),
}

impl Contacts {
    fn from_values(parts: &[&str]) -> Result<Contacts, Error> {
        let bad = Error::HeaderSyntax("Contact");
        if parts.contains(&"*") {
            return if parts.len() == 1 {
                Ok(Contacts::All)
            } else {
                Err(bad)
            };
        }
        let read = |p: &&str| match NameAddr::read_value(p) {
            Ok(a) if contact_params_ok(&a) => Ok(a),
            Err(Error::TooLong) => Err(Error::TooLong),
            _ => Err(bad),
        };
        parts
            .iter()
            .map(read)
            .collect::<Result<_, _>>()
            .map(Contacts::List)
    }

    fn read_value(s: &str) -> Result<Contacts, Error> {
        if s.len() > MAX_HEAD {
            return Err(Error::TooLong);
        }
        let mut parts = Vec::new();
        split_list(s, &mut parts, "Contact")?;
        Contacts::from_values(&parts)
    }

    fn format_value(&self) -> Result<String, Error> {
        let bad = Error::HeaderSyntax("Contact");
        match self {
            Contacts::All => Ok("*".to_string()),
            Contacts::List(list) => {
                if list.is_empty() {
                    return Err(bad);
                }
                if list.len() > MAX_VALUES {
                    return Err(Error::TooMany);
                }
                if !fits(list.iter().map(NameAddr::raw_len)) {
                    return Err(Error::TooLong);
                }
                let mut out = String::new();
                for a in list {
                    if !contact_params_ok(a) {
                        return Err(bad);
                    }
                    let v = a
                        .format_value()
                        .map_err(|e| if e == Error::TooLong { e } else { bad })?;
                    if !out.is_empty() {
                        out.push_str(", ");
                    }
                    out.push_str(&v);
                    if out.len() > MAX_HEAD {
                        return Err(Error::TooLong);
                    }
                }
                Ok(out)
            }
        }
    }
}

/// One Via value: `SIP/2.0/UDP host:port;branch=z9hG4bK...`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Via {
    /// The transport, such as `UDP`, `TCP` or `TLS`, as written.
    pub transport: String,
    /// The host the sender gave: a name, an IPv4 address, or an IPv6
    /// address in brackets.
    pub host: String,
    /// The port, if one is given.
    pub port: Option<u16>,
    /// The parameters, such as `branch`, `received` and `rport`.
    pub params: Vec<Param>,
}

impl Via {
    /// A Via with this transport and host, and no port or parameters.
    pub fn new(transport: &str, host: &str) -> Via {
        Via {
            transport: transport.to_string(),
            host: host.to_string(),
            port: None,
            params: Vec::new(),
        }
    }

    fn read_value(s: &str) -> Result<Via, Error> {
        if s.len() > MAX_HEAD {
            return Err(Error::TooLong);
        }
        Self::parse_inner(s).ok_or(Error::HeaderSyntax("Via"))
    }

    fn parse_inner(s: &str) -> Option<Via> {
        if !valid_field(s) {
            return None;
        }
        let b = s.as_bytes();
        let mut i = skip_ws(b, 0);
        let mut words = [""; 3];
        for (n, word) in words.iter_mut().enumerate() {
            if n > 0 {
                i = skip_ws(b, i);
                if b.get(i) != Some(&b'/') {
                    return None;
                }
                i = skip_ws(b, i + 1);
            }
            let end = token_end(b, i);
            if end == i {
                return None;
            }
            *word = &s[i..end];
            i = end;
        }
        if !words[0].eq_ignore_ascii_case("SIP") || words[1] != "2.0" {
            return None;
        }
        let after = skip_ws(b, i);
        if after == i {
            return None;
        }
        i = after;
        let host_start = i;
        if b.get(i) == Some(&b'[') {
            i += s[i..].find(']')? + 1;
        } else {
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'-' || b[i] == b'.') {
                i += 1;
            }
        }
        let host = &s[host_start..i];
        if !valid_host(host) {
            return None;
        }
        let mut port = None;
        let j = skip_ws(b, i);
        if b.get(j) == Some(&b':') {
            let start = skip_ws(b, j + 1);
            let mut end = start;
            while end < b.len() && b[end].is_ascii_digit() {
                end += 1;
            }
            port = Some(parse_port(&s[start..end])?);
            i = end;
        }
        let params = parse_gen_params(&s[i..], true)?;
        Some(Via {
            transport: words[2].to_string(),
            host: host.to_string(),
            port,
            params,
        })
    }

    fn format_value(&self) -> Result<String, Error> {
        let bad = Error::HeaderSyntax("Via");
        let params = self.params.iter().map(|p| {
            p.name
                .len()
                .saturating_add(p.value.as_deref().map_or(0, str::len))
        });
        if !fits(
            [self.transport.len(), self.host.len()]
                .into_iter()
                .chain(params),
        ) {
            return Err(Error::TooLong);
        }
        if !is_token(&self.transport) || !valid_host(&self.host) {
            return Err(bad);
        }
        let mut out = format!("SIP/2.0/{} {}", self.transport, self.host);
        if let Some(port) = self.port {
            out.push_str(&format!(":{port}"));
        }
        write_gen_params(&mut out, &self.params, true).ok_or(bad)?;
        if out.len() > MAX_HEAD {
            return Err(Error::TooLong);
        }
        Ok(out)
    }

    /// The first parameter named `name`, in any case.
    pub fn param(&self, name: &str) -> Option<&Param> {
        self.params
            .iter()
            .find(|p| p.name.eq_ignore_ascii_case(name))
    }

    /// The `branch` parameter's value, which names the transaction. Since
    /// RFC 3261 it starts with `z9hG4bK`.
    pub fn branch(&self) -> Option<&str> {
        self.param("branch")?.value.as_deref()
    }
}

/// A CSeq value: `314159 INVITE`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CSeq {
    /// The sequence number. RFC 3261 section 8.1.1.5 says senders keep it
    /// below 2^31. [`Wire`] enforces this for parsing and writing.
    /// [`Message::cseq`] can inspect any 32-bit received number.
    pub seq: u32,
    /// The request's method.
    pub method: String,
}

impl CSeq {
    fn read_value(s: &str) -> Result<CSeq, Error> {
        if s.len() > MAX_HEAD {
            return Err(Error::TooLong);
        }
        let bad = Error::HeaderSyntax("CSeq");
        let s = trim_ws(s);
        let split = s.find([' ', '\t']).ok_or(bad)?;
        let (digits, method) = (&s[..split], trim_ws(&s[split..]));
        if digits.is_empty() || !digits.bytes().all(|d| d.is_ascii_digit()) || !is_token(method) {
            return Err(bad);
        }
        let seq = digits.bytes().try_fold(0u32, |n, d| {
            n.checked_mul(10)?.checked_add(u32::from(d - b'0'))
        });
        Ok(CSeq {
            seq: seq.ok_or(bad)?,
            method: method.to_string(),
        })
    }

    fn format_value(&self) -> Result<String, Error> {
        if self.method.len() > MAX_HEAD {
            return Err(Error::TooLong);
        }
        if !is_token(&self.method) || self.seq >= 1 << 31 {
            return Err(Error::HeaderSyntax("CSeq"));
        }
        let out = format!("{} {}", self.seq, self.method);
        if out.len() > MAX_HEAD {
            return Err(Error::TooLong);
        }
        Ok(out)
    }
}

/// Reads a head that ends with CRLF CRLF: the message with no body, and
/// its Content-Length.
fn parse_head(head: &[u8]) -> Result<(Message, Option<usize>), Error> {
    let text = std::str::from_utf8(head).map_err(|_| Error::Utf8)?;
    let text = text.strip_suffix("\r\n\r\n").ok_or(Error::Incomplete)?;
    let mut lines = text.split("\r\n");
    let first = lines.next().unwrap_or("");
    if first.contains(['\r', '\n']) {
        return Err(Error::LineEnding);
    }
    let start = parse_start_line(first)?;
    let mut headers: Vec<Header> = Vec::new();
    for line in lines {
        if line.contains(['\r', '\n']) {
            return Err(Error::LineEnding);
        }
        head_body::append_header_line(
            &mut headers,
            line,
            MAX_HEADERS,
            is_token,
            Error::HeaderLine,
            Error::TooMany,
        )?;
    }
    if !headers.iter().all(|h| valid_field(&h.value)) {
        return Err(Error::HeaderValue);
    }
    let message = Message {
        start,
        headers,
        body: Vec::new(),
    };
    let length = message.content_length()?;
    Ok((message, length))
}

fn parse_start_line(line: &str) -> Result<StartLine, Error> {
    if line
        .as_bytes()
        .get(..4)
        .is_some_and(|p| p.eq_ignore_ascii_case(b"SIP/"))
    {
        let (version, rest) = match line.find(' ') {
            Some(i) => (&line[..i], Some(&line[i + 1..])),
            None => (line, None),
        };
        if !is_sip_version(version) {
            return Err(Error::StartLine);
        }
        let rest = rest.ok_or(Error::StartLine)?;
        let (code, reason) = match rest.find(' ') {
            Some(i) => (&rest[..i], &rest[i + 1..]),
            None => (rest, ""),
        };
        if code.len() != 3 || !code.bytes().all(|d| d.is_ascii_digit()) || !valid_value(reason) {
            return Err(Error::StartLine);
        }
        let code = code.bytes().fold(0u16, |n, d| n * 10 + u16::from(d - b'0'));
        if !(100..=699).contains(&code) {
            return Err(Error::StartLine);
        }
        check_version(version)?;
        return Ok(StartLine::Status {
            code,
            reason: reason.to_string(),
        });
    }
    let mut parts = line.splitn(3, ' ');
    let (Some(method), Some(uri), Some(version)) = (parts.next(), parts.next(), parts.next())
    else {
        return Err(Error::StartLine);
    };
    if !is_token(method) || !valid_uri_text(uri) || !is_sip_version(version) {
        return Err(Error::StartLine);
    }
    check_version(version)?;
    Ok(StartLine::Request {
        method: method.to_string(),
        uri: uri.to_string(),
    })
}

/// Checks that a well-formed SIP-Version is SIP/2.0.
fn check_version(version: &str) -> Result<(), Error> {
    if version.eq_ignore_ascii_case(VERSION) {
        Ok(())
    } else {
        Err(Error::Version)
    }
}

/// Whether `s` is a SIP-Version: `SIP/`, digits, a dot and digits.
fn is_sip_version(s: &str) -> bool {
    let Some(rest) = s
        .get(4..)
        .filter(|_| s.as_bytes()[..4].eq_ignore_ascii_case(b"SIP/"))
    else {
        return false;
    };
    let digits = |d: &str| !d.is_empty() && d.bytes().all(|c| c.is_ascii_digit());
    rest.split_once('.')
        .is_some_and(|(major, minor)| digits(major) && digits(minor))
}

fn parse_content_length(v: &str) -> Result<usize, Error> {
    if v.is_empty() || !v.bytes().all(|d| d.is_ascii_digit()) {
        return Err(Error::ContentLength);
    }
    fictionet::stdlib::codec::ascii::decimal(v.as_bytes(), usize::MAX, MAX_BODY as u64)
        .map(|n| n as usize)
        .ok_or(Error::TooLong)
}

/// Adds the items of a list header's value to `out`, trimmed. An empty
/// value or an empty item is [`Error::HeaderSyntax`].
fn split_list<'a>(s: &'a str, out: &mut Vec<&'a str>, name: &'static str) -> Result<(), Error> {
    let before = out.len();
    split(s, out, name, true)?;
    if out[before..].iter().any(|i| i.is_empty()) {
        return Err(Error::HeaderSyntax(name));
    }
    Ok(())
}

/// Adds the comma-separated values in `s` to `out`, trimmed, skipping
/// empty ones.
fn split_commas<'a>(s: &'a str, out: &mut Vec<&'a str>, name: &'static str) -> Result<(), Error> {
    split(s, out, name, false)
}

/// Adds the comma-separated values in `s` to `out`, trimmed. Empty ones
/// are kept only if `keep_empty`.
fn split<'a>(
    s: &'a str,
    out: &mut Vec<&'a str>,
    name: &'static str,
    keep_empty: bool,
) -> Result<(), Error> {
    let b = s.as_bytes();
    let push = |part: &'a str, out: &mut Vec<&'a str>| {
        let part = trim_ws(part);
        if part.is_empty() && !keep_empty {
            return Ok(());
        }
        if out.len() >= MAX_VALUES {
            return Err(Error::TooMany);
        }
        out.push(part);
        Ok(())
    };
    let (mut start, mut i) = (0, 0);
    while i < b.len() {
        match b[i] {
            b'"' => {
                i = quoted_end(b, i).ok_or(Error::HeaderSyntax(name))?;
                continue;
            }
            b'<' => {
                i += s[i..].find('>').ok_or(Error::HeaderSyntax(name))? + 1;
                continue;
            }
            b',' => {
                push(&s[start..i], out)?;
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    push(&s[start..], out)
}

/// Reads header parameters: any number of `;name` or `;name=value`, with
/// spaces allowed around `;` and `=`. A value is a token, an IPv6
/// reference or a quoted string. In a Via, `received` may also hold an
/// IPv6 address with no brackets, as RFC 3261 section 25.1 writes it.
fn parse_gen_params(s: &str, via: bool) -> Option<Vec<Param>> {
    let b = s.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    loop {
        i = skip_ws(b, i);
        if i == b.len() {
            return Some(out);
        }
        if b[i] != b';' || out.len() >= MAX_PARAMS {
            return None;
        }
        i = skip_ws(b, i + 1);
        let end = token_end(b, i);
        if end == i {
            return None;
        }
        let name = &s[i..end];
        i = skip_ws(b, end);
        let mut value = None;
        if b.get(i) == Some(&b'=') {
            i = skip_ws(b, i + 1);
            let start = i;
            match b.get(i) {
                Some(b'"') => i = quoted_end(b, i)?,
                Some(b'[') => i += s[i..].find(']')? + 1,
                _ if via && name.eq_ignore_ascii_case("received") => {
                    while i < b.len() && (is_token_byte(b[i]) || b[i] == b':') {
                        i += 1;
                    }
                }
                _ => i = token_end(b, i),
            }
            let v = &s[start..i];
            if !valid_gen_value(name, v, via) {
                return None;
            }
            value = Some(v.to_string());
        }
        out.push(Param {
            name: name.to_string(),
            value,
        });
        if !params_ok(&out, via) {
            return None;
        }
    }
}

/// Writes header parameters, or `None` if one would not read back.
fn write_gen_params(out: &mut String, params: &[Param], via: bool) -> Option<()> {
    if params.len() > MAX_PARAMS || !params_ok(params, via) {
        return None;
    }
    for p in params {
        if !is_token(&p.name)
            || p.value
                .as_deref()
                .is_some_and(|v| !valid_gen_value(&p.name, v, via))
        {
            return None;
        }
        out.push(';');
        out.push_str(&p.name);
        if let Some(v) = &p.value {
            out.push('=');
            out.push_str(v);
        }
    }
    Some(())
}

/// Whether no name appears twice in header parameters (RFC 3261 section
/// 7.3.1), and the ones RFC 3261 section 25.1 names follow their grammar:
/// in a Via, `branch`, `ttl`, `maddr`, `received`, and `rport` from RFC
/// 3581; elsewhere, `tag`. A `received` may hold an IPv6 address in
/// brackets too, as many senders write it.
fn params_ok(params: &[Param], via: bool) -> bool {
    params.iter().enumerate().all(|(i, p)| {
        let is = |n: &str| p.name.eq_ignore_ascii_case(n);
        let v = p.value.as_deref();
        let ok = match via {
            true if is("branch") => v.is_some_and(is_token),
            true if is("ttl") => {
                v.is_some_and(|v| v.len() <= 3 && parse_port(v).is_some_and(|n| n <= 255))
            }
            true if is("maddr") => v.is_some_and(valid_host),
            true if is("received") => {
                v.is_some_and(|v| is_ipv4(v) || is_ipv6(v) || (v.starts_with('[') && valid_host(v)))
            }
            true if is("rport") => v.is_none_or(|v| parse_port(v).is_some()),
            false if is("tag") => v.is_some_and(is_token),
            _ => true,
        };
        ok && !params[..i]
            .iter()
            .any(|q| q.name.eq_ignore_ascii_case(&p.name))
    })
}

/// Whether a Contact address's `q` and `expires` follow RFC 3261 section
/// 25.1: a qvalue from 0 to 1 with up to three decimals, and a number of
/// seconds.
fn contact_params_ok(a: &NameAddr) -> bool {
    a.params.iter().all(|p| {
        let v = p.value.as_deref();
        if p.name.eq_ignore_ascii_case("q") {
            v.is_some_and(is_qvalue)
        } else if p.name.eq_ignore_ascii_case("expires") {
            v.is_some_and(|v| !v.is_empty() && v.bytes().all(|d| d.is_ascii_digit()))
        } else {
            true
        }
    })
}

/// Whether `v` is a qvalue: `0` with up to three decimals, or `1` with up
/// to three zeros after the dot.
fn is_qvalue(v: &str) -> bool {
    let (int, frac) = v.split_once('.').unwrap_or((v, ""));
    frac.len() <= 3
        && match int {
            "0" => frac.bytes().all(|d| d.is_ascii_digit()),
            "1" => frac.bytes().all(|d| d == b'0'),
            _ => false,
        }
}

/// Whether `v` is the value of the header parameter `name`: a token, an
/// IPv6 reference or a whole quoted string with no control characters.
/// In a Via, `received` may also be an IPv6 address with no brackets.
fn valid_gen_value(name: &str, v: &str, via: bool) -> bool {
    let b = v.as_bytes();
    match b.first() {
        Some(b'"') => quoted_end(b, 0) == Some(b.len()) && valid_field(v),
        Some(b'[') => valid_host(v),
        _ if is_token(v) => true,
        _ => via && name.eq_ignore_ascii_case("received") && is_ipv6(v),
    }
}

/// The index just past the quoted string that starts at `b[i]`, which is
/// `"`. A backslash must escape an ASCII character other than CR or LF.
fn quoted_end(b: &[u8], i: usize) -> Option<usize> {
    let mut j = i + 1;
    while j < b.len() {
        match b[j] {
            b'"' => return Some(j + 1),
            b'\\' => {
                let next = *b.get(j + 1)?;
                if !next.is_ascii() || next == b'\r' || next == b'\n' {
                    return None;
                }
                j += 2;
            }
            _ => j += 1,
        }
    }
    None
}

/// A quoted string's contents with its escapes taken out. Text that is
/// not quoted comes back as it is.
fn unquote(s: &str) -> String {
    let Some(inner) = s.strip_prefix('"').and_then(|r| r.strip_suffix('"')) else {
        return s.to_string();
    };
    let mut out = String::with_capacity(inner.len());
    let mut escaped = false;
    for c in inner.chars() {
        if escaped || c != '\\' {
            out.push(c);
            escaped = false;
        } else {
            escaped = true;
        }
    }
    out
}

fn parse_hostport(s: &str) -> Option<(String, Option<u16>)> {
    let (host, rest) = if s.starts_with('[') {
        let end = s.find(']')? + 1;
        (&s[..end], &s[end..])
    } else {
        match s.find(':') {
            Some(i) => (&s[..i], &s[i..]),
            None => (s, ""),
        }
    };
    if !valid_host(host) {
        return None;
    }
    let port = if rest.is_empty() {
        None
    } else {
        Some(parse_port(rest.strip_prefix(':')?)?)
    };
    Some((host.to_string(), port))
}

fn parse_port(s: &str) -> Option<u16> {
    if s.is_empty() || !s.bytes().all(|d| d.is_ascii_digit()) {
        return None;
    }
    s.bytes().try_fold(0u16, |n, d| {
        n.checked_mul(10)?.checked_add(u16::from(d - b'0'))
    })
}

/// Whether `s` is a host (RFC 3261 section 25.1): a host name, an IPv4
/// address, or an IPv6 address in brackets. A host name is labels of
/// letters, digits and inner `-`, joined by dots, perhaps with a dot at
/// the end. The last label starts with a letter.
fn valid_host(s: &str) -> bool {
    if let Some(inner) = s.strip_prefix('[').and_then(|r| r.strip_suffix(']')) {
        return is_ipv6(inner);
    }
    if is_ipv4(s) {
        return true;
    }
    let name = s.strip_suffix('.').unwrap_or(s);
    let label_ok = |l: &str| {
        let b = l.as_bytes();
        match (b.first(), b.last()) {
            (Some(f), Some(e)) => {
                f.is_ascii_alphanumeric()
                    && e.is_ascii_alphanumeric()
                    && b.iter().all(|c| c.is_ascii_alphanumeric() || *c == b'-')
            }
            _ => false,
        }
    };
    let top_ok = name
        .rsplit('.')
        .next()
        .is_some_and(|t| t.as_bytes().first().is_some_and(u8::is_ascii_alphabetic));
    name.split('.').all(label_ok) && top_ok
}

/// Whether `s` is an IPv6 address, as RFC 3261 section 25.1 writes it:
/// eight groups of one to four hex digits, or fewer around one `::`. The
/// last two groups may be an IPv4 address instead.
fn is_ipv6(s: &str) -> bool {
    let (sides, gap) = match s.split_once("::") {
        Some((head, tail)) => ([head, tail], true),
        None => ([s, ""], false),
    };
    let mut count = 0usize;
    for (n, side) in sides.iter().enumerate() {
        if side.is_empty() {
            continue;
        }
        let ends_address = if gap { n == 1 } else { n == 0 };
        let mut groups = side.split(':').peekable();
        while let Some(g) = groups.next() {
            if ends_address && groups.peek().is_none() && g.contains('.') {
                if !is_ipv4(g) {
                    return false;
                }
                count += 2;
            } else if (1..=4).contains(&g.len()) && g.bytes().all(|c| c.is_ascii_hexdigit()) {
                count += 1;
            } else {
                return false;
            }
            if count > 8 {
                return false;
            }
        }
    }
    if gap { count <= 7 } else { count == 8 }
}

/// Whether `s` is an IPv4 address: four numbers up to 255, with dots.
fn is_ipv4(s: &str) -> bool {
    let mut parts = 0;
    for p in s.split('.') {
        parts += 1;
        if parts > 4 || !(1..=3).contains(&p.len()) || !p.bytes().all(|c| c.is_ascii_digit()) {
            return false;
        }
        if p.bytes().fold(0u16, |n, d| n * 10 + u16::from(d - b'0')) > 255 {
            return false;
        }
    }
    parts == 4
}

/// Whether `s` is URI text a header or a request line can carry (RFC 3261
/// section 25.1): a SIP or SIPS URI that [`Uri::parse`] reads, or another
/// scheme, a colon, and at least one URI character or `%` escape.
fn valid_uri_text(s: &str) -> bool {
    let b = s.as_bytes();
    let Some(colon) = b.iter().position(|&c| c == b':') else {
        return false;
    };
    let scheme = &s[..colon];
    if scheme.eq_ignore_ascii_case("sip") || scheme.eq_ignore_ascii_case("sips") {
        return Uri::read_value(s).is_ok();
    }
    colon >= 1
        && b[0].is_ascii_alphabetic()
        && b[1..colon]
            .iter()
            .all(|&c| c.is_ascii_alphanumeric() || c == b'+' || c == b'-' || c == b'.')
        && colon + 1 < b.len()
        && escaped_ok(&s[colon + 1..], is_uri_char)
}

/// Whether `b` may stand in a URI as it is: reserved, unreserved, or a
/// bracket of an IPv6 reference.
fn is_uri_char(b: u8) -> bool {
    is_unreserved(b) || b";/?:@&=+$,[]".contains(&b)
}

/// Whether the sum of `lens` is at most [`MAX_HEAD`]. Writers check the
/// lengths of their parts with it before copying them.
fn fits(lens: impl IntoIterator<Item = usize>) -> bool {
    lens.into_iter()
        .try_fold(0usize, |total, n| {
            total.checked_add(n).filter(|&t| t <= MAX_HEAD)
        })
        .is_some()
}

/// The bytes of URI text with `%` escapes of unreserved characters taken
/// out and letters in lower case, for comparing names. Escapes of other
/// characters stay, with their hex digits in lower case.
fn uri_name_bytes(s: &str) -> impl Iterator<Item = u8> + '_ {
    let b = s.as_bytes();
    let mut i = 0;
    std::iter::from_fn(move || {
        let c = *b.get(i)?;
        if c == b'%'
            && let Some(d) = b
                .get(i + 1..i + 3)
                .filter(|h| h.iter().all(u8::is_ascii_hexdigit))
            && let Ok(d) = std::str::from_utf8(d)
            && let Ok(d) = u8::from_str_radix(d, 16)
            && is_unreserved(d)
        {
            i += 3;
            return Some(d.to_ascii_lowercase());
        }
        i += 1;
        Some(c.to_ascii_lowercase())
    })
}

/// Whether two URI parameter names are the same name.
fn uri_name_eq(a: &str, b: &str) -> bool {
    uri_name_bytes(a).eq(uri_name_bytes(b))
}

fn valid_uri_param(name: &str, value: Option<&str>) -> bool {
    !name.is_empty()
        && escaped_ok(name, is_param_char)
        && value.is_none_or(|v| !v.is_empty() && escaped_ok(v, is_param_char))
}

fn valid_uri_header(name: &str, value: &str) -> bool {
    !name.is_empty() && escaped_ok(name, is_header_char) && escaped_ok(value, is_header_char)
}

/// Whether every byte of `s` is allowed or is part of a `%` escape with
/// two hex digits.
fn escaped_ok(s: &str, allowed: fn(u8) -> bool) -> bool {
    ascii::is_percent_encoded(s.as_bytes(), allowed)
}

fn is_unreserved(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b"-_.!~*'()".contains(&b)
}

fn is_user_char(b: u8) -> bool {
    is_unreserved(b) || b"&=+$,;?/".contains(&b)
}

fn is_password_char(b: u8) -> bool {
    is_unreserved(b) || b"&=+$,".contains(&b)
}

fn is_param_char(b: u8) -> bool {
    is_unreserved(b) || b"[]/:&+$".contains(&b)
}

fn is_header_char(b: u8) -> bool {
    is_unreserved(b) || b"[]/?:+$".contains(&b)
}

/// Whether `s` is a Call-ID word.
fn is_word(s: &str) -> bool {
    !s.is_empty()
        && s.bytes()
            .all(|b| is_token_byte(b) || b"()<>:\\\"/[]?{}".contains(&b))
}

fn is_token(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(is_token_byte)
}

fn is_ws(b: u8) -> bool {
    b == b' ' || b == b'\t'
}

/// Whether `s` may be a reason phrase or a display name: no control
/// characters but tab.
fn valid_value(s: &str) -> bool {
    s.bytes().all(|b| b == b'\t' || (b >= 0x20 && b != 0x7f))
}

/// Whether `s` may be a header value: no control characters but tab, but
/// for one escaped by a backslash inside a quoted string. RFC 3261 section
/// 25.1 lets a quoted-pair escape any ASCII character but CR and LF.
fn valid_field(s: &str) -> bool {
    let b = s.as_bytes();
    let (mut i, mut quoted) = (0, false);
    while i < b.len() {
        let c = b[i];
        if quoted
            && c == b'\\'
            && b.get(i + 1)
                .is_some_and(|&n| n.is_ascii() && n != b'\r' && n != b'\n')
        {
            i += 2;
            continue;
        }
        if c == b'"' {
            quoted = !quoted;
        } else if c != b'\t' && (c < 0x20 || c == 0x7f) {
            return false;
        }
        i += 1;
    }
    true
}

fn skip_ws(b: &[u8], mut i: usize) -> usize {
    while i < b.len() && is_ws(b[i]) {
        i += 1;
    }
    i
}

fn token_end(b: &[u8], mut i: usize) -> usize {
    while i < b.len() && is_token_byte(b[i]) {
        i += 1;
    }
    i
}

// Header values share UTF-8, size, round-trip, and transactional checks.

fictionet::text_wire!(Error, MAX_HEAD,
    Uri,
    /// Reads a SIP or SIPS URI. The scheme may be in any case. Other
    /// schemes, such as `tel:`, are [`Error::Uri`], and so is a parameter
    /// name that appears twice (RFC 3261 section 19.1.1). Text over
    /// [`MAX_HEAD`] bytes is [`Error::TooLong`].
    parse,
    /// The URI as text. A part with a character its place does not allow,
    /// an empty user, a password with no user, a parameter name given
    /// twice, or more than [`MAX_PARAMS`] parameters or headers is
    /// [`Error::Uri`]. Text over [`MAX_HEAD`] bytes is [`Error::TooLong`].
    write
);

fictionet::text_wire!(Error, MAX_HEAD,
    NameAddr,
    /// Reads a name-addr (`Name <uri>;params`) or an addr-spec
    /// (`uri;params`). In the second form, everything after the first `;`
    /// is a header parameter, as RFC 3261 section 20 says. A parameter
    /// name given twice, or a `tag` that is not a token, is
    /// [`Error::HeaderSyntax`]. Text over [`MAX_HEAD`] bytes is
    /// [`Error::TooLong`].
    parse,
    /// The address as a header value: the display name quoted, the URI in
    /// angle brackets, then the parameters. In the display name, quotes,
    /// backslashes and control characters other than tab are escaped with
    /// a backslash. A CR or LF in the display name, a URI that does not
    /// follow its grammar, or a bad parameter is [`Error::HeaderSyntax`].
    /// Text over [`MAX_HEAD`] bytes is [`Error::TooLong`].
    write
);

fictionet::text_wire!(Error, MAX_HEAD,
    Contacts,
    /// Reads a Contact header's value: `*` or at least one address, with
    /// no empty items. A value over [`MAX_HEAD`] bytes is
    /// [`Error::TooLong`].
    parse,
    /// The value as a Contact header's value, the addresses separated by
    /// commas. An empty list is [`Error::HeaderSyntax`], since it would not
    /// read back; leave the header out instead. So is a bad address, or a
    /// `q` or `expires` that does not follow its grammar. More than
    /// [`MAX_VALUES`] addresses is [`Error::TooMany`], and text over
    /// [`MAX_HEAD`] bytes is [`Error::TooLong`].
    write
);

fictionet::text_wire!(Error, MAX_HEAD,
    Via,
    /// Reads one Via value. Spaces around the slashes and around the colon
    /// before the port are allowed, as RFC 3261 allows them. A parameter
    /// name given twice, or a `branch`, `ttl`, `maddr`, `received` or
    /// `rport` that does not follow its grammar, is [`Error::HeaderSyntax`].
    /// Text over [`MAX_HEAD`] bytes is [`Error::TooLong`].
    parse,
    /// The value as text. A transport that is not a token, a bad host or
    /// a bad parameter is [`Error::HeaderSyntax`]. Text over [`MAX_HEAD`]
    /// bytes is [`Error::TooLong`].
    write
);

fictionet::text_wire!(Error, MAX_HEAD,
    CSeq,
    /// Reads a CSeq value. Refuses sequence numbers of 2^31 or more;
    /// [`Message::cseq`] can inspect any 32-bit received number.
    /// Text over [`MAX_HEAD`] bytes is [`Error::TooLong`].
    parse,
    /// The value as text. A method that is not a token, or a sequence
    /// number of 2^31 or more, is [`Error::HeaderSyntax`]. Text over
    /// [`MAX_HEAD`] bytes is [`Error::TooLong`].
    write
);

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::{CSeq, Contacts, Error, Message, NameAddr};

    use fictionet::stdlib::codec::Wire;
    use fictionet::stdlib::test_support::assert_write;

    /// Checks parsed values and their public accessors.
    pub fn round_trip(message: &Message) {
        let _ = assert_write(message);
        if let Err(error) = message.to_bytes() {
            assert!(
                matches!(error, Error::TooLong | Error::TooMany),
                "{error:?} for {message:?}"
            );
            return;
        }
        if let Ok(vias) = message.vias() {
            for value in vias {
                let _ = assert_write(&value);
                value.to_bytes().unwrap();
            }
        }
        for read in [Message::from, Message::to] {
            if let Ok(value) = read(message) {
                let _ = assert_write(&value);
                value.to_bytes().unwrap();
            }
        }
        if let Ok(value) = message.cseq() {
            cseq_round_trip(&value);
        }
        if let Ok(value) = message.contacts() {
            let _ = assert_write(&value);
            if let Err(error) = value.to_bytes() {
                assert_eq!(value, Contacts::List(vec![]), "{error:?}");
            }
        }
        if let Some(uri) = message.request_uri()
            && let Ok(value) = NameAddr::new(uri).sip_uri()
        {
            let _ = assert_write(&value);
            value.to_bytes().unwrap();
            for param in &value.params {
                assert!(value.param(&param.name).is_some());
            }
        }
        if message.method().is_some() {
            let mut reply = message.reply(100, "Trying");
            reply.set_header("Content-Length", "0");
            let _ = assert_write(&reply);
            assert!(matches!(
                reply.to_bytes(),
                Ok(_) | Err(Error::TooLong | Error::TooMany)
            ));
        }
    }

    /// Checks parsed values and their public accessors.
    pub fn cseq_round_trip(value: &CSeq) {
        let _ = assert_write(value);
        if let Err(error) = value.to_bytes() {
            assert!(value.seq >= 1 << 31, "{error:?} for {value:?}");
        }
    }

    /// Checks a value read directly from text.
    pub fn text_value<
        T: Wire<ParseError = Error, WriteError = Error> + PartialEq + core::fmt::Debug,
    >(
        value: Result<T, Error>,
    ) {
        if let Ok(value) = value {
            let _ = assert_write(&value);
            assert!(
                matches!(value.to_bytes(), Ok(_) | Err(Error::TooLong)),
                "{value:?}"
            );
        }
    }
}

