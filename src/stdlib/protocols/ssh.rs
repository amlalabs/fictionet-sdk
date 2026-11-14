//! SSH wire codecs and an encrypted server transport, with no I/O.
//!
//! [`transport::Transport`] completes key exchange and authenticates encrypted
//! packets for real clients such as OpenSSH. [`auth`] and [`connection`] provide
//! the user authentication and multiplexed channel message codecs.
//!
//! SSH runs over TCP, usually on port 22. Each side first sends a line that
//! names its protocol version and software, such as
//! `SSH-2.0-OpenSSH_9.6`. A server may send other lines before it. After
//! that line, everything is a binary packet: a length, some padding and a
//! payload whose first byte says which message it is. The two sides then
//! trade KEXINIT messages to agree on algorithms, run a key exchange, and
//! send NEWKEYS. From then on the packets are encrypted. This module
//! follows RFC 4253 (the transport layer) and RFC 4251 (the data types).
//!
//! The top-level codecs cover the version line and the lines
//! before it, packet framing with the padding rules for the unencrypted
//! phase, the data types (byte, boolean, uint32, uint64, string, mpint and
//! name-list), and the messages DISCONNECT, IGNORE, UNIMPLEMENTED, DEBUG,
//! SERVICE_REQUEST, SERVICE_ACCEPT, KEXINIT and NEWKEYS. Use [`transport`]
//! for seeded cryptography, algorithm negotiation, encryption and rekeying.
//!
//! A plaintext server [layer](fictionet::stdlib::layer) over a byte stream
//! uses [`Events`] for the version exchange and numbered packets, or
//! `codec::Frames<Packet>` after the version exchange. It reads payloads with
//! [`Message::parse`] and builds replies with [`Identification::new`] and
//! [`Packet::from_message`]. Which algorithms the world offers, and what its
//! software line says, is up to world code.
//!
//! Every reader checks lengths and ranges, because the agent can send any
//! bytes it likes. Every buffer is bounded by a named limit, such as
//! [`MAX_PACKET`], [`MAX_BANNER_LINES`] and [`MAX_PAYLOAD`].
//!
//! ```
//! use fictionet::stdlib::codec::Frames;
//! use fictionet::stdlib::protocols::ssh::{Events, Event, Identification, KexInit, Message, Packet};
//! use fictionet::stdlib::codec::{Stream, Wire};
//!
//! // The world plays a server, and sends its own line first.
//! let ours = Identification::new("2.0", "OpenSSH_9.6", None).unwrap();
//! assert_eq!(ours.to_bytes().unwrap(), b"SSH-2.0-OpenSSH_9.6\r\n");
//!
//! // The client's line and its KEXINIT arrive in one read.
//! let theirs = KexInit {
//!     cookie: [7; 16],
//!     kex_algorithms: vec!["curve25519-sha256".to_string()],
//!     ..KexInit::default()
//! };
//! let mut bytes = b"SSH-2.0-paramiko_3.4.0\r\n".to_vec();
//! bytes.extend(Packet::from_message(&Message::KexInit(theirs.clone())).unwrap().to_bytes().unwrap());
//!
//! let mut stream = Stream::new(Events::new());
//! stream.push(&bytes);
//! let Some(Ok(Event::Version(client))) = stream.next() else { panic!() };
//! assert_eq!(client.software(), b"paramiko_3.4.0");
//! let Some(Ok(Event::Packet { sequence: 0, packet })) = stream.next() else { panic!() };
//! assert_eq!(Message::parse(&packet.payload), Ok(Message::KexInit(theirs.clone())));
//! assert!(stream.next().is_none());
//!
//! // The key exchange is the client's first choice the server also has.
//! let server = ["ecdh-sha2-nistp256".to_string(), "curve25519-sha256".to_string()];
//! assert_eq!(KexInit::choose(&theirs.kex_algorithms, &server), Some("curve25519-sha256"));
//!
//! // Packets are padded to a multiple of 8 bytes.
//! assert_eq!(Packet::new(vec![21]).to_bytes().unwrap().len(), 16);
//! ```

use fictionet::stdlib::codec::{
    Decode, Heap, HeapBound, Reader as ByteReader, Step, Truncated, Wire, most_list_places,
    most_places,
};

pub mod auth;
pub mod connection;
pub mod transport;

/// The TCP port SSH servers listen on.
pub const PORT: u16 = 22;
/// The longest version line, counting its CR LF.
pub const MAX_VERSION_LINE: usize = 255;
/// The longest line a server may send before its version line, counting
/// its line ending. RFC 4253 sets no limit, so this one is generous.
pub const MAX_BANNER_LINE: usize = 1024;
/// The most lines a [`Events`] reads before the version line.
pub const MAX_BANNER_LINES: usize = 1024;
/// The block size packets are padded to before encryption.
pub const BLOCK: usize = 8;
/// The fewest padding bytes a packet may carry.
pub const MIN_PADDING: u8 = 4;
/// The longest packet, counting its length field: RFC 4253 says every
/// implementation must handle this much.
pub const MAX_PACKET: usize = 35000;
/// The largest value of a packet's length field, which does not count
/// itself.
pub const MAX_PACKET_LENGTH: u32 = (MAX_PACKET - 4) as u32;
/// The longest payload a packet may carry.
pub const MAX_PAYLOAD: usize = 32768;
/// The shortest packet, counting its length field.
pub const MIN_PACKET: usize = 16;
/// The longest algorithm name or service name.
pub const MAX_NAME: usize = 64;
/// The longest name-list a KEXINIT can carry, in bytes: what is left of
/// the largest payload after the fixed fields and nine empty lists. RFC
/// 4253 sets no smaller limit. A writer shares this room among the ten
/// lists.
pub const MAX_NAME_LIST: usize = MAX_PAYLOAD - KEXINIT_FIXED;
/// The longest text, or language tag, a DISCONNECT or DEBUG message can
/// carry, in bytes: what is left of the largest payload after a DEBUG's
/// fixed fields. RFC 4253 sets no smaller limit. A writer shares this room
/// between the text and its language tag.
pub const MAX_TEXT: usize = MAX_PAYLOAD - DEBUG_FIXED;
/// The bytes of a KEXINIT that are not inside its name-lists.
const KEXINIT_FIXED: usize = 1 + 16 + 10 * 4 + 1 + 4;
/// The bytes of a DEBUG that are not inside its two strings.
const DEBUG_FIXED: usize = 1 + 1 + 4 + 4;
/// The bytes of a DISCONNECT that are not inside its two strings.
const DISCONNECT_FIXED: usize = 1 + 4 + 4 + 4;
/// The longest data an IGNORE message may carry: what is left of the
/// largest payload after the message number and the string length.
pub const MAX_DATA: usize = MAX_PAYLOAD - 5;

/// Message numbers this module reads and writes.
pub mod msg {
    /// End the connection with a reason.
    pub const DISCONNECT: u8 = 1;
    /// Data the peer ignores.
    pub const IGNORE: u8 = 2;
    /// The sequence number of an unsupported packet.
    pub const UNIMPLEMENTED: u8 = 3;
    /// A diagnostic message.
    pub const DEBUG: u8 = 4;
    /// Request an SSH service.
    pub const SERVICE_REQUEST: u8 = 5;
    /// Accept an SSH service.
    pub const SERVICE_ACCEPT: u8 = 6;
    /// Propose key exchange algorithms.
    pub const KEXINIT: u8 = 20;
    /// Activate the negotiated keys.
    pub const NEWKEYS: u8 = 21;
}

/// Why bytes are not SSH, or not the data or message expected, or why a
/// value cannot be written as it stands. After an error from [`Lines`],
/// [`codec::Frames<Packet>`](fictionet::stdlib::codec::Frames) or [`Events`] the stream cannot be read any further, and a
/// real peer closes the connection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A line ran past the length its [`Reading`] allows without
    /// ending.
    LineTooLong,
    /// A line before the packets held a NUL byte.
    Nul,
    /// A line began with `SSH-` and was not a well-formed version line.
    BadVersion,
    /// More than [`MAX_BANNER_LINES`] lines came before the version line.
    TooManyLines,
    /// A packet's length field was below 12, above [`MAX_PACKET_LENGTH`],
    /// or did not make the packet a multiple of [`BLOCK`] bytes.
    PacketLength(u32),
    /// A packet's padding length was below [`MIN_PADDING`] or left no room
    /// for the padding-length byte itself.
    Padding(u8),
    /// A packet's payload was longer than [`MAX_PAYLOAD`].
    PayloadTooLong(u32),
    /// The bytes ended before a line's LF, a whole binary packet, or a
    /// field.
    Truncated,
    /// Bytes follow the first line or packet, or the last field.
    Trailing,
    /// The payload was empty, so it had no message number.
    Empty,
    /// A string, text or name-list was longer than its limit, or a payload
    /// longer than [`MAX_PAYLOAD`].
    FieldTooLong,
    /// A text field was not UTF-8.
    Utf8,
    /// A name-list held an empty name, a name longer than [`MAX_NAME`], a
    /// name with a byte outside printable US-ASCII, or a name whose `@`
    /// is repeated or has no text on one side.
    Name,
    /// An mpint had a leading 0x00 or 0xff byte it did not need.
    Mpint,
    /// A field, variant, or length cannot be written without changing it.
    Unwritable,
}

fictionet::error_display!(Error, f, {
    Error::LineTooLong => f.write_str("line too long"),
    Error::Nul => f.write_str("NUL byte in a line"),
    Error::BadVersion => f.write_str("malformed SSH version line"),
    Error::TooManyLines => f.write_str("too many lines before the version line"),
    Error::PacketLength(n) => write!(f, "packet length {n} not allowed"),
    Error::Padding(n) => write!(f, "padding length {n} not allowed"),
    Error::PayloadTooLong(n) => write!(f, "payload of {n} bytes, over {MAX_PAYLOAD}"),
    Error::Truncated => f.write_str("SSH line, packet or field cut short"),
    Error::Trailing => f.write_str("bytes follow the SSH line, packet or last field"),
    Error::Empty => f.write_str("empty payload"),
    Error::FieldTooLong => f.write_str("field too long"),
    Error::Utf8 => f.write_str("text is not UTF-8"),
    Error::Name => f.write_str("malformed name-list"),
    Error::Mpint => f.write_str("mpint not in its shortest form"),
    Error::Unwritable => f.write_str("value cannot be written without changing it"),
});

/// The version line: `SSH-protoversion-softwareversion`, then optionally
/// a space and comments. A line is read into its parts by its form
/// alone: the protocol version runs from `SSH-` to the next minus sign,
/// the software version from there to the first space, and the comments
/// are the rest. Which lines a side takes is up to its [`VersionRules`];
/// [`Rfc4253`] takes those whose versions are printable US-ASCII with no
/// spaces or minus signs, as RFC 4253 section 4.2 asks, and
/// [`Identification::new`] makes only those. The parts are kept as the
/// bytes that came, which need not be UTF-8, and never hold CR, LF or
/// NUL. A line made with [`Identification::new`] fits in
/// [`MAX_VERSION_LINE`] bytes; a line read fits in what its reader
/// allowed ([`Reading`]). Either is written back as its text with CR LF
/// ([`Wire::write`] says when with LF alone).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Identification {
    /// The line's text, without its line ending.
    text: Vec<u8>,
    /// Where the minus sign after the protocol version is.
    dash: usize,
    /// Where the space before the comments is, if there is one.
    space: Option<usize>,
}

fictionet::heap_of! { Identification { text, dash, space } }

impl Identification {
    /// A version line that [`Rfc4253`] takes and that fits in
    /// [`MAX_VERSION_LINE`] bytes. Otherwise it gives
    /// [`Error::BadVersion`] or [`Error::LineTooLong`].
    pub fn new(
        proto: &str,
        software: &str,
        comments: Option<&str>,
    ) -> Result<Identification, Error> {
        if !version_part(proto.as_bytes()) || !version_part(software.as_bytes()) {
            return Err(Error::BadVersion);
        }
        // Everything is checked before anything is copied, so a long part
        // costs no allocation.
        if comments.is_some_and(|c| !line_text(c.as_bytes())) {
            return Err(Error::BadVersion);
        }
        let comments_len = comments.map_or(0, |c| c.len().saturating_add(1));
        let len = 4usize
            .saturating_add(proto.len())
            .saturating_add(1)
            .saturating_add(software.len())
            .saturating_add(comments_len);
        if len.saturating_add(2) > MAX_VERSION_LINE {
            return Err(Error::LineTooLong);
        }
        let mut text = Vec::with_capacity(len);
        text.extend_from_slice(b"SSH-");
        text.extend_from_slice(proto.as_bytes());
        text.push(b'-');
        text.extend_from_slice(software.as_bytes());
        if let Some(comments) = comments {
            text.push(b' ');
            text.extend_from_slice(comments.as_bytes());
        }
        Ok(Identification {
            text,
            dash: 4 + proto.len(),
            space: comments.map(|_| 5 + proto.len() + software.len()),
        })
    }

    /// Reads a version line's text, without its line ending, into its
    /// parts by its form alone. It refuses only what has no parts: text
    /// without `SSH-` and a minus sign after it, or with a CR, LF or NUL.
    /// How long the text may be is the reader's to say.
    fn parse_text(line: &[u8]) -> Result<Identification, Error> {
        let rest = line.strip_prefix(b"SSH-").ok_or(Error::BadVersion)?;
        let dash = 4 + rest
            .iter()
            .position(|&b| b == b'-')
            .ok_or(Error::BadVersion)?;
        if !line_text(line) {
            return Err(Error::BadVersion);
        }
        let space = line[dash + 1..]
            .iter()
            .position(|&b| b == b' ')
            .map(|at| dash + 1 + at);
        Ok(Identification {
            text: line.to_vec(),
            dash,
            space,
        })
    }

    /// The protocol version, such as `2.0`.
    pub fn proto(&self) -> &[u8] {
        &self.text[4..self.dash]
    }

    /// The software version, such as `OpenSSH_9.6`.
    pub fn software(&self) -> &[u8] {
        &self.text[self.dash + 1..self.space.unwrap_or(self.text.len())]
    }

    /// The comments after the software version, if there is a space.
    pub fn comments(&self) -> Option<&[u8]> {
        self.space.map(|space| &self.text[space + 1..])
    }

    /// The line's text, without its line ending: `SSH-`, the protocol
    /// version, a minus sign, the software version, and a space and the
    /// comments if there are any. This is what the exchange hash covers.
    pub fn text(&self) -> &[u8] {
        &self.text
    }

    /// Whether the peer speaks SSH 2: protocol `2.0`, or `1.99`, which old
    /// servers send to say they speak both 1 and 2.
    pub fn is_v2(&self) -> bool {
        self.proto() == b"2.0" || self.proto() == b"1.99"
    }

    /// The length of the line with CR LF.
    fn len(&self) -> usize {
        self.text.len() + 2
    }
}

/// Whether `b` holds no CR, LF or NUL, as a line's text must not.
fn line_text(b: &[u8]) -> bool {
    !b.iter().any(|&c| matches!(c, b'\r' | b'\n' | 0))
}

/// Whether `b` may be a protocol or software version under RFC 4253
/// section 4.2: not empty, and printable US-ASCII with no space or minus
/// sign.
fn version_part(b: &[u8]) -> bool {
    !b.is_empty() && b.iter().all(|&c| (0x21..=0x7e).contains(&c) && c != b'-')
}

/// Why a side turned a version line away.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The line is not one the rules can read.
    Malformed,
    /// The line names a protocol version this side does not speak.
    Unsupported,
    /// The rules turn this software away.
    TurnedAway,
}

/// Which version lines a side takes from its peer, how long a line it
/// reads, and how the line may end. A world playing a particular server
/// supplies that server's rules; [`Rfc4253`] is the standard's.
pub trait VersionRules: Send + Sync + 'static {
    /// Whether the peer's line is taken, or why not.
    fn check(&self, version: &Identification) -> Result<(), Refusal>;
    /// The most bytes of text a version line may hold before its line
    /// ending. A longer line is refused as [`Refusal::Malformed`] as soon
    /// as the byte past this arrives. A transport refuses rules whose
    /// line, with CR LF, would not fit in a packet's room
    /// ([`MAX_PACKET`] and 16 bytes).
    fn longest(&self) -> usize;
    /// How many CRs may come between the text and the LF. The text ends
    /// at the first CR, and a line is refused as [`Refusal::Malformed`]
    /// as soon as a byte arrives after it that these do not allow.
    fn carriage_returns(&self) -> CarriageReturns;
}

/// How many CRs may come between a version line's text and its LF.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum CarriageReturns {
    /// One at most: RFC 4253 section 4.2 ends a line with CR LF, and asks
    /// that a line ending in LF alone be taken from old software.
    #[default]
    One,
    /// Any number, each dropped as it comes.
    Any,
}

/// RFC 4253's rules: both versions printable US-ASCII with no spaces or
/// minus signs (section 4.2), and protocol `2.0`, or `1.99` from an old
/// side that speaks both 1 and 2 (section 5.1). A line holds at most
/// [`MAX_VERSION_LINE`] bytes with its CR LF, and ends in CR LF or LF.
#[derive(Clone, Copy, Debug, Default)]
pub struct Rfc4253;

impl VersionRules for Rfc4253 {
    fn check(&self, version: &Identification) -> Result<(), Refusal> {
        if !version_part(version.proto()) || !version_part(version.software()) {
            return Err(Refusal::Malformed);
        }
        if !version.is_v2() {
            return Err(Refusal::Unsupported);
        }
        Ok(())
    }

    fn longest(&self) -> usize {
        MAX_VERSION_LINE - 2
    }

    fn carriage_returns(&self) -> CarriageReturns {
        CarriageReturns::One
    }
}

/// One line read before the packets start.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Line {
    /// A line that does not begin with `SSH-`, without its line ending. A
    /// server may send these before its version line. A client may not,
    /// so a world playing a server can treat one as an error.
    Banner(Vec<u8>),
    /// The version line.
    Version(Identification),
}

/// Whose lines a [`Lines`] reads, which decides what may come before the
/// version line, how long a line may be and how it may end.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Reading {
    /// A server's: lines of text may come before its version line (RFC
    /// 4253 section 4.2). A line holds at most [`MAX_BANNER_LINE`] bytes,
    /// and a version line at most [`MAX_VERSION_LINE`], each with its line
    /// ending.
    #[default]
    Server,
    /// A client's: its version line, with nothing before it, read as its
    /// peer's [`VersionRules`] say. The text ends at the first CR or LF,
    /// and holds at most `longest` bytes. A line that is not a version
    /// line, or a byte after the CR that `returns` does not allow, is
    /// refused as soon as it comes.
    Client {
        /// The most bytes of text before the line ending.
        longest: usize,
        /// How many CRs may come before the LF.
        returns: CarriageReturns,
    },
}

impl Reading {
    /// A client's line, read as `rules` say.
    pub fn client(rules: &dyn VersionRules) -> Self {
        Reading::Client {
            longest: rules.longest(),
            returns: rules.carriage_returns(),
        }
    }
}

/// Reads a server's line at the start of `b`. It returns `Ok(None)` if `b`
/// holds only part of one, and otherwise the line and how many bytes of
/// `b` it took. A line ends at LF. A CR before the LF is dropped, and a
/// line ending in LF alone is accepted, as RFC 4253 suggests for old
/// software. Errors are found as soon as the bytes that cause them
/// arrive, so the result does not depend on how the stream was split.
fn parse_line(
    b: &[u8],
    scanned: &mut usize,
    inspected: &mut usize,
) -> Result<Option<(Line, usize)>, Error> {
    let limit = if b.starts_with(b"SSH-") {
        MAX_VERSION_LINE
    } else {
        MAX_BANNER_LINE
    };
    for (i, &c) in b.iter().enumerate().skip(*scanned) {
        *inspected = inspected.saturating_add(1);
        let len = i + 1;
        *scanned = len;
        if c == 0 {
            return Err(Error::Nul);
        }
        if c == b'\n' {
            let text = &b[..i];
            let text = text.strip_suffix(b"\r").unwrap_or(text);
            let line = if text.starts_with(b"SSH-") {
                Line::Version(Identification::parse_text(text)?)
            } else {
                Line::Banner(text.to_vec())
            };
            return Ok(Some((line, len)));
        }
        if len >= limit {
            return Err(Error::LineTooLong);
        }
    }
    Ok(None)
}

/// A client's version line whose text has ended, or why it is refused
/// once its line ends.
type Ended = Result<Identification, Error>;

/// A client's version line, its text read from the start of `b` up to
/// its first CR or LF: the line, or why it is refused, and how many bytes
/// of `b` it took with that CR or LF. `Ok(None)` if `b` holds no CR or LF
/// yet. Text past `longest` bytes, and NUL, are refused as soon as they
/// arrive.
fn client_text(
    b: &[u8],
    scanned: &mut usize,
    inspected: &mut usize,
    longest: usize,
) -> Result<Option<(Ended, usize)>, Error> {
    for (i, &c) in b.iter().enumerate().skip(*scanned) {
        *inspected = inspected.saturating_add(1);
        *scanned = i + 1;
        match c {
            0 => return Err(Error::Nul),
            b'\r' | b'\n' => {
                let text = &b[..i];
                let line = if text.starts_with(b"SSH-") {
                    Identification::parse_text(text)
                } else {
                    Err(Error::BadVersion)
                };
                return Ok(Some((line, i + 1)));
            }
            _ if i >= longest => return Err(Error::LineTooLong),
            _ => {}
        }
    }
    Ok(None)
}

impl Wire for Identification {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one complete identification line into its parts by its form.
    /// Refuses banners, a line with no parts, excess length, truncation,
    /// and bytes after the line ending. Which lines to take is a
    /// [`VersionRules`]'s to say.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        match Line::parse(bytes)? {
            Line::Version(id) => Ok(id),
            Line::Banner(_) => Err(Error::BadVersion),
        }
    }

    /// Appends the identification with CR LF, or with LF alone when the
    /// line is longer than [`MAX_VERSION_LINE`] with CR LF, as a line
    /// read with LF alone can be. Refuses allocation failure.
    /// Construction already checks its fields and length.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        out.try_reserve_exact(self.len())
            .map_err(|_| Error::Unwritable)?;
        out.extend_from_slice(&self.text);
        out.extend_from_slice(if self.len() <= MAX_VERSION_LINE {
            b"\r\n"
        } else {
            b"\n"
        });
        Ok(())
    }
}

impl Wire for Line {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one line. Accepts LF or CR LF. Refuses NUL, invalid
    /// identification fields, excess length, truncation, and trailing bytes.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        match parse_line(bytes, &mut 0, &mut 0)? {
            Some((line, used)) if used == bytes.len() => Ok(line),
            Some(_) => Err(Error::Trailing),
            None => Err(Error::Truncated),
        }
    }

    /// Appends one line. Refuses LF or NUL inside a banner, an `SSH-` banner,
    /// and lengths over the line limit. Uses LF alone for a full-length banner.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        match self {
            Self::Version(id) => id.write(out),
            Self::Banner(text) => {
                if text.len() >= MAX_BANNER_LINE
                    || text.starts_with(b"SSH-")
                    || text.iter().any(|b| matches!(b, 0 | b'\n'))
                {
                    return Err(Error::Unwritable);
                }
                let ending: &[u8] = if text.len() + 2 <= MAX_BANNER_LINE {
                    b"\r\n"
                } else if text.last() != Some(&b'\r') {
                    b"\n"
                } else {
                    return Err(Error::Unwritable);
                };
                out.try_reserve_exact(text.len() + ending.len())
                    .map_err(|_| Error::Unwritable)?;
                out.extend_from_slice(text);
                out.extend_from_slice(ending);
                Ok(())
            }
        }
    }
}

/// Reads lines before the SSH binary transport starts, retaining its scan progress.
#[derive(Clone, Debug, Default)]
pub struct Lines {
    scanned: usize,
    /// Bytes inspected for line delimiters, including repeated visits.
    inspected: usize,
    reading: Reading,
    /// A client's line whose text ended at a CR, taken from the input,
    /// or why it is refused, until its LF comes.
    ended: Option<Ended>,
}

impl Lines {
    /// Starts at the beginning of a server's line.
    pub fn new() -> Self {
        Self::default()
    }

    /// Starts at the beginning of a line `reading` says whose it is.
    pub fn reading(reading: Reading) -> Self {
        Self {
            reading,
            ..Self::default()
        }
    }
}

impl Decode for Lines {
    type Item = Line;
    type Error = Error;
    const NAME: &'static str = "SSH lines";
    fn capacity(&self) -> usize {
        match self.reading {
            Reading::Server => MAX_BANNER_LINE,
            Reading::Client { longest, .. } => longest.saturating_add(2),
        }
    }
    fn held(&self) -> usize {
        match &self.ended {
            Some(Ok(version)) => version.heap(),
            _ => 0,
        }
    }
    fn decode(&mut self, input: &[u8], _eof: bool) -> Result<Step<Line>, Error> {
        let (longest, returns) = match self.reading {
            Reading::Server => {
                let result = parse_line(input, &mut self.scanned, &mut self.inspected);
                if !matches!(result, Ok(None)) {
                    self.scanned = 0;
                }
                return Ok(match result? {
                    Some((line, used)) => Step::Item(line, used),
                    None => Step::Need,
                });
            }
            Reading::Client { longest, returns } => (longest, returns),
        };
        let (line, used) = match self.ended.take() {
            Some(line) => (line, 0),
            None => {
                let result = client_text(input, &mut self.scanned, &mut self.inspected, longest);
                if !matches!(result, Ok(None)) {
                    self.scanned = 0;
                }
                match result? {
                    None => return Ok(Step::Need),
                    Some((line, used)) if input[used - 1] == b'\n' => {
                        return Ok(Step::Item(Line::Version(line?), used));
                    }
                    Some(ended) => ended,
                }
            }
        };
        // The text has ended at a CR: the CRs `returns` allows are
        // dropped, then only the LF may come.
        let rest = &input[used..];
        let returns = match returns {
            CarriageReturns::One => 0,
            CarriageReturns::Any => rest.iter().take_while(|&&c| c == b'\r').count(),
        };
        let next = rest.get(returns);
        self.inspected = self
            .inspected
            .saturating_add(returns + usize::from(next.is_some()));
        match next {
            Some(b'\n') => Ok(Step::Item(Line::Version(line?), used + returns + 1)),
            Some(_) => Err(Error::BadVersion),
            // What has come is taken, and the line kept until its LF, so
            // CRs, which hold nothing, need no room however many come.
            None => {
                self.ended = Some(line);
                Ok(match used + returns {
                    0 => Step::Need,
                    taken => Step::Skip(taken),
                })
            }
        }
    }
}

/// One binary packet, unencrypted and with no MAC: the payload and the
/// padding after it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Packet {
    /// The message: its number, then its fields.
    pub payload: Vec<u8>,
    /// The padding bytes. RFC 4253 asks for random ones. This module has
    /// no randomness, so a world that wants them supplies them.
    pub padding: Vec<u8>,
}

impl Packet {
    /// Creates a packet with the least allowed zero padding. An oversized
    /// payload stays intact and will be refused by its writer.
    pub fn new(payload: Vec<u8>) -> Packet {
        let padding = usize::from(MIN_PADDING)
            + (BLOCK - (5 + payload.len() % BLOCK + usize::from(MIN_PADDING)) % BLOCK) % BLOCK;
        Packet {
            payload,
            padding: vec![0; padding],
        }
    }

    /// Builds a packet around a message. Refuses values its message writer refuses.
    pub fn from_message(message: &Message) -> Result<Self, Error> {
        Ok(Self::new(message.to_bytes()?))
    }

    /// Reads the packet at the start of `b`. It returns `Ok(None)` if `b`
    /// holds only part of one, and otherwise the packet and how many bytes
    /// of `b` it took. A bad length is known from the first 4 bytes, and a
    /// bad padding length from the fifth.
    fn parse_prefix(b: &[u8]) -> Result<Option<(Packet, usize)>, Error> {
        let Some(head) = b.get(..4) else {
            return Ok(None);
        };
        let length = u32::from_be_bytes([head[0], head[1], head[2], head[3]]);
        if length < (MIN_PACKET - 4) as u32
            || length > MAX_PACKET_LENGTH
            || !(length as usize + 4).is_multiple_of(BLOCK)
        {
            return Err(Error::PacketLength(length));
        }
        let Some(&pad) = b.get(4) else {
            return Ok(None);
        };
        if pad < MIN_PADDING || u32::from(pad) >= length {
            return Err(Error::Padding(pad));
        }
        let payload_len = length - 1 - u32::from(pad);
        if payload_len as usize > MAX_PAYLOAD {
            return Err(Error::PayloadTooLong(payload_len));
        }
        let end = 4 + length as usize;
        let Some(body) = b.get(5..end) else {
            return Ok(None);
        };
        let (payload, padding) = body.split_at(payload_len as usize);
        Ok(Some((
            Packet {
                payload: payload.to_vec(),
                padding: padding.to_vec(),
            },
            end,
        )))
    }
}

impl Wire for Packet {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one binary packet. Refuses invalid length or padding,
    /// excess payload, truncation, and trailing bytes.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        match Packet::parse_prefix(bytes)? {
            Some((packet, used)) if used == bytes.len() => Ok(packet),
            Some(_) => Err(Error::Trailing),
            None => Err(Error::Truncated),
        }
    }

    /// Appends the packet with its exact padding. Refuses padding outside
    /// 4 to 255 bytes, a total not divisible by 8, and oversized payloads.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let pad = u8::try_from(self.padding.len()).map_err(|_| Error::Unwritable)?;
        let total = 5usize
            .checked_add(self.payload.len())
            .and_then(|n| n.checked_add(self.padding.len()))
            .ok_or(Error::Unwritable)?;
        if self.payload.len() > MAX_PAYLOAD
            || pad < MIN_PADDING
            || !(MIN_PACKET..=MAX_PACKET).contains(&total)
            || !total.is_multiple_of(BLOCK)
        {
            return Err(Error::Unwritable);
        }
        let length = u32::try_from(total.saturating_sub(4)).map_err(|_| Error::Unwritable)?;
        out.try_reserve_exact(total)
            .map_err(|_| Error::Unwritable)?;
        out.extend_from_slice(&length.to_be_bytes());
        out.push(pad);
        out.extend_from_slice(&self.payload);
        out.extend_from_slice(&self.padding);
        Ok(())
    }
}

fictionet::prefixed! {
    /// Reads cleartext binary packets after the SSH version exchange.
    ///
    /// This decoder owns no input. Its capacity is the configured packet
    /// limit, including the length field. Oversized packets are refused from
    /// their four-byte length. Partial packets return [`Step::Need`], including
    /// at EOF, so [`fictionet::stdlib::codec::Stream`] reports truncation.
    /// Use [`Lines`] or [`Events`] for the bounded version exchange.
    /// Stop using this framer when keys take effect. It performs no encryption
    /// or MAC processing. Payload messages are parsed separately by [`Message::parse`].
    Packet => (Packet, Error, usize);
    name = "SSH cleartext packets";
    default { MAX_PACKET }
    normalize(limit) { limit.clamp(MIN_PACKET, MAX_PACKET) }
    capacity(limit) { *limit }

    #[inline]
    fn parse_prefix(
        input: &[u8],
        limit: &Self::Limit,
    ) -> Result<Option<(Self::Item, usize)>, Self::Error> {
        let limit = *limit;
        if let Some(&[a, b, c, d]) = input.get(..4) {
            let length = u32::from_be_bytes([a, b, c, d]);
            let total = usize::try_from(length).ok().and_then(|n| n.checked_add(4));
            if total.is_none_or(|n| n > limit) {
                return Err(Error::PacketLength(length));
            }
        }
        Packet::parse_prefix(input)
    }
}

/// What a [`Events`] finds in the stream.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Event {
    /// A line before the version line, without its line ending.
    Banner(Vec<u8>),
    /// The version line. Packets follow it.
    Version(Identification),
    /// A binary packet.
    Packet {
        /// The packet's sequence number: how many packets came before it,
        /// wrapping at 2^32. UNIMPLEMENTED names a packet by this number.
        sequence: u32,
        /// The packet.
        packet: Packet,
    },
}

/// Reads the version exchange, then binary packets with sequence numbers.
/// The decoder retains counters only. Its input capacity is [`MAX_PACKET`].
/// Stop at NEWKEYS before encryption takes effect.
#[derive(Clone, Debug, Default)]
pub struct Events {
    lines: Lines,
    count: usize,
    packets: bool,
    sequence: u32,
}

impl Events {
    /// Starts with the version exchange.
    pub fn new() -> Self {
        Self::default()
    }
    /// Starts after a version exchange already handled by the caller.
    pub fn after_version() -> Self {
        Self {
            packets: true,
            ..Self::default()
        }
    }
    /// Whether the identification has been read, so packets come next.
    pub fn in_packets(&self) -> bool {
        self.packets
    }
    /// The sequence number of the next binary packet.
    pub fn next_sequence(&self) -> u32 {
        self.sequence
    }
}

impl Decode for Events {
    type Item = Event;
    type Error = Error;
    const NAME: &'static str = "SSH";
    fn capacity(&self) -> usize {
        MAX_PACKET
    }
    fn decode(&mut self, input: &[u8], eof: bool) -> Result<Step<Event>, Error> {
        if self.packets {
            return Ok(match Packet::parse_prefix(input)? {
                Some((packet, used)) => {
                    let sequence = self.sequence;
                    self.sequence = sequence.wrapping_add(1);
                    Step::Item(Event::Packet { sequence, packet }, used)
                }
                None => Step::Need,
            });
        }
        Ok(match self.lines.decode(input, eof)? {
            Step::Item(Line::Version(id), used) => {
                self.packets = true;
                Step::Item(Event::Version(id), used)
            }
            Step::Item(Line::Banner(text), used) => {
                if self.count >= MAX_BANNER_LINES {
                    return Err(Error::TooManyLines);
                }
                self.count += 1;
                Step::Item(Event::Banner(text), used)
            }
            _ => Step::Need,
        })
    }
}

/// A multiple-precision integer, in two's complement, big-endian, in its
/// shortest form: zero has no bytes, and there is no leading 0x00 or 0xff
/// byte that the sign does not need.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Mpint(Vec<u8>);

impl Mpint {
    /// The integer whose two's complement bytes, most significant first,
    /// are `b`. Extra sign bytes are removed. Refuses more than
    /// [`MAX_PAYLOAD`] significant bytes.
    pub fn from_signed_bytes(b: &[u8]) -> Result<Mpint, Error> {
        let bytes = shortest(b);
        if bytes.len() > MAX_PAYLOAD {
            return Err(Error::Unwritable);
        }
        Ok(Mpint(bytes.to_vec()))
    }

    /// The non-negative integer whose bytes, most significant first, are
    /// `b`. Refuses more than [`MAX_PAYLOAD`] significant bytes, including a sign byte.
    pub fn from_unsigned_bytes(b: &[u8]) -> Result<Mpint, Error> {
        let start = b.iter().position(|&x| x != 0).unwrap_or(b.len());
        let b = &b[start..];
        let size = b
            .len()
            .saturating_add(usize::from(b.first().is_some_and(|&x| x >= 0x80)));
        if size > MAX_PAYLOAD {
            return Err(Error::Unwritable);
        }
        let mut out = Vec::with_capacity(size);
        if b.first().is_some_and(|&x| x >= 0x80) {
            out.push(0);
        }
        out.extend_from_slice(b);
        Ok(Mpint(out))
    }

    /// The integer `v`.
    pub fn from_i64(v: i64) -> Mpint {
        Mpint(shortest(&v.to_be_bytes()).to_vec())
    }

    /// The integer, if it fits in an `i64`.
    pub fn to_i64(&self) -> Option<i64> {
        if self.0.len() > 8 {
            return None;
        }
        let mut b = [if self.is_negative() { 0xff } else { 0 }; 8];
        b[8 - self.0.len()..].copy_from_slice(&self.0);
        Some(i64::from_be_bytes(b))
    }

    /// The two's complement bytes, as they go on the wire.
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }

    /// Whether the integer is below zero.
    pub fn is_negative(&self) -> bool {
        self.0.first().is_some_and(|&b| b >= 0x80)
    }
}

/// `b` without the leading bytes its sign does not need.
fn shortest(mut b: &[u8]) -> &[u8] {
    loop {
        match b {
            [0, rest @ ..] if rest.first().is_none_or(|&x| x < 0x80) => b = rest,
            [0xff, next, ..] if *next >= 0x80 => b = &b[1..],
            _ => return b,
        }
    }
}

/// Reads the RFC 4251 data types from the front of a byte slice. What it
/// allocates grows in proportion to the bytes it reads: a string or mpint
/// is a copy of its bytes, and each name in a name-list costs one `String`
/// for at least two bytes of input.
#[derive(Clone, Debug)]
pub struct Reader<'a> {
    cursor: ByteReader<'a>,
}

impl<'a> Reader<'a> {
    /// A reader over `b`.
    pub fn new(b: &'a [u8]) -> Reader<'a> {
        Reader {
            cursor: ByteReader::new(b),
        }
    }

    /// The next `n` bytes.
    #[inline]
    pub fn take(&mut self, n: usize) -> Result<&'a [u8], Error> {
        self.cursor.take(n).map_err(Error::from)
    }

    /// A `byte`.
    #[inline]
    pub fn byte(&mut self) -> Result<u8, Error> {
        self.cursor.u8().map_err(Error::from)
    }

    /// A `boolean`: any byte but 0 is true.
    pub fn boolean(&mut self) -> Result<bool, Error> {
        Ok(self.byte()? != 0)
    }

    /// A `uint32`, most significant byte first.
    #[inline]
    pub fn uint32(&mut self) -> Result<u32, Error> {
        self.cursor.u32_be().map_err(Error::from)
    }

    /// A `uint64`, most significant byte first.
    #[inline]
    pub fn uint64(&mut self) -> Result<u64, Error> {
        self.cursor.u64_be().map_err(Error::from)
    }

    /// A `string`: a `uint32` length, then that many bytes.
    pub fn string(&mut self) -> Result<&'a [u8], Error> {
        let n = self.uint32()?;
        self.take(usize::try_from(n).map_err(|_| Error::Truncated)?)
    }

    /// A `string` holding UTF-8 text of at most `max` bytes, bounded by [`MAX_PAYLOAD`].
    pub fn text(&mut self, max: usize) -> Result<String, Error> {
        let b = self.string()?;
        if b.len() > max.min(MAX_PAYLOAD) {
            return Err(Error::FieldTooLong);
        }
        String::from_utf8(b.to_vec()).map_err(|_| Error::Utf8)
    }

    /// An `mpint` in its shortest form, with at most [`MAX_PAYLOAD`] content bytes.
    pub fn mpint(&mut self) -> Result<Mpint, Error> {
        let b = self.string()?;
        if b.len() > MAX_PAYLOAD {
            return Err(Error::FieldTooLong);
        }
        if shortest(b).len() != b.len() {
            return Err(Error::Mpint);
        }
        Ok(Mpint(b.to_vec()))
    }

    /// A `name-list` of at most `max` bytes, bounded by [`MAX_PAYLOAD`]. An
    /// empty string is an empty list. Each name must follow the RFC 4251
    /// rules for algorithm names: 1 to [`MAX_NAME`] bytes of printable
    /// US-ASCII, and at most one `@`, with text on both sides of it.
    pub fn name_list(&mut self, max: usize) -> Result<Vec<String>, Error> {
        self.list(max.min(MAX_PAYLOAD), is_name)
    }

    /// A name-list of at most `max` bytes whose names pass `ok`.
    fn list(&mut self, max: usize, ok: fn(&[u8]) -> bool) -> Result<Vec<String>, Error> {
        let b = self.string()?;
        if b.len() > max {
            return Err(Error::FieldTooLong);
        }
        if b.is_empty() {
            return Ok(Vec::new());
        }
        b.split(|&c| c == b',')
            .map(|name| {
                if ok(name) {
                    String::from_utf8(name.to_vec()).map_err(|_| Error::Name)
                } else {
                    Err(Error::Name)
                }
            })
            .collect()
    }

    /// The bytes not yet read.
    #[inline]
    pub fn remaining(&self) -> &'a [u8] {
        self.cursor.clone().rest()
    }

    /// Checks that every byte has been read.
    #[inline]
    pub fn finish(&self) -> Result<(), Error> {
        self.cursor.finish().map_err(|_| Error::Trailing)
    }
}

/// How a server reads the strings a peer sends as names, name-lists and
/// text (RFC 4251 sections 5 and 6). A world playing a particular server
/// reads them as that server does.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Strings {
    /// As RFC 4251 has them: a name is 1 to [`MAX_NAME`] bytes of printable
    /// US-ASCII ([`is_name`]), a name-list is names joined by commas, and
    /// text is UTF-8 of at most [`MAX_PAYLOAD`] bytes.
    #[default]
    Rfc4251,
    /// As C strings: any bytes but NUL, one NUL at the end dropped, and
    /// one elsewhere refused. A name-list is split at its commas and ends
    /// at its first empty entry, as OpenSSH's `match_list` stops there.
    /// A name or text that is not UTF-8 is held with each byte that is not ASCII as `?`, so it
    /// takes no more room than it came in; such a name matches no name
    /// the server knows.
    Cstrings,
}

impl Strings {
    /// The name in `raw`, as this rule reads it, or `None` for one it
    /// refuses.
    pub fn name(self, raw: &[u8]) -> Option<&[u8]> {
        match self {
            Self::Rfc4251 => is_name(raw).then_some(raw),
            Self::Cstrings => cstring(raw),
        }
    }

    /// The bytes of a `string` whose bytes are its own, such as a
    /// command or a password, as this rule reads them: any under RFC
    /// 4251, or a C string's.
    pub fn string(self, raw: &[u8]) -> Option<&[u8]> {
        match self {
            Self::Rfc4251 => Some(raw),
            Self::Cstrings => cstring(raw),
        }
    }

    /// The text in `raw`, as this rule reads it, or `None` for text it
    /// refuses.
    pub fn text(self, raw: &[u8]) -> Option<&[u8]> {
        match self {
            Self::Rfc4251 => {
                (raw.len() <= MAX_PAYLOAD && std::str::from_utf8(raw).is_ok()).then_some(raw)
            }
            Self::Cstrings => cstring(raw),
        }
    }
}

/// `bytes` as a `String` of the same length: as they are when they are
/// UTF-8, or else with each byte that is not ASCII as `?`.
fn held(bytes: &[u8]) -> String {
    match std::str::from_utf8(bytes) {
        Ok(text) => text.to_owned(),
        Err(_) => {
            let mut held = String::with_capacity(bytes.len());
            for &byte in bytes {
                held.push(if byte.is_ascii() { byte as char } else { '?' });
            }
            held
        }
    }
}

/// A C string's bytes: any but NUL, one NUL at the end dropped.
fn cstring(raw: &[u8]) -> Option<&[u8]> {
    let text = raw.strip_suffix(&[0]).unwrap_or(raw);
    (!text.contains(&0)).then_some(text)
}

impl<'a> Reader<'a> {
    /// A `string` holding a name, as `strings` reads it.
    pub fn name_as(&mut self, strings: Strings) -> Result<String, Error> {
        let raw = self.string()?;
        let name = strings.name(raw).ok_or(Error::Name)?;
        Ok(held(name))
    }

    /// A `string` of bytes, as `strings` reads it ([`Strings::string`]).
    pub fn string_as(&mut self, strings: Strings) -> Result<&'a [u8], Error> {
        let raw = self.string()?;
        strings.string(raw).ok_or(Error::Name)
    }

    /// A `string` holding text, as `strings` reads it.
    pub fn text_as(&mut self, strings: Strings) -> Result<String, Error> {
        let raw = self.string()?;
        let text = strings.text(raw).ok_or(Error::Utf8)?;
        Ok(held(text))
    }

    /// A name-list of at most `max` bytes, as `strings` reads it, each
    /// name passing `ok` under RFC 4251.
    fn list_as(
        &mut self,
        max: usize,
        ok: fn(&[u8]) -> bool,
        strings: Strings,
    ) -> Result<Vec<String>, Error> {
        match strings {
            Strings::Rfc4251 => self.list(max, ok),
            Strings::Cstrings => {
                let b = self.string()?;
                if b.len() > max {
                    return Err(Error::FieldTooLong);
                }
                let list = cstring(b).ok_or(Error::Name)?;
                if list.is_empty() {
                    return Ok(Vec::new());
                }
                Ok(list
                    .split(|&c| c == b',')
                    .take_while(|name| !name.is_empty())
                    .map(held)
                    .collect())
            }
        }
    }
}

/// Whether `b` may be a name in a name-list: 1 to [`MAX_NAME`] bytes of
/// printable US-ASCII, with no comma. A name with an `@` is an extension
/// name, `name@domainname`, so it has one `@` with text on both sides.
pub(crate) fn is_name(b: &[u8]) -> bool {
    let at_ok = match b.iter().position(|&c| c == b'@') {
        None => true,
        Some(i) => i > 0 && i + 1 < b.len() && !b[i + 1..].contains(&b'@'),
    };
    !b.is_empty()
        && b.len() <= MAX_NAME
        && at_ok
        && b.iter().all(|&c| (0x21..=0x7e).contains(&c) && c != b',')
}

/// Whether `b` may be a language tag in a KEXINIT's name-list. RFC 4253
/// section 7.1 names RFC 3066 tags, which may be longer than an algorithm
/// name, so only the name-list rules of RFC 4251 section 5 apply: at least
/// one byte of printable US-ASCII, with no comma.
fn is_tag(b: &[u8]) -> bool {
    !b.is_empty() && b.iter().all(|&c| (0x21..=0x7e).contains(&c) && c != b',')
}

fn put_boolean(out: &mut Vec<u8>, v: bool) {
    out.push(u8::from(v));
}
fn put_uint32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_be_bytes());
}
fn put_string(out: &mut Vec<u8>, bytes: &[u8]) {
    put_uint32(out, bytes.len() as u32);
    out.extend_from_slice(bytes);
}

/// The length of a DISCONNECT payload with these fields, which
/// [`put_disconnect`] writes, or `Unwritable` for a reason the wire cannot
/// say or a text past [`MAX_TEXT`]. [`Message::Disconnect`] is written
/// with these two, and so is a transport's own disconnect, which makes no
/// message for it. The text goes as the bytes given: RFC 4253 asks for
/// UTF-8, which a [`Message`]'s text always is.
fn disconnect_len(
    reason: DisconnectReason,
    description: &[u8],
    language: &[u8],
) -> Result<usize, Error> {
    if DisconnectReason::from_code(reason.code()) != reason
        || description.len() > MAX_TEXT
        || language.len() > MAX_TEXT
    {
        return Err(Error::Unwritable);
    }
    Ok(DISCONNECT_FIXED
        .saturating_add(description.len())
        .saturating_add(language.len()))
}

/// Appends a DISCONNECT payload whose fields [`disconnect_len`] accepted.
fn put_disconnect(
    out: &mut Vec<u8>,
    reason: DisconnectReason,
    description: &[u8],
    language: &[u8],
) {
    out.push(msg::DISCONNECT);
    put_disconnect_fields(out, reason, description, language);
}

/// Appends what follows a DISCONNECT's message number.
fn put_disconnect_fields(
    out: &mut Vec<u8>,
    reason: DisconnectReason,
    description: &[u8],
    language: &[u8],
) {
    put_uint32(out, reason.code());
    put_string(out, description);
    put_string(out, language);
}

fn list_len(names: &[String], ok: fn(&[u8]) -> bool) -> Result<usize, Error> {
    let mut size = names.len().saturating_sub(1);
    for name in names {
        size = size.saturating_add(name.len());
        if size > MAX_NAME_LIST || !ok(name.as_bytes()) {
            return Err(Error::Unwritable);
        }
    }
    Ok(size)
}

fn write_list(out: &mut Vec<u8>, names: &[String], len: usize) {
    put_uint32(out, len as u32);
    for (i, name) in names.iter().enumerate() {
        if i != 0 {
            out.push(b',');
        }
        out.extend_from_slice(name.as_bytes());
    }
}

macro_rules! scalar_wire {
    ($name:ident, $value:ty, $read:ident, $size:expr, $bytes:expr, $doc:literal) => {
        #[doc = $doc]
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub struct $name(#[doc = "The field's value."] pub $value);
        impl Wire for $name {
            type ParseError = Error;
            type WriteError = Error;
            /// Reads one field. Refuses short input and trailing bytes.
            fn parse(bytes: &[u8]) -> Result<Self, Error> {
                let mut reader = Reader::new(bytes);
                let value = reader.$read()?;
                reader.finish()?;
                Ok(Self(value))
            }
            /// Appends the field. Refuses allocation failure.
            fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
                out.try_reserve_exact($size)
                    .map_err(|_| Error::Unwritable)?;
                out.extend_from_slice(&($bytes)(self.0));
                Ok(())
            }
        }
    };
}
scalar_wire!(Byte, u8, byte, 1, |v| [v], "An SSH byte field.");
scalar_wire!(
    Boolean,
    bool,
    boolean,
    1,
    |v: bool| [u8::from(v)],
    "An SSH boolean field. Any nonzero input byte is true."
);
scalar_wire!(
    Uint32,
    u32,
    uint32,
    4,
    u32::to_be_bytes,
    "An SSH unsigned 32-bit field."
);
scalar_wire!(
    Uint64,
    u64,
    uint64,
    8,
    u64::to_be_bytes,
    "An SSH unsigned 64-bit field."
);

/// An SSH length-prefixed string, bounded by [`MAX_PAYLOAD`] content bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SshString(
    /// The string's bytes.
    pub Vec<u8>,
);

impl Wire for SshString {
    type ParseError = Error;
    type WriteError = Error;
    /// Reads one string. Refuses truncation, trailing bytes, and excess content.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let mut r = Reader::new(bytes);
        let value = r.string()?;
        if value.len() > MAX_PAYLOAD {
            return Err(Error::FieldTooLong);
        }
        r.finish()?;
        Ok(Self(value.to_vec()))
    }
    /// Appends one string. Refuses content over [`MAX_PAYLOAD`] bytes.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        write_string(&self.0, out)
    }
}

fn write_string(bytes: &[u8], out: &mut Vec<u8>) -> Result<(), Error> {
    if bytes.len() > MAX_PAYLOAD {
        return Err(Error::Unwritable);
    }
    out.try_reserve_exact(4 + bytes.len())
        .map_err(|_| Error::Unwritable)?;
    put_string(out, bytes);
    Ok(())
}

impl Wire for Mpint {
    type ParseError = Error;
    type WriteError = Error;
    /// Reads one signed integer. Refuses nonminimal encoding, excess content,
    /// truncation, and trailing bytes.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let mut r = Reader::new(bytes);
        let value = r.mpint()?;
        r.finish()?;
        Ok(value)
    }
    /// Appends one integer. Refuses content over [`MAX_PAYLOAD`] bytes.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        write_string(&self.0, out)
    }
}

/// A comma-separated list of SSH algorithm names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NameList(
    /// The names, in preference order.
    pub Vec<String>,
);

impl Wire for NameList {
    type ParseError = Error;
    type WriteError = Error;
    /// Reads one list. Refuses invalid names, excess length, truncation,
    /// and bytes after the list.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let mut r = Reader::new(bytes);
        let names = r.name_list(MAX_NAME_LIST)?;
        r.finish()?;
        Ok(Self(names))
    }
    /// Appends one list. Refuses invalid names and lengths over [`MAX_NAME_LIST`].
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let len = list_len(&self.0, is_name)?;
        out.try_reserve_exact(4 + len)
            .map_err(|_| Error::Unwritable)?;
        write_list(out, &self.0, len);
        Ok(())
    }
}

fictionet::open_enum! {
    /// The reason codes a DISCONNECT gives.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum DisconnectReason: u32 {
        /// The host is not allowed to connect.
        HostNotAllowedToConnect = 1,
        /// The peer violated the SSH protocol.
        ProtocolError = 2,
        /// The key exchange failed.
        KeyExchangeFailed = 3,
        /// A message authentication code did not match.
        MacError = 5,
        /// Packet decompression failed.
        CompressionError = 6,
        /// The requested service is unavailable.
        ServiceNotAvailable = 7,
        /// The peer's protocol version is unsupported.
        ProtocolVersionNotSupported = 8,
        /// The host key could not be verified.
        HostKeyNotVerifiable = 9,
        /// The connection was lost.
        ConnectionLost = 10,
        /// The application ended the connection.
        ByApplication = 11,
        /// The server has too many connections.
        TooManyConnections = 12,
        /// The user canceled authentication.
        AuthCancelledByUser = 13,
        /// No authentication methods remain.
        NoMoreAuthMethodsAvailable = 14,
        /// The user name is not allowed.
        IllegalUserName = 15,
        ;
        /// Any other code, including 4, which RFC 4253 reserves.
        /// [`DisconnectReason::from_code`] never gives this for a code that has
        /// a name above. Writers refuse aliases such as `Other(2)`.
        Other,
    }
    [
        /// The reason code's number.
    ] [
        /// The reason for code `c`.
    ]
}

/// A KEXINIT message: the algorithms one side supports, each list in order
/// of preference.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct KexInit {
    /// 16 bytes the sender should choose at random. This module has no
    /// randomness, so world code fills them.
    pub cookie: [u8; 16],
    /// Key exchange methods, such as `curve25519-sha256`.
    pub kex_algorithms: Vec<String>,
    /// Host key types, such as `ssh-ed25519`.
    pub server_host_key_algorithms: Vec<String>,
    /// Ciphers from client to server, such as `aes128-ctr`.
    pub encryption_client_to_server: Vec<String>,
    /// Ciphers from server to client.
    pub encryption_server_to_client: Vec<String>,
    /// MACs from client to server, such as `hmac-sha2-256`.
    pub mac_client_to_server: Vec<String>,
    /// MACs from server to client.
    pub mac_server_to_client: Vec<String>,
    /// Compression from client to server, such as `none`.
    pub compression_client_to_server: Vec<String>,
    /// Compression from server to client.
    pub compression_server_to_client: Vec<String>,
    /// Language tags from client to server, usually empty.
    pub languages_client_to_server: Vec<String>,
    /// Language tags from server to client, usually empty.
    pub languages_server_to_client: Vec<String>,
    /// Whether the sender guessed the key exchange and its first key
    /// exchange packet follows.
    pub first_kex_packet_follows: bool,
    /// Reserved for later use. Senders write 0.
    pub reserved: u32,
}

/// One KEXINIT name-list and the check each of its names must pass.
type KexList<'a> = (&'a Vec<String>, fn(&[u8]) -> bool);

impl KexInit {
    /// Reads a KEXINIT payload as [`Message::parse`] does, but one of up
    /// to `most` bytes rather than [`MAX_PAYLOAD`], for a reader that
    /// takes longer packets ([`transport::Limits`]): each name-list may
    /// take what the payload has room for. Its names are read as
    /// `strings` reads them.
    pub fn parse_within(payload: &[u8], most: usize, strings: Strings) -> Result<Self, Error> {
        if payload.len() > most {
            return Err(Error::FieldTooLong);
        }
        let Some((&msg::KEXINIT, fields)) = payload.split_first() else {
            return Err(Error::Unwritable);
        };
        let mut r = Reader::new(fields);
        let k = Self::read(&mut r, most.saturating_sub(KEXINIT_FIXED), strings)?;
        r.finish()?;
        Ok(k)
    }

    /// The KEXINIT payload as the server read it: each name-list as the
    /// proposal holds it, with no rule on names and no limit on length,
    /// so what [`parse_within`](Self::parse_within) read comes back
    /// whole.
    pub fn read_payload(&self) -> Result<Vec<u8>, Error> {
        let lengths = self.lists().map(|(list, _)| {
            list.iter().map(String::len).sum::<usize>() + list.len().saturating_sub(1)
        });
        let len = lengths
            .iter()
            .try_fold(KEXINIT_FIXED, |len, &list| len.checked_add(list))
            .ok_or(Error::Unwritable)?;
        if lengths.iter().any(|&list| u32::try_from(list).is_err()) {
            return Err(Error::Unwritable);
        }
        let mut out = Vec::new();
        out.try_reserve_exact(len).map_err(|_| Error::Unwritable)?;
        out.push(msg::KEXINIT);
        out.extend_from_slice(&self.cookie);
        for ((list, _), len) in self.lists().into_iter().zip(lengths) {
            write_list(&mut out, list, len);
        }
        put_boolean(&mut out, self.first_kex_packet_follows);
        put_uint32(&mut out, self.reserved);
        Ok(out)
    }

    /// The fields after the message number, each name-list of at most
    /// `list` bytes, read as `strings` reads them.
    fn read(r: &mut Reader<'_>, list: usize, strings: Strings) -> Result<Self, Error> {
        let mut cookie = [0u8; 16];
        cookie.copy_from_slice(r.take(16)?);
        Ok(KexInit {
            cookie,
            kex_algorithms: r.list_as(list, is_name, strings)?,
            server_host_key_algorithms: r.list_as(list, is_name, strings)?,
            encryption_client_to_server: r.list_as(list, is_name, strings)?,
            encryption_server_to_client: r.list_as(list, is_name, strings)?,
            mac_client_to_server: r.list_as(list, is_name, strings)?,
            mac_server_to_client: r.list_as(list, is_name, strings)?,
            compression_client_to_server: r.list_as(list, is_name, strings)?,
            compression_server_to_client: r.list_as(list, is_name, strings)?,
            languages_client_to_server: r.list_as(list, is_tag, strings)?,
            languages_server_to_client: r.list_as(list, is_tag, strings)?,
            first_kex_packet_follows: r.boolean()?,
            reserved: r.uint32()?,
        })
    }

    /// The first algorithm in the client's list that is also in the
    /// server's. For ciphers, MACs and compression this is the whole rule
    /// of RFC 4253 section 7.1, so it is the algorithm both sides use. For
    /// key exchange and host keys that section adds more: if both first
    /// choices match, that key exchange is used, and otherwise a key
    /// exchange needs a host key algorithm both sides have that can sign or
    /// encrypt as it requires. This function knows nothing of what an
    /// algorithm can do, so world code that offers key exchanges with
    /// different needs checks those itself.
    ///
    /// It allocates nothing, and takes time in proportion to the two
    /// lists' lengths multiplied: one of them is the caller's own, a few
    /// names its world chose, so the work is linear in the peer's list
    /// however long the peer makes it.
    pub fn choose<'a>(client: &'a [String], server: &[String]) -> Option<&'a str> {
        client
            .iter()
            .map(String::as_str)
            .find(|c| server.iter().any(|s| s == c))
    }

    /// The length of this KEXINIT as a payload.
    fn encoded_len(&self) -> Result<usize, Error> {
        self.lists()
            .into_iter()
            .try_fold(KEXINIT_FIXED, |len, (list, ok)| {
                Ok(len.saturating_add(list_len(list, ok)?))
            })
    }

    /// The ten name-lists in wire order, each with the check its names
    /// must pass: algorithm names for the first eight, language tags for
    /// the last two.
    fn lists(&self) -> [KexList<'_>; 10] {
        [
            (&self.kex_algorithms, is_name),
            (&self.server_host_key_algorithms, is_name),
            (&self.encryption_client_to_server, is_name),
            (&self.encryption_server_to_client, is_name),
            (&self.mac_client_to_server, is_name),
            (&self.mac_server_to_client, is_name),
            (&self.compression_client_to_server, is_name),
            (&self.compression_server_to_client, is_name),
            (&self.languages_client_to_server, is_tag),
            (&self.languages_server_to_client, is_tag),
        ]
    }
}

fictionet::heap_of! {
    KexInit {
        cookie,
        kex_algorithms,
        server_host_key_algorithms,
        encryption_client_to_server,
        encryption_server_to_client,
        mac_client_to_server,
        mac_server_to_client,
        compression_client_to_server,
        compression_server_to_client,
        languages_client_to_server,
        languages_server_to_client,
        first_kex_packet_follows,
        reserved,
    }
}

/// A KEXINIT parsed from a payload of `len` bytes, as [`Message::parse`]
/// parses it.
impl HeapBound for KexInit {
    /// Each name takes at least two of its list's bytes (itself and the
    /// comma or the list's end), so the ten lists hold at most
    /// `(lists + 10) / 2` names together. Each list grew by pushes, so it
    /// has at most twice its names in places, or the four a short list
    /// starts with ([`most_places`]). The names hold their bytes.
    fn most_heap(len: usize) -> usize {
        let lists = len.saturating_sub(KEXINIT_FIXED);
        most_list_places::<String>(lists + 10, 2)
            + 10 * most_places::<String>(1) * size_of::<String>()
            + lists
    }
}

/// A transport layer message, read from or written as a packet's payload.
#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(clippy::large_enum_variant)] // one KEXINIT per key exchange
pub enum Message {
    /// DISCONNECT (1): the sender is closing the connection.
    Disconnect {
        /// Why.
        reason: DisconnectReason,
        /// Text for a person, UTF-8, at most [`MAX_TEXT`] bytes.
        description: String,
        /// The text's language tag, usually empty.
        language: String,
    },
    /// IGNORE (2): data the receiver drops, at most [`MAX_DATA`] bytes.
    Ignore(Vec<u8>),
    /// UNIMPLEMENTED (3): the sender does not know the message in the
    /// packet with this sequence number.
    Unimplemented(u32),
    /// DEBUG (4): a note for debugging.
    Debug {
        /// Whether the receiver should show it even when not asked to.
        always_display: bool,
        /// The note, UTF-8, at most [`MAX_TEXT`] bytes.
        message: String,
        /// The note's language tag, usually empty.
        language: String,
    },
    /// SERVICE_REQUEST (5): the client asks for a service, such as
    /// `ssh-userauth`. At most [`MAX_NAME`] bytes.
    ServiceRequest(String),
    /// SERVICE_ACCEPT (6): the server grants the service named.
    ServiceAccept(String),
    /// KEXINIT (20): the algorithms the sender supports.
    KexInit(KexInit),
    /// NEWKEYS (21): the sender uses the new keys from now on.
    NewKeys,
    /// Any message number this module does not read, with its data
    /// unread.
    Other {
        /// The message number.
        number: u8,
        /// The bytes after the number.
        data: Vec<u8>,
    },
}

impl Message {
    /// The message number.
    pub fn number(&self) -> u8 {
        match self {
            Message::Disconnect { .. } => msg::DISCONNECT,
            Message::Ignore(_) => msg::IGNORE,
            Message::Unimplemented(_) => msg::UNIMPLEMENTED,
            Message::Debug { .. } => msg::DEBUG,
            Message::ServiceRequest(_) => msg::SERVICE_REQUEST,
            Message::ServiceAccept(_) => msg::SERVICE_ACCEPT,
            Message::KexInit(_) => msg::KEXINIT,
            Message::NewKeys => msg::NEWKEYS,
            Message::Other { number, .. } => *number,
        }
    }
}

impl Heap for Message {
    fn heap(&self) -> usize {
        match self {
            Message::Disconnect {
                reason: _,
                description,
                language,
            }
            | Message::Debug {
                always_display: _,
                message: description,
                language,
            } => description.heap() + language.heap(),
            Message::Ignore(data) | Message::Other { number: _, data } => data.heap(),
            Message::Unimplemented(_) | Message::NewKeys => 0,
            Message::ServiceRequest(name) | Message::ServiceAccept(name) => name.heap(),
            Message::KexInit(kex) => kex.heap(),
        }
    }
}

/// Every kind but KEXINIT copies distinct bytes of its payload into its
/// strings, each copied whole, so it holds at most the payload's length;
/// a KEXINIT holds what [`KexInit`]'s bound says.
impl HeapBound for Message {
    fn most_heap(len: usize) -> usize {
        len.max(KexInit::most_heap(len))
    }
    fn most_heap_of(payload: &[u8]) -> usize {
        match payload.first() {
            Some(&msg::KEXINIT) => KexInit::most_heap(payload.len()),
            Some(&(msg::UNIMPLEMENTED | msg::NEWKEYS)) => 0,
            _ => payload.len(),
        }
    }
}

impl Wire for Message {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads the message in a packet's payload. Refuses excess length,
    /// incomplete fields, trailing bytes, invalid UTF-8, and malformed lists.
    fn parse(payload: &[u8]) -> Result<Message, Error> {
        if payload.len() > MAX_PAYLOAD {
            return Err(Error::FieldTooLong);
        }
        let (&number, data) = payload.split_first().ok_or(Error::Empty)?;
        let mut r = Reader::new(data);
        let m = match number {
            msg::DISCONNECT => Message::Disconnect {
                reason: DisconnectReason::from_code(r.uint32()?),
                description: r.text(MAX_TEXT)?,
                language: r.text(MAX_TEXT)?,
            },
            msg::IGNORE => Message::Ignore(r.string()?.to_vec()),
            msg::UNIMPLEMENTED => Message::Unimplemented(r.uint32()?),
            msg::DEBUG => Message::Debug {
                always_display: r.boolean()?,
                message: r.text(MAX_TEXT)?,
                language: r.text(MAX_TEXT)?,
            },
            msg::SERVICE_REQUEST => Message::ServiceRequest(r.text(MAX_NAME)?),
            msg::SERVICE_ACCEPT => Message::ServiceAccept(r.text(MAX_NAME)?),
            msg::KEXINIT => {
                Message::KexInit(KexInit::read(&mut r, MAX_NAME_LIST, Strings::Rfc4251)?)
            }
            msg::NEWKEYS => Message::NewKeys,
            _ => {
                let data = r.remaining().to_vec();
                r = Reader::new(&[]);
                Message::Other { number, data }
            }
        };
        r.finish()?;
        Ok(m)
    }

    /// Appends the payload. Refuses oversized fields or lists, invalid names,
    /// known-number `Other` variants, and values exceeding [`MAX_PAYLOAD`].
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let (size, list_lengths) = self.encoded_lengths()?;
        out.try_reserve_exact(size).map_err(|_| Error::Unwritable)?;
        out.push(self.number());
        match self {
            Self::Disconnect {
                reason,
                description,
                language,
            } => put_disconnect_fields(out, *reason, description.as_bytes(), language.as_bytes()),
            Self::Ignore(data) => put_string(out, data),
            Self::Unimplemented(sequence) => put_uint32(out, *sequence),
            Self::Debug {
                always_display,
                message,
                language,
            } => {
                put_boolean(out, *always_display);
                put_string(out, message.as_bytes());
                put_string(out, language.as_bytes());
            }
            Self::ServiceRequest(name) | Self::ServiceAccept(name) => {
                put_string(out, name.as_bytes())
            }
            Self::KexInit(k) => {
                out.extend_from_slice(&k.cookie);
                for ((list, _), len) in k.lists().into_iter().zip(list_lengths) {
                    write_list(out, list, len);
                }
                put_boolean(out, k.first_kex_packet_follows);
                put_uint32(out, k.reserved);
            }
            Self::NewKeys => {}
            Self::Other { data, .. } => out.extend_from_slice(data),
        }
        Ok(())
    }
}

impl Message {
    /// Checks the payload size and all ten KEXINIT list lengths before writing.
    fn encoded_lengths(&self) -> Result<(usize, [usize; 10]), Error> {
        let mut list_lengths = [0; 10];
        let size = match self {
            Self::Disconnect {
                reason,
                description,
                language,
            } => disconnect_len(*reason, description.as_bytes(), language.as_bytes())?,
            Self::Debug {
                message, language, ..
            } => {
                if message.len() > MAX_TEXT || language.len() > MAX_TEXT {
                    return Err(Error::Unwritable);
                }
                DEBUG_FIXED
                    .saturating_add(message.len())
                    .saturating_add(language.len())
            }
            Self::Ignore(data) => 5usize.saturating_add(data.len()),
            Self::Unimplemented(_) => 5,
            Self::ServiceRequest(name) | Self::ServiceAccept(name) => {
                if name.len() > MAX_NAME {
                    return Err(Error::Unwritable);
                }
                5 + name.len()
            }
            Self::KexInit(k) => {
                let mut len = KEXINIT_FIXED;
                for ((list, ok), length) in k.lists().into_iter().zip(&mut list_lengths) {
                    *length = list_len(list, ok)?;
                    len = len.saturating_add(*length);
                }
                len
            }
            Self::NewKeys => 1,
            Self::Other { number, data } => {
                if is_known(*number) {
                    return Err(Error::Unwritable);
                }
                1usize.saturating_add(data.len())
            }
        };
        if size > MAX_PAYLOAD {
            Err(Error::Unwritable)
        } else {
            Ok((size, list_lengths))
        }
    }
}

/// Whether [`Message::parse`] reads message number `n` as its own variant.
fn is_known(n: u8) -> bool {
    matches!(n, 1..=6 | 20 | 21)
}

fictionet::codec_from!(Error, Truncated, |_| Error::Truncated);

