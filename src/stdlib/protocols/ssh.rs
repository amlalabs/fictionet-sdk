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

#[cfg(test)]
use fictionet::stdlib::codec::Frames;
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

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet::stdlib::codec::{Fail, Lcg, Stream, assert_heap_bound, pump};
    use fictionet::stdlib::test_support::rounds;
    use fictionet::stdlib::test_support::{
        assert_write, chunks, decode_all, decode_chunks, mutate,
    };
    fn names(list: &[&str]) -> Vec<String> {
        list.iter().map(|s| s.to_string()).collect()
    }
    fn samples() -> Vec<Message> {
        vec![
            Message::Disconnect {
                reason: DisconnectReason::ProtocolError,
                description: "bad packet".into(),
                language: "en".into(),
            },
            Message::Disconnect {
                reason: DisconnectReason::Other(99),
                description: "é".into(),
                language: String::new(),
            },
            Message::Ignore(vec![1, 2, 3]),
            Message::Ignore(vec![]),
            Message::Unimplemented(7),
            Message::Debug {
                always_display: true,
                message: "hello".into(),
                language: String::new(),
            },
            Message::ServiceRequest("ssh-userauth".into()),
            Message::ServiceAccept("ssh-userauth".into()),
            Message::KexInit(KexInit {
                cookie: [0xab; 16],
                kex_algorithms: names(&[
                    "curve25519-sha256",
                    "curve25519-sha256@libssh.org",
                    "kex-strict-s-v00@openssh.com",
                ]),
                server_host_key_algorithms: names(&["ssh-ed25519"]),
                encryption_client_to_server: names(&[
                    "aes128-ctr",
                    "chacha20-poly1305@openssh.com",
                ]),
                encryption_server_to_client: names(&["aes128-ctr"]),
                mac_client_to_server: names(&["hmac-sha2-256"]),
                mac_server_to_client: names(&["hmac-sha2-256"]),
                compression_client_to_server: names(&["none", "zlib@openssh.com"]),
                compression_server_to_client: names(&["none"]),
                languages_client_to_server: vec![],
                languages_server_to_client: vec![],
                first_kex_packet_follows: false,
                reserved: 0,
            }),
            Message::NewKeys,
            Message::Other {
                number: 50,
                data: vec![0, 0, 0, 4, b'r', b'o', b'o', b't'],
            },
            Message::Other {
                number: 0,
                data: vec![],
            },
        ]
    }

    #[test]
    fn version_line_endings_at_limit() {
        for ending in ["\n", "\r\n"] {
            let text = format!(
                "SSH-2.0-{}",
                "x".repeat(MAX_VERSION_LINE - 8 - ending.len())
            );
            let bytes = format!("{text}{ending}").into_bytes();
            assert_eq!(bytes.len(), MAX_VERSION_LINE);
            let id = Identification::parse(&bytes).unwrap();
            assert_eq!(Identification::parse(&id.to_bytes().unwrap()), Ok(id));
            let long = format!("{text}x{ending}");
            assert_eq!(
                Identification::parse(long.as_bytes()),
                Err(Error::LineTooLong)
            );
        }
    }

    #[test]
    fn mpint_examples() {
        let cases: [(&[u8], &[u8]); 5] = [
            (&[], &[0, 0, 0, 0]),
            (
                &[0x09, 0xa3, 0x78, 0xf9, 0xb2, 0xe3, 0x32, 0xa7],
                &[0, 0, 0, 8, 0x09, 0xa3, 0x78, 0xf9, 0xb2, 0xe3, 0x32, 0xa7],
            ),
            (&[0x00, 0x80], &[0, 0, 0, 2, 0x00, 0x80]),
            (&[0xed, 0xcc], &[0, 0, 0, 2, 0xed, 0xcc]),
            (
                &[0xff, 0x21, 0x52, 0x41, 0x11],
                &[0, 0, 0, 5, 0xff, 0x21, 0x52, 0x41, 0x11],
            ),
        ];
        for (value, wire) in cases {
            let m = Mpint::from_signed_bytes(value).unwrap();
            assert_eq!(m.as_bytes(), value);
            let mut out = Vec::new();
            m.write(&mut out).unwrap();
            assert_eq!(out, wire);
            let mut r = Reader::new(wire);
            assert_eq!(r.mpint(), Ok(m));
            assert_eq!(r.finish(), Ok(()));
        }
        assert_eq!(Mpint::from_i64(0).as_bytes(), &[] as &[u8]);
        assert_eq!(
            Mpint::from_unsigned_bytes(&[0x80]).unwrap().as_bytes(),
            &[0x00, 0x80]
        );
        assert_eq!(Mpint::from_i64(-0x1234).as_bytes(), &[0xed, 0xcc]);
        assert_eq!(
            Mpint::from_i64(-0xdeadbeef).as_bytes(),
            &[0xff, 0x21, 0x52, 0x41, 0x11]
        );
        assert_eq!(
            Mpint::from_unsigned_bytes(&[0, 0, 0x09, 0xa3])
                .unwrap()
                .as_bytes(),
            &[0x09, 0xa3]
        );
        assert_eq!(
            Mpint::from_unsigned_bytes(&[0, 0]).unwrap().as_bytes(),
            &[] as &[u8]
        );
        assert_eq!(
            Mpint::from_signed_bytes(&[0xff, 0xff]).unwrap().as_bytes(),
            &[0xff]
        );
        assert!(Mpint::from_i64(-1).is_negative());
        for v in [
            0,
            1,
            -1,
            127,
            128,
            -128,
            -129,
            255,
            256,
            i64::MAX,
            i64::MIN,
            -1234,
            0x9a378f9b2e332a7,
        ] {
            assert_eq!(Mpint::from_i64(v).to_i64(), Some(v), "{v}");
        }
        assert_eq!(
            Mpint::from_unsigned_bytes(&[0x80, 0, 0, 0, 0, 0, 0, 0])
                .unwrap()
                .to_i64(),
            None
        );
        // Leading bytes the sign does not need are refused.
        for wire in [
            &[0, 0, 0, 1, 0][..],
            &[0, 0, 0, 2, 0, 0x7f],
            &[0, 0, 0, 2, 0xff, 0x80],
        ] {
            assert_eq!(Reader::new(wire).mpint(), Err(Error::Mpint));
        }
    }

    #[test]
    fn plain_types() {
        let mut out = Vec::new();
        Byte(7).write(&mut out).unwrap();
        Boolean(true).write(&mut out).unwrap();
        Boolean(false).write(&mut out).unwrap();
        Uint32(0x29b7f4aa).write(&mut out).unwrap();
        Uint64(0x0102030405060708).write(&mut out).unwrap();
        SshString((b"testing").to_vec()).write(&mut out).unwrap();
        assert_eq!(
            out,
            [
                7, 1, 0, 0x29, 0xb7, 0xf4, 0xaa, 1, 2, 3, 4, 5, 6, 7, 8, 0, 0, 0, 7, b't', b'e',
                b's', b't', b'i', b'n', b'g'
            ]
        );
        let mut r = Reader::new(&out);
        assert_eq!(r.byte(), Ok(7));
        assert_eq!(r.boolean(), Ok(true));
        assert_eq!(r.boolean(), Ok(false));
        assert_eq!(r.uint32(), Ok(0x29b7f4aa));
        assert_eq!(r.uint64(), Ok(0x0102030405060708));
        assert_eq!(r.string(), Ok(&b"testing"[..]));
        assert_eq!(r.finish(), Ok(()));
        assert_eq!(r.byte(), Err(Error::Truncated));
        // Any byte but 0 is true.
        assert_eq!(Reader::new(&[0x42]).boolean(), Ok(true));
        // A length past the end, and the largest length.
        assert_eq!(
            Reader::new(&[0, 0, 0, 5, 1]).string(),
            Err(Error::Truncated)
        );
        assert_eq!(
            Reader::new(&[0xff, 0xff, 0xff, 0xff]).string(),
            Err(Error::Truncated)
        );
        assert_eq!(Reader::new(&[0, 0, 0, 1, 0xff]).text(10), Err(Error::Utf8));
        assert_eq!(
            Reader::new(&[0, 0, 0, 2, b'a', b'b']).text(1),
            Err(Error::FieldTooLong)
        );
        assert_eq!(Reader::new(&[1]).finish(), Err(Error::Trailing));
        // Every truncated prefix of each type.
        for n in 0..out.len() {
            let mut r = Reader::new(&out[..n]);
            let got = (|| {
                r.byte()?;
                r.boolean()?;
                r.boolean()?;
                r.uint32()?;
                r.uint64()?;
                r.string()?;
                Ok(())
            })();
            assert_eq!(got, Err(Error::Truncated), "{n}");
        }
    }

    #[test]
    fn message_wire_examples() {
        assert_eq!(Message::NewKeys.to_bytes().unwrap(), [21]);
        assert_eq!(
            Message::ServiceRequest("ssh-userauth".into())
                .to_bytes()
                .unwrap(),
            b"\x05\0\0\0\x0cssh-userauth"
        );
        assert_eq!(
            Message::Unimplemented(0x01020304).to_bytes().unwrap(),
            [3, 1, 2, 3, 4]
        );
        assert_eq!(
            Message::Disconnect {
                reason: DisconnectReason::ByApplication,
                description: "bye".into(),
                language: "".into()
            }
            .to_bytes()
            .unwrap(),
            [1, 0, 0, 0, 11, 0, 0, 0, 3, b'b', b'y', b'e', 0, 0, 0, 0]
        );
        assert_eq!(
            Message::Debug {
                always_display: false,
                message: "".into(),
                language: "".into()
            }
            .to_bytes()
            .unwrap(),
            [4, 0, 0, 0, 0, 0, 0, 0, 0, 0]
        );
        for c in 0..=20 {
            assert_eq!(DisconnectReason::from_code(c).code(), c);
        }
        assert_eq!(DisconnectReason::from_code(4), DisconnectReason::Other(4));
    }

    #[test]
    fn message_errors() {
        assert_eq!(Message::parse(&[]), Err(Error::Empty));
        assert_eq!(Message::parse(&[21, 0]), Err(Error::Trailing));
        assert_eq!(Message::parse(&[3, 0, 0, 0, 1, 9]), Err(Error::Trailing));
        assert_eq!(Message::parse(&[5, 0, 0, 0, 1, 0xff]), Err(Error::Utf8));
        assert_eq!(
            Message::parse(&vec![50; MAX_PAYLOAD + 1]),
            Err(Error::FieldTooLong)
        );
        let mut long = vec![5];
        SshString([b'a'; MAX_NAME + 1].to_vec())
            .write(&mut long)
            .unwrap();
        assert_eq!(Message::parse(&long), Err(Error::FieldTooLong));
        let mut long = vec![1, 0, 0, 0, 1];
        SshString(vec![b'a'; MAX_TEXT + 1])
            .write(&mut long)
            .unwrap();
        SshString((b"").to_vec()).write(&mut long).unwrap();
        assert_eq!(Message::parse(&long), Err(Error::FieldTooLong));
        let mut kex = vec![20];
        kex.extend_from_slice(&[0; 16]);
        SshString((b"a,,b").to_vec()).write(&mut kex).unwrap();
        assert_eq!(Message::parse(&kex), Err(Error::Name));
        let mut kex = vec![20];
        kex.extend_from_slice(&[0; 16]);
        SshString(vec![b'a'; MAX_NAME_LIST + 1])
            .write(&mut kex)
            .unwrap();
        assert_eq!(Message::parse(&kex), Err(Error::FieldTooLong));
        // A boolean other than 0 or 1 still reads as true.
        let mut k = Message::KexInit(KexInit::default()).to_bytes().unwrap();
        let flag = k.len() - 5;
        k[flag] = 9;
        let Ok(Message::KexInit(k)) = Message::parse(&k) else {
            panic!()
        };
        assert!(k.first_kex_packet_follows);
    }

    #[test]
    fn long_fields_that_fit_a_payload_are_read() {
        // RFC 4253 limits DEBUG text and KEXINIT lists only by the payload.
        let m = Message::Debug {
            always_display: false,
            message: "a".repeat(8193),
            language: String::new(),
        };
        let p = m.to_bytes().unwrap();
        assert_eq!(p.len(), 8203);
        assert_eq!(Message::parse(&p), Ok(m));
        let list: Vec<String> = (0..200).map(|i| format!("k{i:03}@example.com")).collect();
        let k = KexInit {
            kex_algorithms: list.clone(),
            server_host_key_algorithms: names(&["ssh-ed25519"]),
            ..KexInit::default()
        };
        let p = Message::KexInit(k.clone()).to_bytes().unwrap();
        assert_eq!(Message::parse(&p), Ok(Message::KexInit(k)));
        // Lists that together fill the payload are all written and read.
        let k = KexInit {
            kex_algorithms: list.clone(),
            server_host_key_algorithms: list.clone(),
            encryption_client_to_server: list.clone(),
            encryption_server_to_client: list.clone(),
            mac_client_to_server: list.clone(),
            mac_server_to_client: list.clone(),
            compression_client_to_server: list.clone(),
            compression_server_to_client: list,
            ..KexInit::default()
        };
        let p = Message::KexInit(k.clone()).to_bytes().unwrap();
        assert!(p.len() <= MAX_PAYLOAD);
        assert_eq!(Message::parse(&p), Ok(Message::KexInit(k)));
    }

    #[test]
    fn language_tags_may_be_longer_than_names() {
        // RFC 3066 tags have no length limit, so the 64-byte limit for
        // algorithm names does not apply to them.
        let tag = format!("x-{}abcdefgh", "abcdefgh-".repeat(7));
        assert!(tag.len() > MAX_NAME);
        let k = KexInit {
            kex_algorithms: names(&["curve25519-sha256"]),
            languages_client_to_server: vec![tag.clone(), "en".into()],
            languages_server_to_client: vec![tag.clone()],
            ..KexInit::default()
        };
        let m = Message::KexInit(k);
        assert_eq!(Message::parse(&m.to_bytes().unwrap()), Ok(m));
        let m = Message::Disconnect {
            reason: DisconnectReason::ByApplication,
            description: "bye".into(),
            language: tag.clone(),
        };
        assert_eq!(Message::parse(&m.to_bytes().unwrap()), Ok(m));
        // Tags still follow the name-list rules: no empty tags or commas.
        let mut kex = vec![20];
        kex.extend_from_slice(&[0; 16]);
        for _ in 0..8 {
            SshString((b"a").to_vec()).write(&mut kex).unwrap();
        }
        SshString((b"en,,fr").to_vec()).write(&mut kex).unwrap();
        SshString((b"").to_vec()).write(&mut kex).unwrap();
        kex.extend_from_slice(&[0; 5]);
        assert_eq!(Message::parse(&kex), Err(Error::Name));
    }

    #[test]
    fn choose_follows_the_client() {
        let client = names(&["a", "b", "c"]);
        assert_eq!(KexInit::choose(&client, &names(&["c", "b"])), Some("b"));
        assert_eq!(KexInit::choose(&client, &names(&["d"])), None);
        assert_eq!(KexInit::choose(&[], &client), None);
    }

    /// One list is the peer's, as long as the test makes it; the other is
    /// the caller's own, a few names. Either way round, the choice is the
    /// client's first name the server also has, wherever the server put
    /// it, and none when they share none.
    #[test]
    fn choose_respects_client_order_against_a_peers_large_list() {
        for size in [rounds(12_500), 4 * (rounds(12_500))] {
            let peer: Vec<String> = (0..size).map(|i| format!("peer-{i:08}")).collect();
            let ours: Vec<String> = (0..8).map(|i| format!("ours-{i:08}")).collect();
            // The peer is the client.
            assert_eq!(KexInit::choose(&peer, &ours), None);
            let mut theirs = peer.clone();
            theirs.insert(123, ours[5].clone());
            theirs.push(ours[1].clone());
            assert_eq!(KexInit::choose(&theirs, &ours), Some(ours[5].as_str()));
            // The peer is the server.
            assert_eq!(KexInit::choose(&ours, &peer), None);
            let mut theirs = peer.clone();
            theirs.insert(0, ours[6].clone());
            theirs.push(ours[2].clone());
            assert_eq!(KexInit::choose(&ours, &theirs), Some(ours[2].as_str()));
        }
    }

    #[test]
    fn name_list_examples() {
        for (names, wire) in [
            (vec![], b"\0\0\0\0".as_slice()),
            (vec!["zlib".to_string()], b"\0\0\0\x04zlib"),
            (
                vec!["zlib".to_string(), "none".to_string()],
                b"\0\0\0\x09zlib,none",
            ),
        ] {
            assert_eq!(NameList(names.clone()).to_bytes().unwrap(), wire);
            assert_eq!(NameList::parse(wire), Ok(NameList(names)));
        }
        for bad in [
            b"a,,b".as_slice(),
            b",a",
            b"a,",
            b"a b",
            b"a\0",
            &[b'x'; 65],
            b"a@b@c",
            b"@b",
            b"a@",
            b"@",
        ] {
            let wire = SshString(bad.to_vec()).to_bytes().unwrap();
            assert_eq!(NameList::parse(&wire), Err(Error::Name));
        }
        let wire = SshString(b"abcdef".to_vec()).to_bytes().unwrap();
        assert_eq!(Reader::new(&wire).name_list(5), Err(Error::FieldTooLong));
        for bad in ["", "b c", "d,e", &"x".repeat(65), "a@b@c", "@z"] {
            assert_eq!(
                NameList(names(&["a", bad, "f"])).to_bytes(),
                Err(Error::Unwritable)
            );
        }
        let valid = NameList(names(&["aes@x.org", "b", "x@y"]));
        assert!(valid.to_bytes().is_ok());
        let _ = assert_write(&valid);
        assert_eq!(
            NameList(vec!["a".repeat(MAX_NAME); 600]).to_bytes(),
            Err(Error::Unwritable)
        );
    }

    /// KEXINIT payloads of every size up to the largest: lists of the
    /// shortest names, which cost the most per byte, spread over one list
    /// or all ten, names of mixed length, and one name in each list, where
    /// each list's first places cost the most.
    fn kexinit_payloads() -> Vec<Vec<u8>> {
        let fill = |room: usize, lists: usize, lengths: &mut dyn FnMut() -> usize| {
            let mut kex = KexInit::default();
            let mut left = room;
            let mut targets: Vec<&mut Vec<String>> = vec![
                &mut kex.kex_algorithms,
                &mut kex.server_host_key_algorithms,
                &mut kex.encryption_client_to_server,
                &mut kex.encryption_server_to_client,
                &mut kex.mac_client_to_server,
                &mut kex.mac_server_to_client,
                &mut kex.compression_client_to_server,
                &mut kex.compression_server_to_client,
                &mut kex.languages_client_to_server,
                &mut kex.languages_server_to_client,
            ];
            for list in targets.iter_mut().take(lists) {
                let mut size = 0;
                let share = room / lists;
                loop {
                    let name = lengths();
                    let more = name + usize::from(!list.is_empty());
                    if size + more > share || more > left {
                        break;
                    }
                    list.push("a".repeat(name));
                    size += more;
                    left -= more;
                }
            }
            Message::KexInit(kex).to_bytes().unwrap()
        };
        let mut g = Lcg::new(7);
        let largest = MAX_PAYLOAD - KEXINIT_FIXED;
        let mut payloads = Vec::new();
        for room in [0, 1, 10, 19, 20, 64, 1000, largest / 3, largest] {
            for lists in [1, 3, 8, 10] {
                payloads.push(fill(room, lists, &mut || 1));
                payloads.push(fill(room, lists, &mut || 2));
                payloads.push(fill(room, lists, &mut || 1 + g.index(MAX_NAME)));
            }
        }
        payloads
    }

    /// A parsed KEXINIT holds at most its type's bound, boxed or not, and
    /// so does every transport message: the [`HeapBound`] law, checked
    /// first on KEXINIT, the message whose bound was once a constant.
    #[test]
    fn parsed_transport_messages_hold_at_most_their_bound() {
        let kexinit = |payload: &[u8]| match Message::parse(payload)? {
            Message::KexInit(kex) => Ok(kex),
            _ => Err(Error::Unwritable),
        };
        let payloads = kexinit_payloads();
        assert_heap_bound(&payloads, kexinit);
        assert_heap_bound(&payloads, |payload| kexinit(payload).map(Box::new));
        let mut g = Lcg::new(5);
        let mut messages = payloads;
        for _ in 0..200 {
            for message in [
                Message::Disconnect {
                    reason: DisconnectReason::ByApplication,
                    description: g.text(MAX_TEXT / 2),
                    language: g.text(20),
                },
                Message::Ignore(g.bytes(MAX_DATA)),
                Message::Unimplemented(g.next() as u32),
                Message::Debug {
                    always_display: g.coin(),
                    message: g.text(300),
                    language: g.text(20),
                },
                Message::ServiceRequest("ssh-userauth".into()),
                Message::ServiceAccept("ssh-connection".into()),
                Message::NewKeys,
                Message::Other {
                    number: 50,
                    data: g.bytes(300),
                },
            ] {
                messages.push(message.to_bytes().unwrap());
            }
        }
        assert_heap_bound(&messages, Message::parse);
    }

    #[test]
    fn version_lines() {
        let bytes = b"SSH-2.0-OpenSSH_9.6p1 Ubuntu-3ubuntu13\r\n";
        let id = Identification::parse(bytes).unwrap();
        assert_eq!(
            (id.proto(), id.software(), id.comments()),
            (
                &b"2.0"[..],
                &b"OpenSSH_9.6p1"[..],
                Some(&b"Ubuntu-3ubuntu13"[..])
            )
        );
        assert!(id.is_v2());
        assert_eq!(id.to_bytes().unwrap(), bytes);
        let mut trailing = bytes.to_vec();
        trailing.extend_from_slice(b"rest");
        assert_eq!(Identification::parse(&trailing), Err(Error::Trailing));
        let id = Identification::parse(b"SSH-1.99-Cisco1.25\n").unwrap();
        assert!(id.is_v2());
        assert!(!Identification::new("1.5", "x", None).unwrap().is_v2());
        // Lines with no parts are refused as they are read.
        for bad in [
            b"SSH-2.0\r\n".as_slice(),
            b"SSH-2.0-a\rb\r\n",
            b"SSH-2.0-x a\rb\r\n",
        ] {
            assert_eq!(Line::parse(bad), Err(Error::BadVersion), "{bad:?}");
        }
        // Lines with parts RFC 4253 does not allow are read, and its
        // rules turn them away; each is written back as it came, with CR
        // LF.
        for (line, refusal) in [
            (b"SSH-1.99-Cisco-1.25\n".as_slice(), Refusal::Malformed),
            (b"SSH--x\r\n", Refusal::Malformed),
            (b"SSH-2.0-\r\n", Refusal::Malformed),
            (b"SSH-2.0-a-b\r\n", Refusal::Malformed),
            (b"SSH-2.0-a\tb\r\n", Refusal::Malformed),
            (b"SSH-2.0-\xc3\xa9\r\n", Refusal::Malformed),
            (b"SSH-2.0- x\r\n", Refusal::Malformed),
            (b"SSH-1.5-x\r\n", Refusal::Unsupported),
            (b"SSH-3.0-x\r\n", Refusal::Unsupported),
        ] {
            let id = Identification::parse(line).unwrap();
            assert_eq!(Rfc4253.check(&id), Err(refusal), "{line:?}");
            let text = id.text();
            let ending = line.strip_prefix(text).unwrap();
            assert!(ending == b"\r\n" || ending == b"\n", "{line:?}");
            assert_eq!(id.to_bytes().unwrap(), [text, b"\r\n"].concat());
        }
        let id = Identification::parse(b"SSH-2.0-libssh-0.6.3 a b\r\n").unwrap();
        assert_eq!(
            (id.proto(), id.software(), id.comments()),
            (&b"2.0"[..], &b"libssh-0.6.3"[..], Some(&b"a b"[..]))
        );
        // RFC 4253 says nothing of what the comments hold: any bytes but
        // CR, LF and NUL are read and taken.
        for good in [
            b"SSH-2.0-OpenSSH_9.6\r\n".as_slice(),
            b"SSH-1.99-Cisco1.25\n",
            b"SSH-2.0-x \xff\r\n",
        ] {
            assert_eq!(Rfc4253.check(&Identification::parse(good).unwrap()), Ok(()));
        }
        for (extra, valid) in [(0, true), (1, false)] {
            let software = "a".repeat(MAX_VERSION_LINE - 10 + extra);
            let line = format!("SSH-2.0-{software}\r\n");
            assert_eq!(Identification::parse(line.as_bytes()).is_ok(), valid);
            assert_eq!(Identification::new("2.0", &software, None).is_ok(), valid);
        }
        for (proto, software, comments) in [
            ("2.0", "a b", None),
            ("", "a", None),
            ("2.0", "x", Some("a\rb")),
            ("2.0", "x", Some("a\nb")),
            ("2.0", "x", Some("a\0b")),
        ] {
            assert_eq!(
                Identification::new(proto, software, comments),
                Err(Error::BadVersion)
            );
        }
        let id = Identification::new("2.0", "x", Some("")).unwrap();
        assert_eq!(id.to_bytes().unwrap(), b"SSH-2.0-x \r\n");
        let text = "SSH-2.0-x café\tok 1-2\r\n";
        let id = Identification::parse(text.as_bytes()).unwrap();
        assert_eq!(id.comments(), Some("café\tok 1-2".as_bytes()));
        assert_eq!(id.to_bytes().unwrap(), text.as_bytes());
        let _ = assert_write(&id);
    }

    #[test]
    fn banner_lines() {
        let line = Line::Banner(b"Welcome to the tank farm".to_vec());
        assert_eq!(line.to_bytes().unwrap(), b"Welcome to the tank farm\r\n");
        let _ = assert_write(&line);
        assert_eq!(Line::parse(b"\n"), Ok(Line::Banner(vec![])));
        assert_eq!(Line::parse(b"a\0b\n"), Err(Error::Nul));
        assert_eq!(
            Line::parse(&[b'x'; MAX_BANNER_LINE]),
            Err(Error::LineTooLong)
        );
        let longest = [vec![b'x'; MAX_BANNER_LINE - 1], vec![b'\n']].concat();
        if let Ok(value) = Line::parse(&longest) {
            assert_write(&value).unwrap();
        }
        for bad in [
            b"SSH-2.0-x".as_slice(),
            b"a\nb",
            b"a\0b",
            &[b'x'; MAX_BANNER_LINE],
        ] {
            assert_eq!(
                Line::Banner(bad.to_vec()).to_bytes(),
                Err(Error::Unwritable)
            );
        }
        for text in [
            b"a\rb".to_vec(),
            vec![b'x'; MAX_BANNER_LINE - 1],
            vec![b'x'; MAX_BANNER_LINE - 2],
        ] {
            let _ = assert_write(&Line::Banner(text));
        }
        let line = b"SSH-2.0-OpenSSH_9.6 c\r\n";
        for n in 0..line.len() {
            assert_eq!(Line::parse(&line[..n]), Err(Error::Truncated));
        }
        assert_eq!(
            decode_chunks(
                &mut Stream::new(Lines::new()),
                chunks(line, &[1, 7, 64]),
                |s| assert!(s.allocated() <= 2 * MAX_BANNER_LINE)
            ),
            decode_all(Lines::new, line)
        );
    }

    /// A client's line ends at its first CR or LF. RFC 4253's rules take
    /// one CR at most before the LF; rules that take any number keep the
    /// line, not the CRs, so a run of CRs far longer than the reader's room
    /// is read too. A byte the rules do not allow after a CR is refused as
    /// it comes, and the outcome does not depend on how the bytes are split.
    #[test]
    fn client_lines_end_as_their_rules_allow() {
        struct AnyReturns;
        impl VersionRules for AnyReturns {
            fn check(&self, version: &Identification) -> Result<(), Refusal> {
                Rfc4253.check(version)
            }
            fn longest(&self) -> usize {
                Rfc4253.longest()
            }
            fn carriage_returns(&self) -> CarriageReturns {
                CarriageReturns::Any
            }
        }
        let read = |rules: &dyn VersionRules, input: &[u8]| {
            let make = || Lines::reading(Reading::client(rules));
            let whole = decode_all(make, input);
            let room = rules.longest() + 2;
            let split = decode_chunks(&mut Stream::new(make()), chunks(input, &[1, 7, 64]), |s| {
                assert!(s.allocated() <= 2 * room)
            });
            assert_eq!(split, whole, "{:?}", String::from_utf8_lossy(input));
            match whole {
                (lines, None) => Ok(lines.len()),
                (lines, Some(failure)) if lines.is_empty() => Err(failure),
                other => panic!("{other:?}"),
            }
        };
        let refused = Err(Fail::Protocol(Error::BadVersion));
        let many = [&b"SSH-2.0-x"[..], &[b'\r'; 20 * MAX_VERSION_LINE], b"\n"].concat();
        let cases: [(&[u8], _, _); 8] = [
            (b"SSH-2.0-x\r\n", Ok(1), Ok(1)),
            (b"SSH-2.0-x\n", Ok(1), Ok(1)),
            (b"SSH-2.0-x\r\r\n", refused.clone(), Ok(1)),
            (&many, refused.clone(), Ok(1)),
            (b"SSH-2.0-x\r\rb", refused.clone(), refused.clone()),
            (b"SSH-2.0-x\rb\r\n", refused.clone(), refused.clone()),
            (b"hello\r\r\n", refused.clone(), refused.clone()),
            (b"\r\nSSH-2.0-x\r\n", refused.clone(), refused.clone()),
        ];
        for (input, one, any) in cases {
            assert_eq!(read(&Rfc4253, input), one, "{input:?}");
            assert_eq!(read(&AnyReturns, input), any, "{input:?}");
        }
        // Waiting after CRs is not refusing: the line may still end.
        assert_eq!(read(&AnyReturns, b"SSH-2.0-x\r\r\r"), Ok(0));
    }

    #[test]
    fn packets() {
        let packet = Packet::new(vec![21]);
        let bytes = packet.to_bytes().unwrap();
        assert_eq!(bytes, [0, 0, 0, 12, 10, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(Packet::parse(&bytes), Ok(packet));
        for n in 0..bytes.len() {
            assert_eq!(Packet::parse(&bytes[..n]), Err(Error::Truncated));
        }
        let exact = Packet {
            payload: vec![1, 2, 3],
            padding: vec![9; 8],
        };
        let _ = assert_write(&exact);
        for padding in [0, 3, 5, 256, 300] {
            assert_eq!(
                Packet {
                    payload: vec![1, 2, 3],
                    padding: vec![9; padding]
                }
                .to_bytes(),
                Err(Error::Unwritable)
            );
        }
        for length in [4u32, 13, 35004, u32::MAX] {
            assert_eq!(
                Packet::parse(&length.to_be_bytes()),
                Err(Error::PacketLength(length))
            );
        }
        assert_eq!(Packet::parse(&[0, 0, 0x88, 0xb4]), Err(Error::Truncated));
        for pad in [3, 12] {
            assert_eq!(Packet::parse(&[0, 0, 0, 12, pad]), Err(Error::Padding(pad)));
        }
        assert_eq!(Packet::parse(&[0, 0, 0, 12, 11]), Err(Error::Truncated));
        assert_eq!(
            Packet::parse(&[0, 0, 0x88, 0xb4, 4]),
            Err(Error::PayloadTooLong(34991))
        );
        let _ = assert_write(&Packet::new(vec![2; MAX_PAYLOAD]));
        assert_eq!(
            Packet::new(vec![2; MAX_PAYLOAD + 100]).to_bytes(),
            Err(Error::Unwritable)
        );
    }

    #[test]
    fn messages_round_trip() {
        for m in samples() {
            let payload = m.to_bytes().unwrap();
            assert_eq!(payload[0], m.number());
            let _ = assert_write(&m);
            let packet = Packet::from_message(&m).unwrap();
            assert_eq!(packet.payload, payload);
            let _ = assert_write(&packet);
            for n in 0..payload.len() {
                if matches!(m, Message::Other { .. }) && n > 0 {
                    continue;
                }
                let error = if n == 0 {
                    Error::Empty
                } else {
                    Error::Truncated
                };
                assert_eq!(Message::parse(&payload[..n]), Err(error));
            }
        }
    }

    #[test]
    fn writers_refuse_clipping_and_aliases() {
        let half = "é".repeat(MAX_PAYLOAD / 4);
        let full = vec!["x".repeat(MAX_NAME); 1000];
        for m in [
            Message::Disconnect {
                reason: DisconnectReason::ProtocolError,
                description: half.clone(),
                language: half.clone(),
            },
            Message::Disconnect {
                reason: DisconnectReason::Other(1),
                description: String::new(),
                language: String::new(),
            },
            Message::Debug {
                always_display: true,
                message: format!("a{}", "é".repeat(MAX_PAYLOAD)),
                language: "en".into(),
            },
            Message::Ignore(vec![0; MAX_PAYLOAD * 2]),
            Message::ServiceAccept(half),
            Message::KexInit(KexInit {
                kex_algorithms: full.clone(),
                server_host_key_algorithms: full,
                ..KexInit::default()
            }),
            Message::KexInit(KexInit {
                kex_algorithms: names(&["valid", "a b"]),
                ..KexInit::default()
            }),
            Message::Other {
                number: 1,
                data: vec![0; 3],
            },
            Message::Other {
                number: 21,
                data: vec![0; MAX_PAYLOAD],
            },
            Message::Other {
                number: 99,
                data: vec![0; MAX_PAYLOAD],
            },
        ] {
            assert_eq!(m.to_bytes(), Err(Error::Unwritable));
            let _ = assert_write(&m);
        }
        assert_eq!(
            SshString(vec![0; MAX_PAYLOAD + 1]).to_bytes(),
            Err(Error::Unwritable)
        );
        assert_eq!(
            Mpint::from_signed_bytes(&vec![1; MAX_PAYLOAD + 1]),
            Err(Error::Unwritable)
        );
        assert_eq!(
            Mpint::from_unsigned_bytes(&vec![0xff; MAX_PAYLOAD]),
            Err(Error::Unwritable)
        );
    }

    fn stream() -> Vec<u8> {
        let mut bytes = b"Hello\r\nsecond line\r\nSSH-2.0-x ok\r\n".to_vec();
        for message in samples() {
            Packet::from_message(&message)
                .unwrap()
                .write(&mut bytes)
                .unwrap();
        }
        bytes
    }

    #[test]
    fn stream_reads_exchange_and_sequence_numbers() {
        let bytes = stream();
        assert_eq!(
            decode_chunks(
                &mut Stream::new(Events::new()),
                chunks(&bytes, &[1, 7, 64]),
                |s| assert!(s.allocated() <= 2 * MAX_PACKET)
            ),
            decode_all(Events::new, &bytes)
        );
        let (events, failure) = decode_all(Events::new, &bytes);
        assert_eq!(failure, None);
        assert_eq!(events.len(), 3 + samples().len());
        assert_eq!(events[0], Event::Banner(b"Hello".to_vec()));
        assert_eq!(events[1], Event::Banner(b"second line".to_vec()));
        let Event::Version(id) = &events[2] else {
            panic!()
        };
        assert_eq!(id.comments(), Some(&b"ok"[..]));
        for (i, (event, message)) in events[3..].iter().zip(samples()).enumerate() {
            let Event::Packet { sequence, packet } = event else {
                panic!()
            };
            assert_eq!(*sequence as usize, i);
            assert_eq!(Message::parse(&packet.payload), Ok(message));
        }
        for n in 0..bytes.len() {
            let (prefix, failure) = decode_all(Events::new, &bytes[..n]);
            assert_eq!(prefix, events[..prefix.len()]);
            assert!(matches!(failure, None | Some(Fail::Truncated { .. })));
        }
        let mut dec = Events::after_version();
        dec.sequence = u32::MAX;
        let bytes = Packet::from_message(&Message::NewKeys)
            .unwrap()
            .to_bytes()
            .unwrap();
        assert!(matches!(
            dec.decode(&bytes, false),
            Ok(Step::Item(
                Event::Packet {
                    sequence: u32::MAX,
                    ..
                },
                _
            ))
        ));
        assert_eq!(dec.next_sequence(), 0);
        assert!(dec.in_packets());
    }

    #[test]
    fn stream_reports_errors_once_and_bounds_buffers() {
        let mut stream = Stream::new(Events::new());
        assert_eq!(stream.push(b"SSH-2.0-x\r\n\0\0\0\x05"), 15);
        assert!(matches!(stream.next(), Some(Ok(Event::Version(_)))));
        assert_eq!(
            stream.next(),
            Some(Err(Fail::Protocol(Error::PacketLength(5))))
        );
        assert!(stream.next().is_none());
        assert_eq!(stream.push(b"more"), 4);
        let (items, failure) = decode_all(Events::new, &b"x\r\n".repeat(MAX_BANNER_LINES + 1));
        assert_eq!(items.len(), MAX_BANNER_LINES);
        assert_eq!(failure, Some(Fail::Protocol(Error::TooManyLines)));
        let big = Packet::from_message(&Message::Ignore(vec![1; MAX_DATA]))
            .unwrap()
            .to_bytes()
            .unwrap();
        let bytes = big.repeat(3);
        assert_eq!(
            decode_chunks(
                &mut Stream::new(Events::after_version()),
                chunks(&bytes, &[1, 7, 64]),
                |s| assert!(s.allocated() <= 2 * MAX_PACKET)
            ),
            decode_all(Events::after_version, &bytes)
        );
        assert_eq!(decode_all(Events::after_version, &bytes).0.len(), 3);
        let long_line = vec![b'x'; rounds(200_000)];
        assert_eq!(
            decode_chunks(
                &mut Stream::new(Events::new()),
                chunks(&long_line, &[1, 7, 64]),
                |s| assert!(s.allocated() <= 2 * MAX_PACKET)
            ),
            decode_all(Events::new, &long_line)
        );
        assert_eq!(
            decode_all(Events::new, &long_line).1,
            Some(Fail::Protocol(Error::LineTooLong))
        );
        assert_eq!(
            decode_chunks(
                &mut Stream::new(Frames::<Packet>::new()),
                chunks(&[0, 0, 0x88, 0xb4, 4], &[1, 7, 64]),
                |s| assert!(s.allocated() <= 2 * MAX_PACKET)
            ),
            decode_all(Frames::<Packet>::new, &[0, 0, 0x88, 0xb4, 4])
        );
        assert_eq!(
            decode_all(Events::after_version, &[0, 0, 0x88, 0xb4, 4]).1,
            Some(Fail::Protocol(Error::PayloadTooLong(34_991)))
        );
    }

    #[test]
    fn stream_takes_many_packets_and_partial_suffixes() {
        for size in [rounds(100_000), 4 * (rounds(100_000))] {
            let one = Packet::from_message(&Message::NewKeys)
                .unwrap()
                .to_bytes()
                .unwrap();
            let mut bytes = one.repeat(size);
            bytes.extend_from_slice(&one[..3]);
            let (events, failure) = decode_all(Events::after_version, &bytes);
            assert_eq!(events.len(), size);
            assert_eq!(failure, Some(Fail::Truncated { unread: 3 }));
            assert!(matches!(
                events.last(),
                Some(Event::Packet {
                    sequence,
                    ..
                }) if *sequence as usize == size - 1
            ));
        }
    }

    #[test]
    fn stream_scans_long_lines_once() {
        let mut line = vec![b'x'; MAX_BANNER_LINE - 2];
        line.extend_from_slice(b"\r\n");
        let mut bytes = line.repeat(MAX_BANNER_LINES);
        bytes.extend_from_slice(b"SSH-2.0-x\r\n");
        let mut stream = Stream::new(Events::new());
        let mut banners = 0;

        for part in chunks(&bytes, &[1]) {
            pump(&mut stream, part, |event| match event {
                Event::Banner(text) => {
                    assert_eq!(text, line[..line.len() - 2]);
                    banners += 1;
                }
                Event::Version(_) => {}
                Event::Packet { .. } => panic!(),
            })
            .unwrap();
        }
        assert_eq!(banners, MAX_BANNER_LINES);
        assert_eq!(stream.buffered(), 0);
        assert!(stream.get_ref().in_packets());
        let inspected = stream.get_ref().lines.inspected;
        assert!(
            inspected <= bytes.len(),
            "inspected {inspected} bytes for {} input bytes",
            bytes.len()
        );
    }

    #[test]
    fn fuzz_loop() {
        let mut g = Lcg::new(0x5eed);
        let base = stream();
        let payloads: Vec<_> = samples().iter().map(|m| m.to_bytes().unwrap()).collect();
        let text = |g: &mut Lcg, max| {
            let pool = ["é", "🙂", "\0", "SSH-", ",", " ", "x@y.z"];
            let mut value = g.text(max);
            for _ in 0..g.index(5) {
                value.push_str(pool[g.index(pool.len())]);
            }
            value
        };
        let list = |g: &mut Lcg| (0..g.index(6)).map(|_| text(g, 80)).collect();
        for _ in 0..fictionet::stdlib::test_support::rounds(1000) {
            for sample in &payloads {
                let mut payload = sample.clone();
                mutate(&mut g, &mut payload);
                if let Ok(value) = Message::parse(&payload) {
                    assert_write(&value).unwrap();
                }
            }
            let mut bytes = if g.coin() { g.bytes(300) } else { base.clone() };
            mutate(&mut g, &mut bytes);
            assert_eq!(
                decode_chunks(
                    &mut Stream::new(Events::new()),
                    chunks(&bytes, &[1, 7, 64]),
                    |s| assert!(s.allocated() <= 2 * MAX_PACKET)
                ),
                decode_all(Events::new, &bytes)
            );
            assert_eq!(
                decode_chunks(
                    &mut Stream::new(Events::after_version()),
                    chunks(&bytes, &[1, 7, 64]),
                    |s| assert!(s.allocated() <= 2 * MAX_PACKET)
                ),
                decode_all(Events::after_version, &bytes)
            );
            assert_eq!(
                decode_chunks(
                    &mut Stream::new(Frames::<Packet>::new()),
                    chunks(&bytes, &[1, 7, 64]),
                    |s| assert!(s.allocated() <= 2 * MAX_PACKET)
                ),
                decode_all(Frames::<Packet>::new, &bytes)
            );
            assert_eq!(
                decode_chunks(
                    &mut Stream::new(Lines::new()),
                    chunks(&bytes, &[1, 7, 64]),
                    |s| assert!(s.allocated() <= 2 * MAX_BANNER_LINE)
                ),
                decode_all(Lines::new, &bytes)
            );
            if let Ok(value) = Message::parse(&bytes) {
                assert_write(&value).unwrap();
            }
            if let Ok(value) = Packet::parse(&bytes) {
                assert_write(&value).unwrap();
            }
            if let Ok(value) = Line::parse(&bytes) {
                assert_write(&value).unwrap();
            }
            if let Ok(value) = Identification::parse(&bytes) {
                assert_write(&value).unwrap();
            }
            if let Ok(value) = Mpint::parse(&bytes) {
                assert_write(&value).unwrap();
            }
            if let Ok(value) = NameList::parse(&bytes) {
                assert_write(&value).unwrap();
            }
            if let Ok(value) = SshString::parse(&bytes) {
                assert_write(&value).unwrap();
            }
            if let Ok(value) = Boolean::parse(&bytes) {
                assert_write(&value).unwrap();
            }
            let message = match g.index(7) {
                0 => Message::Disconnect {
                    reason: if g.coin() {
                        DisconnectReason::from_code(g.index(17) as u32)
                    } else {
                        DisconnectReason::Other(g.next() as u32)
                    },
                    description: text(&mut g, 60),
                    language: text(&mut g, 80),
                },
                1 => Message::Debug {
                    always_display: g.coin(),
                    message: text(&mut g, 30),
                    language: text(&mut g, 10),
                },
                2 => Message::ServiceRequest(text(&mut g, 100)),
                3 => Message::KexInit(KexInit {
                    cookie: {
                        let mut cookie = [0; 16];
                        g.fill(&mut cookie);
                        cookie
                    },
                    kex_algorithms: list(&mut g),
                    server_host_key_algorithms: list(&mut g),
                    encryption_client_to_server: list(&mut g),
                    encryption_server_to_client: list(&mut g),
                    mac_client_to_server: list(&mut g),
                    mac_server_to_client: list(&mut g),
                    compression_client_to_server: list(&mut g),
                    compression_server_to_client: list(&mut g),
                    languages_client_to_server: list(&mut g),
                    languages_server_to_client: list(&mut g),
                    first_kex_packet_follows: g.coin(),
                    reserved: g.next() as u32,
                }),
                4 => Message::Other {
                    number: g.next() as u8,
                    data: g.bytes(40),
                },
                5 => Message::Ignore(g.bytes(40)),
                _ => Message::Unimplemented(g.next() as u32),
            };
            let _ = assert_write(&message);
            let _ = assert_write(&NameList(list(&mut g)));
            let packet = Packet {
                payload: g.bytes(40),
                padding: g.bytes(20),
            };
            let _ = assert_write(&packet);
            if let Ok(id) =
                Identification::new(&text(&mut g, 3), &text(&mut g, 10), Some(&text(&mut g, 3)))
            {
                let _ = assert_write(&id);
            }
            let _ = assert_write(&Line::Banner(g.bytes(100)));
        }
    }
    /// Read as C strings, a KEXINIT's name-lists end at their first empty
    /// entry, a NUL at a list's end is dropped and one inside is
    /// refused, and a name that is not UTF-8 is held as long as it came,
    /// so the proposal holds no more than its bound. Read as RFC 4251 has
    /// them, each of those lists is refused. The proposal read is written
    /// back as it was read.
    #[test]
    fn kexinit_lists_are_read_as_the_strings_say() {
        let kexinit = |kex: &[u8]| {
            let mut payload = vec![msg::KEXINIT];
            payload.extend_from_slice(&[7; 16]);
            for list in [kex, b"ssh-ed25519", b"aes128-ctr", b"aes128-ctr"] {
                payload.extend_from_slice(&(list.len() as u32).to_be_bytes());
                payload.extend_from_slice(list);
            }
            for _ in 0..6 {
                payload.extend_from_slice(&[0; 4]);
            }
            payload.extend_from_slice(&[0; 5]);
            payload
        };
        for (kex, read) in [
            (&b"curve25519-sha256,"[..], &["curve25519-sha256"][..]),
            (b"x,,y", &["x"]),
            (b",x", &[]),
            (b"a b,c", &["a b", "c"]),
            (b"x,\xff\xfe", &["x", "??"]),
            (b"\xff,\xff,\xff", &["?", "?", "?"]),
            (b"a@b@c\0", &["a@b@c"]),
        ] {
            let payload = kexinit(kex);
            assert!(KexInit::parse_within(&payload, MAX_PAYLOAD, Strings::Rfc4251).is_err());
            let proposal = KexInit::parse_within(&payload, MAX_PAYLOAD, Strings::Cstrings).unwrap();
            assert_eq!(proposal.kex_algorithms, names(read));
            assert!(proposal.heap() <= KexInit::most_heap(payload.len()));
            let back = proposal.read_payload().unwrap();
            assert_eq!(
                KexInit::parse_within(&back, MAX_PAYLOAD, Strings::Cstrings).unwrap(),
                proposal
            );
        }
        let payload = kexinit(b"curve25519-sha256\0,x");
        assert!(KexInit::parse_within(&payload, MAX_PAYLOAD, Strings::Cstrings).is_err());
    }
}
