//! SDP: reading and writing session descriptions, with no I/O.
//!
//! `SessionDescription` implements `Wire`, and `SessionDescriptions` decodes a
//! body ending at EOF. These are descriptions only. There is no offer/answer
//! state machine, ICE connectivity checking, media transport, or server layer.
//!
//! The Session Description Protocol says what a media session carries and
//! where: which streams (audio, video, data), on which ports, with which
//! codecs. It is not sent on its own. It rides as the body of a SIP
//! INVITE, an RTSP DESCRIBE reply, or a WebRTC offer and answer. A
//! description is a list of text lines, each a single letter, an `=`, and
//! a value, in an order the specification fixes. This module follows
//! RFC 8866, and RFC 8839 for ICE candidates.
//!
//! Nothing here reads a socket. A world that plays a SIP phone takes the
//! body of an INVITE, reads it with [`SessionDescription::parse`] (or a
//! [`Stream<SessionDescriptions>`](fictionet::stdlib::codec::Stream), with a body ending at EOF),
//! picks the streams and codecs it will take, and writes its answer with
//! [`SessionDescription::write`].
//! Which codecs a world accepts, and what it does with the media, is up
//! to world code.
//!
//! Every reader checks the line order, each field's syntax and the size
//! limits below, because the agent can send any bytes it likes. Lines may
//! end with CRLF or a bare LF, as RFC 8866 asks parsers to accept. The
//! writer emits CRLF, puts lines in the order the RFC requires, and
//! refuses a description it cannot write so that it reads back the same.
//! Whatever the reader accepts, the writer can write: no line it writes is
//! longer than the line it read, and [`MAX_LEN`] counts line endings as
//! the writer writes them.
//!
//! `k=` lines are obsolete. RFC 8866 says a reader must drop them and a
//! writer must not write them, so the reader checks where they come and
//! then drops them, and a description has no field for them.
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::protocols::sdp::{Direction, SessionDescription};
//!
//! let offer = b"v=0\r\n\
//!     o=alice 2890844526 2890844526 IN IP4 198.51.100.1\r\n\
//!     s= \r\n\
//!     c=IN IP4 198.51.100.1\r\n\
//!     t=0 0\r\n\
//!     m=audio 49170 RTP/AVP 0 96\r\n\
//!     a=rtpmap:96 opus/48000/2\r\n\
//!     a=sendonly\r\n";
//! let offer = SessionDescription::parse(offer).unwrap();
//! let audio = &offer.media[0];
//! assert_eq!(audio.port, 49170);
//! assert_eq!(audio.formats, ["0", "96"]);
//! let opus = audio.rtpmap("96").unwrap();
//! assert_eq!((opus.encoding.as_str(), opus.clock_rate), ("opus", 48000));
//! assert_eq!(offer.direction(audio), Direction::SendOnly);
//!
//! // The answer: the same stream, which this side only receives.
//! let mut answer = offer.clone();
//! answer.origin.username = "bob".into();
//! answer.origin.address = "203.0.113.5".into();
//! answer.connection.as_mut().unwrap().address = "203.0.113.5".into();
//! let media = &mut answer.media[0];
//! media.port = 3456;
//! media.attributes.retain(|a| Direction::from_attribute(a).is_none());
//! media.attributes.push(Direction::RecvOnly.to_attribute());
//! let bytes = answer.to_bytes().unwrap();
//! assert!(bytes.starts_with(b"v=0\r\no=bob 2890844526 2890844526 IN IP4 203.0.113.5\r\n"));
//! assert!(bytes.ends_with(b"m=audio 3456 RTP/AVP 0 96\r\na=rtpmap:96 opus/48000/2\r\na=recvonly\r\n"));
//! assert_eq!(SessionDescription::parse(&bytes), Ok(answer));
//! ```

extern crate alloc;

use alloc::{
    string::{String, ToString},
    vec,
    vec::Vec,
};
use fictionet::stdlib::codec::ascii;
use fictionet::stdlib::codec::{self, Decode, Wire};

/// The media type SDP bodies carry, in a `Content-Type` header.
pub const MIME_TYPE: &str = "application/sdp";
/// The most bytes a description may hold, line endings included. Each
/// line ending counts as two bytes, as the writer writes it, even when it
/// is a bare LF or missing at the end.
pub const MAX_LEN: usize = 128 * 1024;
/// The most lines a description may hold.
pub const MAX_LINES: usize = 4096;
/// The longest line, from its type letter to the last byte before its
/// line ending.
pub const MAX_LINE_LEN: usize = 4096;

/// One session description: the session-level lines, its time
/// descriptions and its media descriptions. Each field is named for the
/// line it comes from.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SessionDescription {
    /// `o=`: who made the session, and its identifier and version.
    pub origin: Origin,
    /// `s=`: the session's name. A single space when it has none.
    pub name: String,
    /// `i=`: a description of the session.
    pub information: Option<String>,
    /// `u=`: a URI with more about the session, as RFC 3986 writes a URI
    /// reference.
    pub uri: Option<String>,
    /// `e=` lines: email addresses to contact, each an address alone,
    /// `addr (Name)` or `Name <addr>`. The address is a plain RFC 5322
    /// address, without comments or the obsolete forms.
    pub emails: Vec<String>,
    /// `p=` lines: phone numbers to contact, such as `+1 617 555-6011`,
    /// alone, followed by `(Name)`, or written `Name <number>`.
    pub phones: Vec<String>,
    /// `c=`: where the media goes, for media descriptions without their
    /// own `c=` line. At the session level it names one address: no
    /// `/count`.
    pub connection: Option<Connection>,
    /// `b=` lines: the session's bandwidth.
    pub bandwidths: Vec<Bandwidth>,
    /// `t=` lines, each with its `r=` and `z=` lines. A description needs
    /// at least one.
    pub times: Vec<Timing>,
    /// `a=` lines at the session level.
    pub attributes: Vec<Attribute>,
    /// The media descriptions, each starting with an `m=` line.
    pub media: Vec<Media>,
}

/// The `o=` line: who made the session and which version this is.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Origin {
    /// The user's login on the host that made the session, or `-`.
    pub username: String,
    /// A number that, with the username and address, names the session.
    pub session_id: u64,
    /// Raised each time the description changes.
    pub session_version: u64,
    /// The network type, usually `IN` (Internet).
    pub net_type: String,
    /// The address type, usually `IP4` or `IP6`.
    pub addr_type: String,
    /// The address or name of the host that made the session. For `IP4`
    /// and `IP6` it is an address of that type or a domain name.
    pub address: String,
}

/// A `c=` line: where media is sent.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Connection {
    /// The network type, usually `IN`.
    pub net_type: String,
    /// The address type, usually `IP4` or `IP6`.
    pub addr_type: String,
    /// The address, as written. For `IP4` and `IP6` it is an IP address
    /// or a domain name, and only a multicast address carries more: an
    /// `IP4` one needs `/ttl` (0 to 255), and either may end in `/count`
    /// at the media level.
    pub address: String,
}

/// A `b=` line: how much bandwidth the session or a stream may use.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Bandwidth {
    /// The bandwidth type, such as `CT`, `AS` or `TIAS`.
    pub kind: String,
    /// The amount, in kilobits per second for `CT` and `AS`.
    pub value: u64,
}

/// A time description: a `t=` line and the `r=` and `z=` lines after it.
/// Times are seconds since 1900, as NTP counts them, and 0 means
/// unbounded. RFC 8866 writes a time with at least ten digits, so a time
/// other than 0 is at least [`MIN_TIME`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Timing {
    /// When the session starts, or 0.
    pub start: u64,
    /// When the session stops, or 0.
    pub stop: u64,
    /// `r=` lines: how the session repeats.
    pub repeats: Vec<Repeat>,
    /// The `z=` line: changes of time zone offset the repeats follow. An
    /// empty list writes no line. A `z=` line needs at least one `r=`
    /// line before it, so zones without repeats cannot be written.
    pub zones: Vec<ZoneAdjustment>,
}

/// The smallest time other than 0 a `t=` or `z=` line may hold: the
/// smallest number with ten digits.
pub const MIN_TIME: u64 = 1_000_000_000;

/// An `r=` line. The reader turns the `d`, `h`, `m` and `s` units into
/// seconds. The writer writes each value in the largest unit that divides
/// it, so `90000` is written `25h`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Repeat {
    /// Seconds between repeats. Never 0.
    pub interval: u64,
    /// How many seconds each repeat lasts.
    pub duration: u64,
    /// When each repeat starts, in seconds after the start time. At least
    /// one.
    pub offsets: Vec<u64>,
}

/// One time and offset pair of a `z=` line.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ZoneAdjustment {
    /// When the adjustment takes effect, in seconds since 1900. At least
    /// [`MIN_TIME`].
    pub time: u64,
    /// The change in seconds, often negative.
    pub offset: i64,
}

/// A media description: an `m=` line and the lines after it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Media {
    /// The media type: `audio`, `video`, `text`, `application` or
    /// `message`.
    pub kind: String,
    /// The transport port. 0 means the stream is turned down.
    pub port: u16,
    /// How many ports from `port` the stream uses, when the line says.
    /// Never 0.
    pub port_count: Option<u16>,
    /// The transport protocol, such as `RTP/AVP` or `UDP/TLS/RTP/SAVPF`.
    pub proto: String,
    /// The formats offered, in order of preference. At least one. When
    /// `proto` has an `RTP` part, such as `RTP/AVP`, these are payload
    /// type numbers, 0 to [`MAX_PAYLOAD_TYPE`].
    pub formats: Vec<String>,
    /// `i=`: a title for the stream.
    pub information: Option<String>,
    /// `c=` lines for this stream. More than one only when each is an IP
    /// multicast address, for the layers of a layered encoding.
    pub connections: Vec<Connection>,
    /// `b=` lines for this stream.
    pub bandwidths: Vec<Bandwidth>,
    /// `a=` lines for this stream.
    pub attributes: Vec<Attribute>,
}

/// An `a=` line: a name, and a value after a colon if it has one.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Attribute {
    /// The attribute's name, such as `rtpmap` or `sendrecv`.
    pub name: String,
    /// Everything after the first colon, if there is one.
    pub value: Option<String>,
}

impl Attribute {
    /// An attribute with a value: `a=name:value`.
    pub fn new(name: &str, value: &str) -> Attribute {
        Attribute {
            name: name.to_string(),
            value: Some(value.to_string()),
        }
    }

    /// An attribute with no value: `a=name`.
    pub fn flag(name: &str) -> Attribute {
        Attribute {
            name: name.to_string(),
            value: None,
        }
    }
}

/// Why bytes are not a session description, why a description cannot
/// be written, or why an attribute is not the kind a typed helper reads.
/// Lines count from 1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The description is longer than [`MAX_LEN`].
    TooLong,
    /// The description has more than [`MAX_LINES`] lines.
    TooManyLines,
    /// A line is longer than [`MAX_LINE_LEN`].
    LineTooLong {
        /// The line's number.
        line: usize,
    },
    /// A line does not start with a lowercase letter and `=`. An empty
    /// line is one.
    FieldLine {
        /// The line's number.
        line: usize,
    },
    /// A line's type letter is not one SDP defines. RFC 8866 asks a parser
    /// to reject the whole description.
    UnknownType {
        /// The line's number.
        line: usize,
        /// The type letter.
        kind: char,
    },
    /// A line's value is not UTF-8. Other character sets, which
    /// `a=charset` can name, are not read: a session-level `a=charset`
    /// that names another one is refused, at its own line, when the `s=`
    /// or an `i=` line holds anything but ASCII.
    Encoding {
        /// The line's number.
        line: usize,
    },
    /// A line's value breaks the syntax of its type.
    Syntax {
        /// The line's number.
        line: usize,
        /// The type letter.
        kind: char,
    },
    /// A line comes where its type may not, such as a second `s=` or an
    /// `a=` before the first `t=`. A second direction attribute in one
    /// scope, or a second `rtpmap` or `fmtp` for one format, is one too.
    Order {
        /// The line's number.
        line: usize,
        /// The type letter.
        kind: char,
    },
    /// A required line is missing: `v=`, `o=`, `s=` or `t=`, or a `c=`
    /// for a media description when the session has none.
    Missing(char),
    /// An attribute is not the kind a typed helper reads, or the helper's
    /// fields cannot be written as one.
    Attribute,
}

fictionet::error_display!(Error, f, {
    Error::TooLong => write!(f, "description longer than {MAX_LEN} bytes"),
    Error::TooManyLines => write!(f, "description has more than {MAX_LINES} lines"),
    Error::LineTooLong { line } => {
        write!(f, "line {line} is longer than {MAX_LINE_LEN} bytes")
    }
    Error::FieldLine { line } => {
        write!(f, "line {line} is not a type letter, '=' and a value")
    }
    Error::UnknownType { line, kind } => write!(f, "line {line} has unknown type '{kind}'"),
    Error::Encoding { line } => write!(f, "line {line} is not UTF-8"),
    Error::Syntax { line, kind } => write!(f, "line {line} is a malformed '{kind}=' line"),
    Error::Order { line, kind } => write!(f, "line {line}: '{kind}=' is not allowed here"),
    Error::Missing(kind) => write!(f, "required '{kind}=' line missing"),
    Error::Attribute => f.write_str("malformed SDP attribute"),
});

// The order of lines. A stage is the rank of the last line read; a line
// may follow if its rank is higher, or the same and its type repeats.
const V: u8 = 1;
const O: u8 = 2;
const S: u8 = 3;
const I: u8 = 4;
const U: u8 = 5;
const E: u8 = 6;
const P: u8 = 7;
const C: u8 = 8;
const B: u8 = 9;
const T: u8 = 10;
const R: u8 = 11;
const Z: u8 = 12;
const K: u8 = 13;
const A: u8 = 14;
const M: u8 = 15;
const MI: u8 = 16;
const MC: u8 = 17;
const MB: u8 = 18;
const MK: u8 = 19;
const MA: u8 = 20;

/// The stage after a line of type `kind` at stage `cur`, or `None` if the
/// line may not come there.
fn next_stage(cur: u8, kind: u8) -> Option<u8> {
    let media = cur >= M;
    let (rank, repeats) = match (kind, media) {
        (b'v', _) => return (cur == 0).then_some(V),
        (b'o', _) => return (cur == V).then_some(O),
        (b's', _) => return (cur == O).then_some(S),
        (b'm', _) => return (cur >= T).then_some(M),
        (b't', false) => return (S..=Z).contains(&cur).then_some(T),
        (b'r', false) => return (cur == T || cur == R).then_some(R),
        (b'z', false) => return (cur == R).then_some(Z),
        (b'i', false) => (I, false),
        (b'u', false) => (U, false),
        (b'e', false) => (E, true),
        (b'p', false) => (P, true),
        (b'c', false) => (C, false),
        (b'b', false) => (B, true),
        (b'k', false) => (K, false),
        (b'a', false) => (A, true),
        (b'i', true) => (MI, false),
        (b'c', true) => (MC, true),
        (b'b', true) => (MB, true),
        (b'k', true) => (MK, false),
        (b'a', true) => (MA, true),
        _ => return None,
    };
    let floor = if media {
        M
    } else if rank >= K {
        T
    } else {
        S
    };
    (cur >= floor && (cur < rank || (cur == rank && repeats))).then_some(rank)
}

/// Reads one session description and emits it at EOF.
///
/// Use a fresh [`codec::Stream`] for each body. Complete lines are consumed
/// as they arrive. The input capacity is [`MAX_LINE_LEN`] plus CRLF.
/// Parsed state is bounded by [`MAX_LEN`] and [`MAX_LINES`]. As in
/// [`SessionDescription::parse`], bare LF and a final line without an
/// ending are accepted. Each ending counts as CRLF toward [`MAX_LEN`].
/// Syntax, limit, and missing-field errors end the body with [`Error`].
#[derive(Debug)]
pub struct SessionDescriptions {
    description: Option<Description>,
    total: usize,
    lines: usize,
    scanned: usize,
}

impl Default for SessionDescriptions {
    fn default() -> Self {
        Self::new()
    }
}

impl SessionDescriptions {
    /// Creates a decoder for one body.
    pub fn new() -> Self {
        Self {
            description: Some(Description::default()),
            total: 0,
            lines: 0,
            scanned: 0,
        }
    }

    fn line(
        &mut self,
        bytes: &[u8],
        used: usize,
    ) -> Result<codec::Step<SessionDescription>, Error> {
        let text = bytes.strip_suffix(b"\r").unwrap_or(bytes);
        let total = self
            .total
            .checked_add(text.len())
            .and_then(|n| n.checked_add(2))
            .ok_or(Error::TooLong)?;
        if total > MAX_LEN {
            return Err(Error::TooLong);
        }
        self.total = total;
        self.lines = self.lines.checked_add(1).ok_or(Error::TooManyLines)?;
        if self.lines > MAX_LINES {
            return Err(Error::TooManyLines);
        }
        if text.len() > MAX_LINE_LEN {
            return Err(Error::LineTooLong { line: self.lines });
        }
        if let Some(description) = &mut self.description {
            description.read_line(text, self.lines)?;
        }
        self.scanned = 0;
        Ok(codec::Step::Skip(used))
    }
}

impl Decode for SessionDescriptions {
    type Item = SessionDescription;
    type Error = Error;
    const NAME: &'static str = "SDP";

    fn capacity(&self) -> usize {
        MAX_LINE_LEN + 2
    }

    /// Counts consumed line bytes, including their canonical CRLF endings.
    fn held(&self) -> usize {
        if self.description.is_some() {
            self.total
        } else {
            0
        }
    }

    fn decode(
        &mut self,
        input: &[u8],
        eof: bool,
    ) -> Result<codec::Step<SessionDescription>, Error> {
        if self.description.is_none() {
            return Ok(codec::Step::End);
        }
        // Resume at the first new byte. No line is copied while waiting.
        for (i, &byte) in input.iter().enumerate().skip(self.scanned) {
            let used = i.checked_add(1).ok_or(Error::TooLong)?;
            let bare_lf =
                byte == b'\n' && i.checked_sub(1).and_then(|n| input.get(n)) != Some(&b'\r');
            if self
                .total
                .saturating_add(used)
                .saturating_add(usize::from(bare_lf))
                > MAX_LEN
            {
                return Err(Error::TooLong);
            }
            if byte == b'\n' {
                return self.line(input.get(..i).unwrap_or_default(), used);
            }
            if used > MAX_LINE_LEN + 1 {
                return Err(Error::LineTooLong {
                    line: self.lines.saturating_add(1),
                });
            }
        }
        self.scanned = input.len();
        if !eof {
            return Ok(codec::Step::Need);
        }
        if !input.is_empty() {
            return self.line(input, input.len());
        }
        let Some(description) = self.description.take() else {
            return Ok(codec::Step::End);
        };
        Ok(codec::Step::Item(description.finish()?, 0))
    }
}

/// Parsed lines of one description.
#[derive(Debug, Default)]
struct Description {
    stage: u8,
    desc: SessionDescription,
    /// The line of a session-level `a=charset` that names a character set
    /// other than UTF-8.
    charset: Option<usize>,
}

impl Description {
    fn finish(self) -> Result<SessionDescription, Error> {
        match self.stage {
            0 => return Err(Error::Missing('v')),
            V => return Err(Error::Missing('o')),
            O => return Err(Error::Missing('s')),
            s if s < T => return Err(Error::Missing('t')),
            _ => {}
        }
        let desc = self.desc;
        if desc.connection.is_none() && desc.media.iter().any(|m| m.connections.is_empty()) {
            return Err(Error::Missing('c'));
        }
        if let Some(line) = self.charset
            && !desc.text_is_ascii()
        {
            return Err(Error::Encoding { line });
        }
        Ok(desc)
    }

    fn read_line(&mut self, line: &[u8], n: usize) -> Result<(), Error> {
        let (&kind, rest) = line.split_first().ok_or(Error::FieldLine { line: n })?;
        if !kind.is_ascii_lowercase() || rest.first() != Some(&b'=') {
            return Err(Error::FieldLine { line: n });
        }
        let k = char::from(kind);
        if !b"vosiuepcbtrzkam".contains(&kind) {
            return Err(Error::UnknownType { line: n, kind: k });
        }
        let value = core::str::from_utf8(&rest[1..]).map_err(|_| Error::Encoding { line: n })?;
        let stage = next_stage(self.stage, kind).ok_or(Error::Order { line: n, kind: k })?;
        self.stage = stage;
        self.apply(stage, value)
            .ok_or(Error::Syntax { line: n, kind: k })?;
        let d = &self.desc;
        match stage {
            A => {
                let (last, earlier) = d.attributes.split_last().unwrap_or((&EMPTY_ATTRIBUTE, &[]));
                if conflicts(earlier, last) {
                    return Err(Error::Order { line: n, kind: k });
                }
                if self.charset.is_none() && names_other_charset(last) {
                    self.charset = Some(n);
                }
            }
            MA => {
                let attributes = d.media.last().map_or(&[][..], |m| &m.attributes[..]);
                let (last, earlier) = attributes.split_last().unwrap_or((&EMPTY_ATTRIBUTE, &[]));
                if conflicts(earlier, last) {
                    return Err(Error::Order { line: n, kind: k });
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// Stores a line's value in the description, or `None` if it is
    /// malformed.
    fn apply(&mut self, stage: u8, value: &str) -> Option<()> {
        let d = &mut self.desc;
        match stage {
            V => (value == "0").then_some(())?,
            O => d.origin = parse_origin(value)?,
            S => d.name = text(value)?,
            I => d.information = Some(text(value)?),
            U => d.uri = Some(is_uri_reference(value).then(|| value.to_string())?),
            E => d.emails.push(is_email(value).then(|| value.to_string())?),
            P => d
                .phones
                .push(is_phone_number(value).then(|| value.to_string())?),
            C => d.connection = Some(parse_connection(value).filter(|c| is_connection(c, true))?),
            B => d.bandwidths.push(parse_bandwidth(value)?),
            T => {
                let (start, stop) = value.split_once(' ')?;
                d.times.push(Timing {
                    start: start_time(start)?,
                    stop: start_time(stop)?,
                    ..Timing::default()
                });
            }
            R => d.times.last_mut()?.repeats.push(parse_repeat(value)?),
            Z => d.times.last_mut()?.zones = parse_zones(value)?,
            // Obsolete: checked, then dropped, as RFC 8866 says.
            K | MK => is_text(value).then_some(())?,
            A => d.attributes.push(parse_attribute(value)?),
            M => d.media.push(parse_media(value)?),
            _ => {
                let m = d.media.last_mut()?;
                match stage {
                    MI => m.information = Some(text(value)?),
                    MC => {
                        let c = parse_connection(value).filter(|c| is_connection(c, false))?;
                        is_layer(&m.connections, &c).then_some(())?;
                        m.connections.push(c);
                    }
                    MB => m.bandwidths.push(parse_bandwidth(value)?),
                    _ => m.attributes.push(parse_attribute(value)?),
                }
            }
        }
        Some(())
    }
}

static EMPTY_ATTRIBUTE: Attribute = Attribute {
    name: String::new(),
    value: None,
};

/// Whether `a` cannot follow `earlier` in one scope: a second direction
/// attribute, or a second `rtpmap` or `fmtp` for the same format (RFC
/// 8866, sections 6.6, 6.7 and 6.15).
fn conflicts(earlier: &[Attribute], a: &Attribute) -> bool {
    if Direction::from_attribute(a).is_some() {
        return earlier
            .iter()
            .any(|e| Direction::from_attribute(e).is_some());
    }
    fn format(a: &Attribute) -> Option<&str> {
        a.value.as_deref().map(|v| v.split(' ').next().unwrap_or(v))
    }
    match a.name.as_str() {
        "rtpmap" | "fmtp" if a.value.is_some() => {
            let f = format(a);
            earlier.iter().any(|e| e.name == a.name && format(e) == f)
        }
        _ => false,
    }
}

/// Whether `a` is an `a=charset` naming a character set other than UTF-8.
fn names_other_charset(a: &Attribute) -> bool {
    a.name == "charset"
        && a.value
            .as_deref()
            .is_some_and(|v| !v.eq_ignore_ascii_case("UTF-8"))
}

/// Whether `c` may join a media description's `c=` lines `before`: the
/// first always may, and more only when all are IP multicast addresses
/// (RFC 8866, section 5.7).
fn is_layer(before: &[Connection], c: &Connection) -> bool {
    match before.first() {
        None => true,
        Some(first) => is_multicast(first) && is_multicast(c),
    }
}

fn parse_origin(value: &str) -> Option<Origin> {
    let mut it = value.split(' ');
    let o = Origin {
        username: non_ws(it.next()?)?,
        session_id: number(it.next()?)?,
        session_version: number(it.next()?)?,
        net_type: token(it.next()?)?,
        addr_type: token(it.next()?)?,
        address: non_ws(it.next()?)?,
    };
    (it.next().is_none() && is_origin_address(&o.addr_type, &o.address)).then_some(o)
}

fn parse_connection(value: &str) -> Option<Connection> {
    let mut it = value.split(' ');
    let c = Connection {
        net_type: token(it.next()?)?,
        addr_type: token(it.next()?)?,
        address: non_ws(it.next()?)?,
    };
    it.next().is_none().then_some(c)
}

fn parse_bandwidth(value: &str) -> Option<Bandwidth> {
    let (kind, n) = value.split_once(':')?;
    Some(Bandwidth {
        kind: token(kind)?,
        value: number(n)?,
    })
}

fn parse_repeat(value: &str) -> Option<Repeat> {
    let mut it = value.split(' ');
    let interval = it.next()?;
    if interval.starts_with('0') {
        return None;
    }
    let interval = typed_time(interval)?;
    let duration = typed_time(it.next()?)?;
    let offsets = it.map(typed_time).collect::<Option<Vec<u64>>>()?;
    (!offsets.is_empty()).then_some(Repeat {
        interval,
        duration,
        offsets,
    })
}

fn parse_zones(value: &str) -> Option<Vec<ZoneAdjustment>> {
    let mut it = value.split(' ');
    let mut zones = Vec::new();
    while let Some(time) = it.next() {
        let offset = it.next()?;
        let offset = match offset.strip_prefix('-') {
            Some(m) => 0i64.checked_sub_unsigned(typed_time(m)?)?,
            None => i64::try_from(typed_time(offset)?).ok()?,
        };
        zones.push(ZoneAdjustment {
            time: ntp_time(time)?,
            offset,
        });
    }
    (!zones.is_empty()).then_some(zones)
}

fn parse_media(value: &str) -> Option<Media> {
    let mut it = value.split(' ');
    let kind = token(it.next()?)?;
    let port = it.next()?;
    let (port, port_count) = match port.split_once('/') {
        Some((p, n)) => (p, Some(n)),
        None => (port, None),
    };
    let port = u16::try_from(number(port)?).ok()?;
    let port_count = match port_count {
        Some(n) => Some(u16::try_from(integer(n)?).ok().filter(|&n| n > 0)?),
        None => None,
    };
    let proto = it.next()?;
    if !is_proto(proto) {
        return None;
    }
    let formats = it.map(token).collect::<Option<Vec<String>>>()?;
    if formats.is_empty() || !formats_fit(proto, &formats) {
        return None;
    }
    Some(Media {
        kind,
        port,
        port_count,
        proto: proto.to_string(),
        formats,
        ..Media::default()
    })
}

fn parse_attribute(value: &str) -> Option<Attribute> {
    Some(match value.split_once(':') {
        Some((name, v)) => Attribute {
            name: token(name)?,
            value: Some(text(v)?),
        },
        None => Attribute {
            name: token(value)?,
            value: None,
        },
    })
}

// Field syntax, shared by the reader and the writer.

/// `token`: one or more of the characters RFC 8866 allows in names.
fn is_token(s: &str) -> bool {
    !s.is_empty()
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`{|}~".contains(&b))
}

/// `non-ws-string`: visible characters, no spaces or controls.
fn is_non_ws(s: &str) -> bool {
    !s.is_empty() && s.chars().all(|c| !c.is_ascii() || c.is_ascii_graphic())
}

/// `byte-string`: anything but NUL, CR and LF, at least one byte.
fn is_text(s: &str) -> bool {
    !s.is_empty() && !s.contains(['\0', '\r', '\n'])
}

/// `proto`: tokens joined by `/`.
fn is_proto(s: &str) -> bool {
    s.split('/').all(is_token)
}

/// Whether a protocol carries RTP, so its formats are payload types:
/// `RTP/AVP`, `RTP/SAVPF`, `UDP/TLS/RTP/SAVPF` and the like.
fn is_rtp(proto: &str) -> bool {
    proto.split('/').any(|p| p == "RTP")
}

/// Whether `formats` suit `proto`: for RTP, each a payload type number.
fn formats_fit(proto: &str, formats: &[String]) -> bool {
    !is_rtp(proto)
        || formats
            .iter()
            .all(|f| integer(f).is_some_and(|p| p <= u64::from(MAX_PAYLOAD_TYPE)))
}

/// `FQDN`: four or more letters, digits, `-` and `.`.
fn is_fqdn(s: &str) -> bool {
    s.len() >= 4
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'.')
}

/// The `o=` address: for `IP4` and `IP6`, an address of that type or a
/// domain name (RFC 8866, section 5.2); for other types, any
/// `non-ws-string`.
fn is_origin_address(addr_type: &str, a: &str) -> bool {
    match addr_type {
        "IP4" => a.parse::<core::net::Ipv4Addr>().is_ok() || is_fqdn(a),
        "IP6" => a.parse::<core::net::Ipv6Addr>().is_ok() || is_fqdn(a),
        _ => is_non_ws(a),
    }
}

/// A `c=` line's fields, with the address rules of RFC 8866, section 5.7,
/// for `IP4` and `IP6`. `session` says it is the session-level line, which
/// may not name several addresses.
fn is_connection(c: &Connection, session: bool) -> bool {
    if !(is_token(&c.net_type) && is_token(&c.addr_type) && is_non_ws(&c.address)) {
        return false;
    }
    let v6 = match c.addr_type.as_str() {
        "IP4" => false,
        "IP6" => true,
        _ => return true,
    };
    let mut parts = c.address.split('/');
    let base = parts.next().unwrap_or("");
    let (first, second, third) = (parts.next(), parts.next(), parts.next());
    // `numaddr`, which only the media level may give.
    let count = |n: Option<&str>| n.is_none() || (!session && n.and_then(integer).is_some());
    if v6 {
        match base.parse::<core::net::Ipv6Addr>() {
            Ok(ip) if ip.is_multicast() => second.is_none() && count(first),
            Ok(_) => first.is_none(),
            Err(_) => first.is_none() && is_fqdn(base),
        }
    } else {
        match base.parse::<core::net::Ipv4Addr>() {
            Ok(ip) if ip.is_multicast() => {
                // `ttl`: "0", or up to three digits with no leading zero,
                // and at most 255.
                let ttl = first.and_then(integer).is_some_and(|t| t <= 255);
                ttl && third.is_none() && count(second)
            }
            Ok(_) => first.is_none(),
            Err(_) => first.is_none() && is_fqdn(base),
        }
    }
}

/// Whether a connection is an IP multicast address.
fn is_multicast(c: &Connection) -> bool {
    let base = c.address.split('/').next().unwrap_or("");
    match c.addr_type.as_str() {
        "IP4" => base
            .parse::<core::net::Ipv4Addr>()
            .is_ok_and(|ip| ip.is_multicast()),
        "IP6" => base
            .parse::<core::net::Ipv6Addr>()
            .is_ok_and(|ip| ip.is_multicast()),
        _ => false,
    }
}

/// RFC 3986 characters: unreserved ones, sub-delims, `%` and two hex
/// digits, and the bytes in `extra`.
fn is_uri_chars(s: &str, extra: &[u8]) -> bool {
    ascii::is_uri_component(s.as_bytes(), extra)
}

/// RFC 3986 `scheme`: a letter, then letters, digits, `+`, `-` and `.`.
fn is_scheme(s: &str) -> bool {
    let mut b = s.bytes();
    b.next().is_some_and(|c| c.is_ascii_alphabetic())
        && b.all(|c| c.is_ascii_alphanumeric() || c == b'+' || c == b'-' || c == b'.')
}

/// RFC 3986 `authority`: `[userinfo@]host[:port]`.
fn is_authority(a: &str) -> bool {
    let host_port = match a.rsplit_once('@') {
        Some((user, rest)) => {
            if !is_uri_chars(user, b":") {
                return false;
            }
            rest
        }
        None => a,
    };
    let (host_ok, port) = match host_port.strip_prefix('[') {
        Some(r) => match r.split_once(']') {
            Some((literal, after)) => (ascii::is_uri_ip_literal(literal), after),
            None => return false,
        },
        None => match host_port.rfind(':') {
            Some(i) => (is_uri_chars(&host_port[..i], b""), &host_port[i..]),
            None => (is_uri_chars(host_port, b""), ""),
        },
    };
    let port_ok = port.is_empty()
        || port
            .strip_prefix(':')
            .is_some_and(|p| p.bytes().all(|b| b.is_ascii_digit()));
    host_ok && port_ok
}

/// RFC 3986 `URI-reference`, not empty: a URI, or a relative reference.
fn is_uri_reference(s: &str) -> bool {
    if s.is_empty() {
        return false;
    }
    let (rest, fragment) = s.split_once('#').unwrap_or((s, ""));
    let (rest, query) = rest.split_once('?').unwrap_or((rest, ""));
    if !is_uri_chars(fragment, b":@/?") || !is_uri_chars(query, b":@/?") {
        return false;
    }
    // A colon before any slash ends a scheme. A relative reference's
    // first segment may not hold one.
    let hier = match rest.find([':', '/']) {
        Some(i) if rest.as_bytes()[i] == b':' => {
            if !is_scheme(&rest[..i]) {
                return false;
            }
            &rest[i + 1..]
        }
        _ => rest,
    };
    match hier.strip_prefix("//") {
        Some(after) => {
            let (authority, path) = after.find('/').map_or((after, ""), |i| after.split_at(i));
            is_authority(authority) && is_uri_chars(path, b":@/")
        }
        None => is_uri_chars(hier, b":@/"),
    }
}

/// `email-safe`: any character but NUL, CR, LF, `(`, `)`, `<` and `>`.
fn is_email_safe(c: char) -> bool {
    !matches!(c, '\0' | '\r' | '\n' | '(' | ')' | '<' | '>')
}

/// RFC 5322 `atext`, with the UTF-8 that RFC 6532 adds.
fn is_atext(c: char) -> bool {
    !c.is_ascii() || c.is_ascii_alphanumeric() || "!#$%&'*+-/=?^_`{|}~".contains(c)
}

/// RFC 5322 `dot-atom-text`.
fn is_dot_atom(s: &str) -> bool {
    !s.is_empty()
        && s.split('.')
            .all(|p| !p.is_empty() && p.chars().all(is_atext))
}

/// The length of the RFC 5322 `quoted-string` at the start of `s`.
fn quoted_len(s: &str) -> Option<usize> {
    let mut it = s.char_indices();
    (it.next()?.1 == '"').then_some(())?;
    while let Some((i, c)) = it.next() {
        match c {
            '"' => return Some(i + 1),
            '\\' => {
                let (_, q) = it.next()?;
                (q == ' ' || q == '\t' || !q.is_ascii() || q.is_ascii_graphic()).then_some(())?;
            }
            ' ' | '\t' => {}
            c if !c.is_ascii() || (c.is_ascii_graphic() && c != '\\') => {}
            _ => return None,
        }
    }
    None
}

/// RFC 5322 `addr-spec`, without comments, folding or obsolete forms.
fn is_addr_spec(s: &str) -> bool {
    let (local_ok, domain) = match quoted_len(s) {
        Some(n) => (true, s[n..].strip_prefix('@')),
        None => match s.split_once('@') {
            Some((local, domain)) => (is_dot_atom(local), Some(domain)),
            None => return false,
        },
    };
    let Some(domain) = domain else { return false };
    let literal = |d: &str| {
        d.strip_prefix('[')
            .and_then(|d| d.strip_suffix(']'))
            .is_some_and(|inner| {
                inner.chars().all(|c| {
                    c == ' '
                        || c == '\t'
                        || !c.is_ascii()
                        || (c.is_ascii_graphic() && !"[]\\".contains(c))
                })
            })
    };
    local_ok && (is_dot_atom(domain) || literal(domain))
}

/// RFC 8866 `email-address`: `addr`, `addr (Name)` or `Name <addr>`.
fn is_email(s: &str) -> bool {
    if is_addr_spec(s) {
        return true;
    }
    if let Some(inner) = s.strip_suffix(')')
        && let Some(p) = inner.rfind('(')
    {
        let (head, comment) = (&inner[..p], &inner[p + 1..]);
        let addr = head.trim_end_matches(' ');
        if !comment.is_empty()
            && comment.chars().all(is_email_safe)
            && addr.len() < head.len()
            && is_addr_spec(addr)
        {
            return true;
        }
    }
    if let Some(inner) = s.strip_suffix('>')
        && let Some(p) = inner.find('<')
    {
        let (name, addr) = (&inner[..p], &inner[p + 1..]);
        if name.len() >= 2
            && name.ends_with(' ')
            && name.chars().all(is_email_safe)
            && is_addr_spec(addr)
        {
            return true;
        }
    }
    false
}

/// RFC 8866 `phone`: an optional `+`, a digit, then digits, spaces and
/// `-`, at least one.
fn is_phone(s: &str) -> bool {
    let s = s.strip_prefix('+').unwrap_or(s);
    let mut b = s.bytes();
    b.next().is_some_and(|c| c.is_ascii_digit())
        && s.len() >= 2
        && b.all(|c| c.is_ascii_digit() || c == b' ' || c == b'-')
}

/// RFC 8866 `phone-number`: `phone`, `phone (Name)` or `Name <phone>`.
fn is_phone_number(s: &str) -> bool {
    if is_phone(s) {
        return true;
    }
    if let Some(inner) = s.strip_suffix(')')
        && let Some(p) = inner.rfind('(')
    {
        let (head, comment) = (&inner[..p], &inner[p + 1..]);
        if !comment.is_empty() && comment.chars().all(is_email_safe) && is_phone(head) {
            return true;
        }
    }
    if let Some(inner) = s.strip_suffix('>')
        && let Some(p) = inner.find('<')
    {
        let (name, phone) = (&inner[..p], &inner[p + 1..]);
        if !name.is_empty() && name.chars().all(is_email_safe) && is_phone(phone) {
            return true;
        }
    }
    false
}

fn token(s: &str) -> Option<String> {
    is_token(s).then(|| s.to_string())
}

fn non_ws(s: &str) -> Option<String> {
    is_non_ws(s).then(|| s.to_string())
}

fn text(s: &str) -> Option<String> {
    is_text(s).then(|| s.to_string())
}

/// One or more decimal digits that fit in a `u64`.
fn number(s: &str) -> Option<u64> {
    ascii::decimal(s.as_bytes(), usize::MAX, u64::MAX)
}

/// `zero-based-integer`: `0`, or digits with no leading zero, that fit
/// in a `u64`.
fn integer(s: &str) -> Option<u64> {
    if s.len() > 1 && s.starts_with('0') {
        return None;
    }
    number(s)
}

/// `time`: ten or more digits with no leading zero, that fit in a `u64`.
fn ntp_time(s: &str) -> Option<u64> {
    integer(s).filter(|&t| t >= MIN_TIME)
}

/// `start-time` and `stop-time`: `0`, or a `time`.
fn start_time(s: &str) -> Option<u64> {
    if s == "0" { Some(0) } else { ntp_time(s) }
}

/// `typed-time`: digits and an optional unit, in seconds.
fn typed_time(s: &str) -> Option<u64> {
    let (digits, unit) = match s.as_bytes().last()? {
        b'd' => (&s[..s.len() - 1], 86_400),
        b'h' => (&s[..s.len() - 1], 3_600),
        b'm' => (&s[..s.len() - 1], 60),
        b's' => (&s[..s.len() - 1], 1),
        _ => (s, 1),
    };
    number(digits)?.checked_mul(unit)
}

/// A `typed-time` in the largest unit that divides `secs`. It is never
/// longer than any other way of writing the same number of seconds.
struct TypedTime(u64);

impl core::fmt::Display for TypedTime {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let s = self.0;
        for (unit, len) in [('d', 86_400), ('h', 3_600), ('m', 60)] {
            if s != 0 && s.is_multiple_of(len) {
                return write!(f, "{}{unit}", s / len);
            }
        }
        write!(f, "{s}")
    }
}

/// One line as the writer builds it in the output. It stops growing at
/// [`MAX_LINE_LEN`], so no field, however long, is copied past that.
struct LineBuf<'a> {
    out: &'a mut String,
    start: usize,
    over: bool,
}

impl core::fmt::Write for LineBuf<'_> {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        if self.over
            || self
                .out
                .len()
                .saturating_sub(self.start)
                .saturating_add(s.len())
                > MAX_LINE_LEN
        {
            self.over = true;
        } else {
            self.out.push_str(s);
        }
        Ok(())
    }
}

/// Writes lines, counting them and their bytes against the limits.
struct Writer {
    out: String,
    lines: usize,
}

impl Writer {
    /// Writes one line: its type letter, `=`, and what `value` writes.
    /// `ok` says the fields hold what the line's syntax allows.
    fn line_with(
        &mut self,
        kind: char,
        ok: bool,
        value: impl FnOnce(&mut LineBuf<'_>) -> core::fmt::Result,
    ) -> Result<(), Error> {
        self.lines += 1;
        let line = self.lines;
        if line > MAX_LINES {
            return Err(Error::TooManyLines);
        }
        if !ok {
            return Err(Error::Syntax { line, kind });
        }
        let start = self.out.len();
        let mut buf = LineBuf {
            out: &mut self.out,
            start,
            over: false,
        };
        let _ = core::fmt::Write::write_char(&mut buf, kind);
        let _ = core::fmt::Write::write_char(&mut buf, '=');
        let _ = value(&mut buf);
        let over = buf.over;
        if over {
            self.out.truncate(start);
            return Err(Error::LineTooLong { line });
        }
        if self.out.len() + 2 > MAX_LEN {
            self.out.truncate(start);
            return Err(Error::TooLong);
        }
        self.out.push_str("\r\n");
        Ok(())
    }

    fn line(&mut self, kind: char, ok: bool, value: &str) -> Result<(), Error> {
        self.line_with(kind, ok, |b| core::fmt::Write::write_str(b, value))
    }

    fn connection(&mut self, c: &Connection, ok: bool) -> Result<(), Error> {
        use core::fmt::Write;
        self.line_with('c', ok, |b| {
            write!(b, "{} {} {}", c.net_type, c.addr_type, c.address)
        })
    }

    fn bandwidth(&mut self, b: &Bandwidth) -> Result<(), Error> {
        use core::fmt::Write;
        self.line_with('b', is_token(&b.kind), |l| {
            write!(l, "{}:{}", b.kind, b.value)
        })
    }

    fn attributes(&mut self, attributes: &[Attribute]) -> Result<(), Error> {
        use core::fmt::Write;
        for (i, a) in attributes.iter().enumerate() {
            if conflicts(&attributes[..i], a) {
                self.lines += 1;
                return Err(Error::Order {
                    line: self.lines,
                    kind: 'a',
                });
            }
            match &a.value {
                Some(v) => self.line_with('a', is_token(&a.name) && is_text(v), |b| {
                    write!(b, "{}:{v}", a.name)
                })?,
                None => self.line('a', is_token(&a.name), &a.name)?,
            }
        }
        Ok(())
    }

    fn text(&mut self, kind: char, value: &str) -> Result<(), Error> {
        self.line(kind, is_text(value), value)
    }
}

impl SessionDescription {
    /// A description with the given origin and name, one `t=0 0` line
    /// (a session with no fixed start or end), and nothing else.
    pub fn new(origin: Origin, name: &str) -> SessionDescription {
        SessionDescription {
            origin,
            name: name.to_string(),
            times: vec![Timing::default()],
            ..SessionDescription::default()
        }
    }

    /// Whether the `s=` and `i=` lines, which `a=charset` governs, are
    /// ASCII.
    fn text_is_ascii(&self) -> bool {
        self.name.is_ascii()
            && self.information.as_deref().is_none_or(str::is_ascii)
            && self
                .media
                .iter()
                .all(|m| m.information.as_deref().is_none_or(str::is_ascii))
    }
}

impl Wire for SessionDescription {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a whole description, such as the body of a SIP message.
    /// Accepts CRLF, bare LF, and a final line without an ending. Refuses
    /// invalid syntax, line order, missing fields, and size limit violations.
    /// Obsolete `k=` lines are checked and dropped.
    fn parse(mut bytes: &[u8]) -> Result<Self, Error> {
        let mut descriptions = SessionDescriptions::new();
        loop {
            match descriptions.decode(bytes, true)? {
                codec::Step::Skip(used) => {
                    bytes = bytes.get(used..).ok_or(Error::TooLong)?;
                }
                codec::Step::Item(description, _) => return Ok(description),
                codec::Step::Need | codec::Step::End => return Err(Error::Missing('v')),
            }
        }
    }

    /// Appends the description as lines in the order RFC 8866 requires, each
    /// ending in CRLF. It fails, naming the line, if a field holds what
    /// its line's syntax does not allow, such as a space in a token or a
    /// line break in text, or if the result would break a size limit. It
    /// also fails if there is no time description, or a media description
    /// has no connection to use. Whatever it writes, [`parse`] reads back
    /// equal. An error leaves `out` unchanged.
    ///
    /// [`parse`]: SessionDescription::parse
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        use core::fmt::Write;
        if self.times.is_empty() {
            return Err(Error::Missing('t'));
        }
        if self.connection.is_none() && self.media.iter().any(|m| m.connections.is_empty()) {
            return Err(Error::Missing('c'));
        }
        let mut w = Writer {
            out: String::new(),
            lines: 0,
        };
        w.line('v', true, "0")?;
        let o = &self.origin;
        let ok = is_non_ws(&o.username)
            && is_token(&o.net_type)
            && is_token(&o.addr_type)
            && is_non_ws(&o.address)
            && is_origin_address(&o.addr_type, &o.address);
        w.line_with('o', ok, |b| {
            write!(
                b,
                "{} {} {} {} {} {}",
                o.username, o.session_id, o.session_version, o.net_type, o.addr_type, o.address
            )
        })?;
        w.text('s', &self.name)?;
        if let Some(i) = &self.information {
            w.text('i', i)?;
        }
        if let Some(u) = &self.uri {
            w.line('u', is_uri_reference(u), u)?;
        }
        for e in &self.emails {
            w.line('e', is_email(e), e)?;
        }
        for p in &self.phones {
            w.line('p', is_phone_number(p), p)?;
        }
        if let Some(c) = &self.connection {
            w.connection(c, is_connection(c, true))?;
        }
        for b in &self.bandwidths {
            w.bandwidth(b)?;
        }
        for t in &self.times {
            let start_ok = |t: u64| t == 0 || t >= MIN_TIME;
            w.line_with('t', start_ok(t.start) && start_ok(t.stop), |b| {
                write!(b, "{} {}", t.start, t.stop)
            })?;
            for r in &t.repeats {
                w.line_with('r', r.interval != 0 && !r.offsets.is_empty(), |b| {
                    write!(b, "{} {}", TypedTime(r.interval), TypedTime(r.duration))?;
                    for &o in &r.offsets {
                        write!(b, " {}", TypedTime(o))?;
                    }
                    Ok(())
                })?;
            }
            if !t.zones.is_empty() {
                let ok = !t.repeats.is_empty() && t.zones.iter().all(|z| z.time >= MIN_TIME);
                w.line_with('z', ok, |b| {
                    for (i, z) in t.zones.iter().enumerate() {
                        let sep = if i == 0 { "" } else { " " };
                        let sign = if z.offset < 0 { "-" } else { "" };
                        write!(
                            b,
                            "{sep}{} {sign}{}",
                            z.time,
                            TypedTime(z.offset.unsigned_abs())
                        )?;
                    }
                    Ok(())
                })?;
            }
        }
        let other_charset = self.attributes.iter().position(names_other_charset);
        if let Some(i) = other_charset
            && !self.text_is_ascii()
        {
            // Write the attributes before it, so the error names its line.
            w.attributes(&self.attributes[..i])?;
            return Err(Error::Encoding { line: w.lines + 1 });
        }
        w.attributes(&self.attributes)?;
        for m in &self.media {
            let ok = is_token(&m.kind)
                && m.port_count != Some(0)
                && is_proto(&m.proto)
                && !m.formats.is_empty()
                && m.formats.iter().all(|f| is_token(f))
                && formats_fit(&m.proto, &m.formats);
            w.line_with('m', ok, |b| {
                write!(b, "{} {}", m.kind, m.port)?;
                if let Some(n) = m.port_count {
                    write!(b, "/{n}")?;
                }
                write!(b, " {}", m.proto)?;
                for f in &m.formats {
                    write!(b, " {f}")?;
                }
                Ok(())
            })?;
            if let Some(i) = &m.information {
                w.text('i', i)?;
            }
            for (i, c) in m.connections.iter().enumerate() {
                w.connection(
                    c,
                    is_connection(c, false) && is_layer(&m.connections[..i], c),
                )?;
            }
            for b in &m.bandwidths {
                w.bandwidth(b)?;
            }
            w.attributes(&m.attributes)?;
        }
        out.extend_from_slice(w.out.as_bytes());
        Ok(())
    }
}

impl SessionDescription {
    /// The first session-level attribute named `name`.
    pub fn attribute(&self, name: &str) -> Option<&Attribute> {
        self.attributes.iter().find(|a| a.name == name)
    }

    /// Every session-level attribute named `name`, in order.
    pub fn attributes_named<'a>(
        &'a self,
        name: &'a str,
    ) -> impl Iterator<Item = &'a Attribute> + 'a {
        self.attributes.iter().filter(move |a| a.name == name)
    }

    /// The direction a stream flows: its own direction attribute, else
    /// the session's, else [`Direction::SendRecv`], as RFC 8866 says.
    pub fn direction(&self, media: &Media) -> Direction {
        media
            .direction()
            .or_else(|| self.attributes.iter().find_map(Direction::from_attribute))
            .unwrap_or_default()
    }
}

impl Media {
    /// The first attribute named `name`.
    pub fn attribute(&self, name: &str) -> Option<&Attribute> {
        self.attributes.iter().find(|a| a.name == name)
    }

    /// Every attribute named `name`, in order.
    pub fn attributes_named<'a>(
        &'a self,
        name: &'a str,
    ) -> impl Iterator<Item = &'a Attribute> + 'a {
        self.attributes.iter().filter(move |a| a.name == name)
    }

    /// The direction attribute of this stream, if it has one.
    pub fn direction(&self) -> Option<Direction> {
        self.attributes.iter().find_map(Direction::from_attribute)
    }

    /// The well-formed `a=rtpmap` for `format`, if there is one.
    pub fn rtpmap(&self, format: &str) -> Option<RtpMap> {
        let payload = u8::try_from(integer(format)?).ok()?;
        self.attributes_named("rtpmap")
            .filter_map(|a| RtpMap::from_attribute(a).ok())
            .find(|r| r.payload == payload)
    }

    /// The well-formed `a=fmtp` for `format`, if there is one.
    pub fn fmtp(&self, format: &str) -> Option<Fmtp> {
        self.attributes_named("fmtp")
            .filter_map(|a| Fmtp::from_attribute(a).ok())
            .find(|f| f.format == format)
    }

    /// The well-formed `a=candidate` lines, in order. Malformed ones are
    /// skipped.
    pub fn candidates(&self) -> impl Iterator<Item = Candidate> + '_ {
        self.attributes_named("candidate")
            .filter_map(|a| Candidate::from_attribute(a).ok())
    }
}

/// The value of an attribute named `name`, or an error.
fn value_of<'a>(a: &'a Attribute, name: &str) -> Result<&'a str, Error> {
    match &a.value {
        Some(v) if a.name == name => Ok(v),
        _ => Err(Error::Attribute),
    }
}

fn check(ok: bool) -> Result<(), Error> {
    if ok { Ok(()) } else { Err(Error::Attribute) }
}

/// Whether an attribute named `name` with `value` fits on one line,
/// `a=name:value`, of at most [`MAX_LINE_LEN`] bytes. The typed helpers
/// read and write no longer values, so they never copy more than a line.
fn fits(name: &str, value: &str) -> bool {
    "a=:"
        .len()
        .saturating_add(name.len())
        .saturating_add(value.len())
        <= MAX_LINE_LEN
}

/// The value of an attribute named `name` that fits on one line, or an
/// error.
fn line_value<'a>(a: &'a Attribute, name: &str) -> Result<&'a str, Error> {
    let v = value_of(a, name)?;
    check(fits(name, v))?;
    Ok(v)
}

/// Appends `parts` to `v`, or fails if the attribute named `name` would
/// no longer fit on one line. Nothing is copied when it fails.
fn push_fitting(v: &mut String, name: &str, parts: &[&str]) -> Result<(), Error> {
    let more = parts
        .iter()
        .map(|p| p.len())
        .fold(0usize, usize::saturating_add);
    check(
        fits(name, "") && v.len().saturating_add(more) <= MAX_LINE_LEN - "a=:".len() - name.len(),
    )?;
    for p in parts {
        v.push_str(p);
    }
    Ok(())
}

/// The highest RTP payload type number.
pub const MAX_PAYLOAD_TYPE: u8 = 127;

/// `a=rtpmap:<payload type> <encoding>/<clock rate>[/<parameters>]`: what
/// an RTP payload type number means.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RtpMap {
    /// The payload type, 0 to [`MAX_PAYLOAD_TYPE`].
    pub payload: u8,
    /// The encoding name, such as `opus`, `PCMU` or `H264`.
    pub encoding: String,
    /// The RTP clock rate in Hz. Never 0.
    pub clock_rate: u32,
    /// The encoding parameters: for audio, the channel count. RFC 8866
    /// defines no others, so it is a number above 0 with no leading
    /// zero, such as `2`.
    pub params: Option<String>,
}

impl RtpMap {
    /// Reads an `rtpmap` attribute.
    pub fn from_attribute(a: &Attribute) -> Result<RtpMap, Error> {
        let v = line_value(a, "rtpmap")?;
        let (pt, rest) = v.split_once(' ').ok_or(Error::Attribute)?;
        let mut parts = rest.splitn(3, '/');
        let encoding = parts.next().and_then(token).ok_or(Error::Attribute)?;
        let clock = parts
            .next()
            .and_then(integer)
            .filter(|&c| c > 0)
            .ok_or(Error::Attribute)?;
        let params = match parts.next() {
            Some(p) => {
                check(is_channels(p))?;
                Some(p.to_string())
            }
            None => None,
        };
        let payload = integer(pt)
            .filter(|&p| p <= u64::from(MAX_PAYLOAD_TYPE))
            .ok_or(Error::Attribute)?;
        Ok(RtpMap {
            payload: payload as u8,
            encoding,
            clock_rate: u32::try_from(clock).map_err(|_| Error::Attribute)?,
            params,
        })
    }

    /// The `rtpmap` attribute. It fails if the payload type is over
    /// [`MAX_PAYLOAD_TYPE`], the clock rate is 0, the parameters are not a
    /// channel count, a field holds characters the syntax does not allow,
    /// or the attribute would not fit on one line.
    pub fn to_attribute(&self) -> Result<Attribute, Error> {
        check(self.payload <= MAX_PAYLOAD_TYPE && self.clock_rate > 0)?;
        check(is_token(&self.encoding) && self.params.as_deref().is_none_or(is_channels))?;
        let mut v = String::new();
        push_fitting(
            &mut v,
            "rtpmap",
            &[&self.payload.to_string(), " ", &self.encoding],
        )?;
        push_fitting(&mut v, "rtpmap", &["/", &self.clock_rate.to_string()])?;
        if let Some(p) = &self.params {
            push_fitting(&mut v, "rtpmap", &["/", p])?;
        }
        Ok(Attribute {
            name: "rtpmap".to_string(),
            value: Some(v),
        })
    }
}

/// `channels`: an `integer`, which has no leading zero and is not 0.
fn is_channels(s: &str) -> bool {
    integer(s).is_some_and(|n| n > 0)
}

/// `a=fmtp:<format> <parameters>`: settings for one format, such as
/// `minptime=10;useinbandfec=1` for Opus.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Fmtp {
    /// The format the settings are for, as in the `m=` line.
    pub format: String,
    /// The settings, as written.
    pub params: String,
}

impl Fmtp {
    /// Reads an `fmtp` attribute.
    pub fn from_attribute(a: &Attribute) -> Result<Fmtp, Error> {
        let v = line_value(a, "fmtp")?;
        let (format, params) = v.split_once(' ').ok_or(Error::Attribute)?;
        check(is_token(format) && is_text(params))?;
        Ok(Fmtp {
            format: format.to_string(),
            params: params.to_string(),
        })
    }

    /// The `fmtp` attribute. It fails if the format is not a token, the
    /// settings are empty or hold a line break, or the attribute would not
    /// fit on one line.
    pub fn to_attribute(&self) -> Result<Attribute, Error> {
        check(is_token(&self.format) && is_text(&self.params))?;
        let mut v = String::new();
        push_fitting(&mut v, "fmtp", &[&self.format, " ", &self.params])?;
        Ok(Attribute {
            name: "fmtp".to_string(),
            value: Some(v),
        })
    }

    /// The settings split at `;`, each a name and the value after its
    /// first `=`, with spaces around them trimmed. Most formats write
    /// them this way, though RFC 8866 does not require it.
    pub fn parameters(&self) -> Vec<(&str, Option<&str>)> {
        let mut out = Vec::new();
        for p in self
            .params
            .split(';')
            .map(str::trim)
            .filter(|p| !p.is_empty())
        {
            out.push(match p.split_once('=') {
                Some((k, v)) => (k.trim(), Some(v.trim())),
                None => (p, None),
            });
        }
        out
    }
}

/// Which way media flows, from the point of view of the side that wrote
/// the description.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Direction {
    /// `a=sendrecv`: both ways. The default.
    #[default]
    SendRecv,
    /// `a=sendonly`: this side sends.
    SendOnly,
    /// `a=recvonly`: this side receives.
    RecvOnly,
    /// `a=inactive`: neither way.
    Inactive,
}

impl Direction {
    /// The direction an attribute names, if it is one of the four, with
    /// no value.
    pub fn from_attribute(a: &Attribute) -> Option<Direction> {
        if a.value.is_some() {
            return None;
        }
        match a.name.as_str() {
            "sendrecv" => Some(Direction::SendRecv),
            "sendonly" => Some(Direction::SendOnly),
            "recvonly" => Some(Direction::RecvOnly),
            "inactive" => Some(Direction::Inactive),
            _ => None,
        }
    }

    /// The attribute's name.
    pub fn name(self) -> &'static str {
        match self {
            Direction::SendRecv => "sendrecv",
            Direction::SendOnly => "sendonly",
            Direction::RecvOnly => "recvonly",
            Direction::Inactive => "inactive",
        }
    }

    /// The direction the other side answers with: send becomes receive.
    pub fn reverse(self) -> Direction {
        match self {
            Direction::SendOnly => Direction::RecvOnly,
            Direction::RecvOnly => Direction::SendOnly,
            d => d,
        }
    }

    /// The attribute, with no value.
    pub fn to_attribute(self) -> Attribute {
        Attribute::flag(self.name())
    }
}

/// An ICE candidate's type.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub enum CandidateType {
    /// `host`: an address on the host itself. The default.
    #[default]
    Host,
    /// `srflx`: an address a STUN server saw, outside a NAT.
    ServerReflexive,
    /// `prflx`: an address a peer saw during checks.
    PeerReflexive,
    /// `relay`: an address on a TURN relay.
    Relay,
    /// Any other type, as written. The writer refuses a name that reads
    /// back as one of the four above, such as `host` or `HOST`.
    Other(String),
}

impl CandidateType {
    /// The type's name, as written after `typ`.
    pub fn as_str(&self) -> &str {
        match self {
            CandidateType::Host => "host",
            CandidateType::ServerReflexive => "srflx",
            CandidateType::PeerReflexive => "prflx",
            CandidateType::Relay => "relay",
            CandidateType::Other(s) => s,
        }
    }

    /// The type a name after `typ` gives. The four known names match in
    /// any case, as ABNF strings do.
    pub fn from_name(s: &str) -> CandidateType {
        let known = [
            ("host", CandidateType::Host),
            ("srflx", CandidateType::ServerReflexive),
            ("prflx", CandidateType::PeerReflexive),
            ("relay", CandidateType::Relay),
        ];
        for (name, kind) in known {
            if s.eq_ignore_ascii_case(name) {
                return kind;
            }
        }
        CandidateType::Other(s.to_string())
    }
}

/// The longest ICE foundation.
pub const MAX_FOUNDATION: usize = 32;
/// The highest ICE component ID.
pub const MAX_COMPONENT: u16 = 256;

/// `a=candidate:...`: an address ICE may try, as RFC 8839 writes it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Candidate {
    /// Groups candidates from the same interface and server. 1 to
    /// [`MAX_FOUNDATION`] letters, digits, `+` or `/`.
    pub foundation: String,
    /// The component: 1 for RTP, 2 for RTCP. 1 to [`MAX_COMPONENT`].
    pub component: u16,
    /// The transport, usually `UDP`. A SIP token (RFC 3261).
    pub transport: String,
    /// The candidate's priority, 1 to [`MAX_PRIORITY`]. Higher is tried
    /// first.
    pub priority: u32,
    /// The address, or a name.
    pub address: String,
    /// The port.
    pub port: u16,
    /// The candidate's type.
    pub kind: CandidateType,
    /// `raddr`: the address this one was derived from. With `rport`,
    /// required for `srflx`, `prflx` and `relay` candidates and not
    /// allowed for `host` ones (RFC 8839, section 5.1).
    pub related_address: Option<String>,
    /// `rport`: the port this one was derived from.
    pub related_port: Option<u16>,
    /// Further name and value pairs, such as `generation 0`, in order.
    /// Names are SIP tokens, never `raddr` or `rport` in any case. Values
    /// are visible ASCII, and may be empty.
    pub extensions: Vec<(String, String)>,
}

/// The highest ICE priority, 2^31 - 1.
pub const MAX_PRIORITY: u32 = 0x7fff_ffff;

fn is_foundation(s: &str) -> bool {
    (1..=MAX_FOUNDATION).contains(&s.len())
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'+' || b == b'/')
}

/// The SIP `token` of RFC 3261, section 25, which ICE uses for transports,
/// candidate types and extension names.
fn is_sip_token(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(ascii::is_sip_token_byte)
}

/// `extension-att-value`: visible ASCII, possibly none.
fn is_ice_value(s: &str) -> bool {
    s.bytes().all(|b| b.is_ascii_graphic())
}

/// A `port`: digits, of any count, that fit in a `u16`.
fn parse_port(s: &str) -> Option<u16> {
    u16::try_from(number(s)?).ok()
}

impl Candidate {
    /// Reads a `candidate` attribute. `raddr` and `rport` may come in
    /// either order, anywhere after the type. The keywords `typ`, `raddr`
    /// and `rport` match in any case.
    pub fn from_attribute(a: &Attribute) -> Result<Candidate, Error> {
        Candidate::parse(line_value(a, "candidate")?).ok_or(Error::Attribute)
    }

    /// Whether `raddr` and `rport` are there when the type needs them, and
    /// not there when it forbids them.
    fn related_fit(&self) -> bool {
        let both = self.related_address.is_some() && self.related_port.is_some();
        let neither = self.related_address.is_none() && self.related_port.is_none();
        match self.kind {
            CandidateType::Host => neither,
            CandidateType::ServerReflexive
            | CandidateType::PeerReflexive
            | CandidateType::Relay => both,
            CandidateType::Other(_) => true,
        }
    }

    fn parse(v: &str) -> Option<Candidate> {
        let mut it = v.split(' ');
        let foundation = it.next().filter(|f| is_foundation(f))?.to_string();
        let component = it.next().filter(|c| c.len() <= 3).and_then(number)?;
        if component == 0 || component > u64::from(MAX_COMPONENT) {
            return None;
        }
        let transport = it.next().filter(|t| is_sip_token(t))?.to_string();
        let priority = it.next().filter(|p| p.len() <= 10).and_then(number)?;
        if priority == 0 || priority > u64::from(MAX_PRIORITY) {
            return None;
        }
        let address = non_ws(it.next()?)?;
        let port = parse_port(it.next()?)?;
        if !it.next()?.eq_ignore_ascii_case("typ") {
            return None;
        }
        let kind = CandidateType::from_name(it.next().filter(|t| is_sip_token(t))?);
        let mut c = Candidate {
            foundation,
            component: component as u16,
            transport,
            priority: u32::try_from(priority).ok()?,
            address,
            port,
            kind,
            related_address: None,
            related_port: None,
            extensions: Vec::new(),
        };
        while let Some(name) = it.next() {
            let value = it.next()?;
            if name.eq_ignore_ascii_case("raddr") {
                c.related_address.is_none().then_some(())?;
                c.related_address = Some(non_ws(value)?);
            } else if name.eq_ignore_ascii_case("rport") {
                c.related_port.is_none().then_some(())?;
                c.related_port = Some(parse_port(value)?);
            } else {
                (is_sip_token(name) && is_ice_value(value)).then_some(())?;
                c.extensions.push((name.to_string(), value.to_string()));
            }
        }
        c.related_fit().then_some(c)
    }

    /// The `candidate` attribute, with `raddr` and `rport` right after the
    /// type. It fails if a field is out of range or holds characters its
    /// syntax does not allow, the type is [`CandidateType::Other`] with a
    /// known type's name, `raddr` and `rport` do not suit the type, an
    /// extension is named `raddr` or `rport` in any case, or the attribute
    /// would not fit on one line.
    pub fn to_attribute(&self) -> Result<Attribute, Error> {
        check(
            is_foundation(&self.foundation)
                && (1..=MAX_COMPONENT).contains(&self.component)
                && is_sip_token(&self.transport)
                && (1..=MAX_PRIORITY).contains(&self.priority)
                && is_non_ws(&self.address)
                && is_sip_token(self.kind.as_str())
                && CandidateType::from_name(self.kind.as_str()) == self.kind
                && self.related_fit(),
        )?;
        const NAME: &str = "candidate";
        let mut v = String::new();
        let (component, priority, port) = (
            self.component.to_string(),
            self.priority.to_string(),
            self.port.to_string(),
        );
        push_fitting(
            &mut v,
            NAME,
            &[
                &self.foundation,
                " ",
                &component,
                " ",
                &self.transport,
                " ",
                &priority,
            ],
        )?;
        push_fitting(
            &mut v,
            NAME,
            &[" ", &self.address, " ", &port, " typ ", self.kind.as_str()],
        )?;
        if let Some(a) = &self.related_address {
            check(is_non_ws(a))?;
            push_fitting(&mut v, NAME, &[" raddr ", a])?;
        }
        if let Some(p) = self.related_port {
            push_fitting(&mut v, NAME, &[" rport ", &p.to_string()])?;
        }
        for (name, value) in &self.extensions {
            let related = name.eq_ignore_ascii_case("raddr") || name.eq_ignore_ascii_case("rport");
            check(is_sip_token(name) && is_ice_value(value) && !related)?;
            push_fitting(&mut v, NAME, &[" ", name, " ", value])?;
        }
        Ok(Attribute {
            name: NAME.to_string(),
            value: Some(v),
        })
    }
}

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::{Attribute, Candidate, Fmtp, MAX_LINE_LEN, RtpMap};

    /// Checks typed attribute round trips and line limits.
    pub fn check_attribute(a: &Attribute) {
        let fits = |b: &Attribute| {
            "a=:".len() + b.name.len() + b.value.as_deref().map_or(0, str::len) <= MAX_LINE_LEN
        };
        if let Ok(r) = RtpMap::from_attribute(a) {
            let back = r.to_attribute().unwrap();
            assert!(fits(&back));
            assert_eq!(RtpMap::from_attribute(&back), Ok(r));
        }
        if let Ok(f) = Fmtp::from_attribute(a) {
            assert!(f.parameters().len() <= MAX_LINE_LEN);
            let back = f.to_attribute().unwrap();
            assert!(fits(&back));
            assert_eq!(Fmtp::from_attribute(&back), Ok(f));
        }
        if let Ok(c) = Candidate::from_attribute(a) {
            let back = c.to_attribute().unwrap();
            assert!(fits(&back));
            assert_eq!(Candidate::from_attribute(&back), Ok(c));
        }
    }
}

