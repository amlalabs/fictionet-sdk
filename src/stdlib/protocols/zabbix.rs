//! The Zabbix protocol: reading and writing packets and the JSON messages
//! agents, senders and servers exchange, with no I/O.
//!
//! `Packet` and `Message` implement `Wire`, and `codec::Frames<Packet>` decodes
//! packet framing. There is no agent or server session, monitoring server layer,
//! live transport, or decompression. Message bodies retain their JSON text.
//!
//! Zabbix monitors servers and network gear. An agent on each host answers
//! the server's questions on TCP port 10050, and agents in active mode,
//! along with tools like `zabbix_sender`, push values to the server on
//! port 10051. Each message goes in a packet: the four bytes `ZBXD`, a
//! flags byte, then the data length and a reserved length, little-endian.
//! The lengths take 4 bytes each, or 8 each when the large packet flag is
//! set. When the compression flag is set the data is zlib-compressed and
//! the reserved length is its size before compression. This module follows
//! the "Header and data length" and "Protocols" sections of the Zabbix
//! manual.
//!
//! Nothing here reads a socket. A world that plays a Zabbix server
//! passes the bytes a [`tcp`](fictionet::stdlib::network::tcp) connection reads to a
//! [`Stream<codec::Frames<Packet>>`](fictionet::stdlib::codec::Stream), gets [`Packet`]s back,
//! reads each one's [`Message`], and writes the reply's bytes back to
//! the connection. Compressed data is reported with
//! [`Packet::is_compressed`] and left as it came; it is not
//! decompressed. A message keeps its JSON text as it was sent and names
//! only its kind, so world code reads the rest with whatever JSON reader it
//! likes.
//!
//! A decoder takes a size limit and refuses a packet whose data
//! would pass it, before the data comes.
//!
//! ```
//! use fictionet::stdlib::codec::Frames;
//! use fictionet::stdlib::codec::{Stream, Wire, finish, pump};
//! use fictionet::stdlib::protocols::zabbix::{Kind, Message};
//!
//! // What zabbix_sender sends for one value.
//! let json = br#"{"request":"sender data","data":[{"host":"web1","key":"cpu","value":"0.5"}]}"#;
//! let mut sent = b"ZBXD\x01".to_vec();
//! sent.extend_from_slice(&(json.len() as u32).to_le_bytes());
//! sent.extend_from_slice(&[0, 0, 0, 0]);
//! sent.extend_from_slice(json);
//!
//! let mut stream = Stream::new(Frames::<fictionet::stdlib::protocols::zabbix::Packet>::new());
//! let mut packets = Vec::new();
//! pump(&mut stream, &sent, |packet| packets.push(packet)).unwrap();
//! finish(&mut stream, |_| unreachable!()).unwrap();
//! let packet = packets.pop().unwrap();
//! assert!(!packet.is_compressed());
//! let message = Message::parse(&packet.data).unwrap();
//! assert_eq!(message.kind(), &Kind::SenderData);
//! assert_eq!(message.json().as_bytes(), json);
//!
//! let reply = Message::response(true, Some("processed: 1; failed: 0; total: 1")).unwrap();
//! let bytes = reply.to_packet().to_bytes().unwrap();
//! assert_eq!(&bytes[..5], b"ZBXD\x01");
//! assert_eq!(&bytes[13..], br#"{"response":"success","info":"processed: 1; failed: 0; total: 1"}"#);
//! ```

extern crate alloc;

use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};
use fictionet::stdlib::codec::{Wire, json_syntax};

/// The TCP port a Zabbix agent listens on for the server's questions.
pub const AGENT_PORT: u16 = 10050;
/// The TCP port a Zabbix server or proxy listens on for pushed data.
pub const SERVER_PORT: u16 = 10051;
/// The four bytes every packet starts with.
pub const MAGIC: [u8; 4] = *b"ZBXD";
/// The header's length when its lengths take 4 bytes each.
pub const HEADER_LEN: usize = 13;
/// The header's length when the large packet flag is set and its lengths
/// take 8 bytes each.
pub const LARGE_HEADER_LEN: usize = 21;
/// The most data one packet may carry: 1 GiB, the limit Zabbix itself
/// sets on what it receives.
pub const MAX_DATA: usize = 1 << 30;
/// The size limit used by [`codec::Frames<Packet>::new`](fictionet::stdlib::codec::Frames::new).
pub const DEFAULT_LIMIT: usize = 16 << 20;
/// How deeply arrays and objects may nest in a message's JSON.
pub const MAX_DEPTH: usize = 64;

/// The bits of the header's flags byte.
pub mod flags {
    /// Set on every packet: this is the Zabbix communications protocol.
    pub const PROTOCOL: u8 = 0x01;
    /// The data is zlib-compressed.
    pub const COMPRESSED: u8 = 0x02;
    /// The lengths take 8 bytes each instead of 4.
    pub const LARGE: u8 = 0x04;
    /// Every bit this module knows.
    pub const KNOWN: u8 = PROTOCOL | COMPRESSED | LARGE;
}

/// Why bytes are not a Zabbix packet or message, or a value cannot be
/// written. A packet fault from a decoder ends the stream: the connection
/// holds no more packets a reader can find, and a real server closes it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The value cannot be written without changing it.
    Unwritable,
    /// The packet did not start with `ZBXD`.
    Magic,
    /// The flags byte lacked the protocol bit, or had a bit this module
    /// does not know.
    Flags(u8),
    /// The data length was over the size limit.
    TooLarge {
        /// The data length the header gave.
        len: u64,
        /// The limit it passed.
        limit: usize,
    },
    /// The reserved length was over the size limit. Zabbix checks it
    /// whether or not the data is compressed.
    ReservedTooLarge {
        /// The reserved length the header gave.
        len: u64,
        /// The limit it passed.
        limit: usize,
    },
    /// An exact parse found the input ended before a complete packet,
    /// including empty input.
    Truncated,
    /// An exact parse found bytes after the first complete packet.
    Trailing,
    /// The message bytes are not UTF-8.
    Utf8,
    /// The message JSON is malformed at this byte offset.
    Syntax(usize),
    /// Arrays and objects nest deeper than [`MAX_DEPTH`].
    TooDeep,
    /// The message JSON is not an object.
    NotObject,
    /// The object has no string `request` or `response` member.
    NoKind,
    /// The message JSON would be longer than [`MAX_DATA`] bytes.
    TooLong,
}

fictionet::error_display!(Error, f, {
    Error::Unwritable => f.write_str("value cannot be written without changing it"),
    Error::Magic => f.write_str("packet does not start with ZBXD"),
    Error::Flags(b) => write!(f, "flags byte {b:#04x} is not a Zabbix protocol packet"),
    Error::TooLarge { len, limit } => {
        write!(f, "data length {len} is over the limit of {limit}")
    }
    Error::ReservedTooLarge { len, limit } => {
        write!(f, "reserved length {len} is over the limit of {limit}")
    }
    Error::Truncated => f.write_str("input ended before a complete Zabbix packet"),
    Error::Trailing => f.write_str("bytes follow the Zabbix packet"),
    Error::Utf8 => f.write_str("message is not UTF-8"),
    Error::Syntax(at) => write!(f, "malformed JSON at byte {at}"),
    Error::TooDeep => write!(f, "JSON nests deeper than {MAX_DEPTH}"),
    Error::NotObject => f.write_str("JSON is not an object"),
    Error::NoKind => f.write_str("JSON object has no request or response member"),
    Error::TooLong => write!(f, "JSON is longer than {MAX_DATA} bytes"),
});

/// A packet header: the flags and the two lengths that follow `ZBXD`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    /// The flags byte; see [`flags`].
    pub flags: u8,
    /// How many bytes of data follow the header.
    pub data_len: u64,
    /// The data's size before compression when it is compressed, and
    /// usually 0 when it is not.
    pub reserved: u64,
}

impl Header {
    /// Reads the header at the start of `b`. It returns `Ok(None)` if `b`
    /// holds only part of one, and otherwise the header and its length.
    /// A wrong magic or flags byte is reported as soon as it comes. The
    /// lengths are not checked against any limit here.
    fn parse_prefix(b: &[u8]) -> Result<Option<(Header, usize)>, Error> {
        let n = b.len().min(MAGIC.len());
        if b[..n] != MAGIC[..n] {
            return Err(Error::Magic);
        }
        let Some(&flag_byte) = b.get(4) else {
            return Ok(None);
        };
        if flag_byte & flags::PROTOCOL == 0 || flag_byte & !flags::KNOWN != 0 {
            return Err(Error::Flags(flag_byte));
        }
        let large = flag_byte & flags::LARGE != 0;
        let (len, width) = if large {
            (LARGE_HEADER_LEN, 8)
        } else {
            (HEADER_LEN, 4)
        };
        if b.len() < len {
            return Ok(None);
        }
        let data_len = le(&b[5..5 + width]);
        let reserved = le(&b[5 + width..len]);
        Ok(Some((
            Header {
                flags: flag_byte,
                data_len,
                reserved,
            },
            len,
        )))
    }
}

impl Wire for Header {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one header. Refuses wrong magic, invalid flags,
    /// incomplete input, and trailing bytes. Lengths have no size limit here.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        match Self::parse_prefix(b)? {
            Some((header, used)) if used == b.len() => Ok(header),
            Some(_) => Err(Error::Trailing),
            None => Err(Error::Truncated),
        }
    }

    /// Appends the header. Refuses invalid flags and lengths that need
    /// the large flag when it is absent, without changing `out`.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.flags & flags::PROTOCOL == 0
            || self.flags & !flags::KNOWN != 0
            || (self.flags & flags::LARGE == 0
                && (self.data_len > u64::from(u32::MAX) || self.reserved > u64::from(u32::MAX)))
        {
            return Err(Error::Unwritable);
        }
        out.extend_from_slice(&MAGIC);
        out.push(self.flags);
        if self.flags & flags::LARGE != 0 {
            out.extend_from_slice(&self.data_len.to_le_bytes());
            out.extend_from_slice(&self.reserved.to_le_bytes());
        } else {
            out.extend_from_slice(&(self.data_len as u32).to_le_bytes());
            out.extend_from_slice(&(self.reserved as u32).to_le_bytes());
        }
        Ok(())
    }
}

fn le(b: &[u8]) -> u64 {
    b.iter()
        .rev()
        .fold(0u64, |acc, &x| (acc << 8) | u64::from(x))
}

/// One Zabbix packet: the header's flags and reserved length, and the data.
/// The data length is worked out from the data, so it is not kept.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Packet {
    /// The flags byte; see [`flags`].
    pub flags: u8,
    /// The reserved length: the data's size before compression when it is
    /// compressed.
    pub reserved: u64,
    /// The data as it came, still compressed if it was.
    pub data: Vec<u8>,
}

impl Packet {
    /// A packet of uncompressed data with a 4-byte-length header.
    pub fn new(data: Vec<u8>) -> Packet {
        Packet {
            flags: flags::PROTOCOL,
            reserved: 0,
            data,
        }
    }

    /// Reads one packet prefix with data up to `limit` bytes. A limit over
    /// [`MAX_DATA`] counts as [`MAX_DATA`]. The reserved length must be
    /// within the limit too, as Zabbix requires, since it is the size the
    /// data will have once decompressed.
    fn parse_limited(b: &[u8], limit: usize) -> Result<Option<(Packet, usize)>, Error> {
        let limit = limit.min(MAX_DATA);
        let Some((header, used)) = Header::parse_prefix(b)? else {
            return Ok(None);
        };
        let len = match usize::try_from(header.data_len) {
            Ok(n) if n <= limit => n,
            _ => {
                return Err(Error::TooLarge {
                    len: header.data_len,
                    limit,
                });
            }
        };
        if !usize::try_from(header.reserved).is_ok_and(|n| n <= limit) {
            return Err(Error::ReservedTooLarge {
                len: header.reserved,
                limit,
            });
        }
        let Some(end) = used.checked_add(len) else {
            return Err(Error::TooLarge {
                len: header.data_len,
                limit,
            });
        };
        let Some(data) = b.get(used..end) else {
            return Ok(None);
        };
        Ok(Some((
            Packet {
                flags: header.flags,
                reserved: header.reserved,
                data: data.to_vec(),
            },
            end,
        )))
    }

    /// Whether the data is zlib-compressed. This module does not
    /// decompress it.
    pub fn is_compressed(&self) -> bool {
        self.flags & flags::COMPRESSED != 0
    }

    /// Whether the header's lengths take 8 bytes each.
    pub fn is_large(&self) -> bool {
        self.flags & flags::LARGE != 0
    }

    /// The data's size before compression, as the sender gave it, if the
    /// data is compressed.
    pub fn uncompressed_len(&self) -> Option<u64> {
        self.is_compressed().then_some(self.reserved)
    }
}

impl Wire for Packet {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one packet. Refuses wrong magic, invalid flags,
    /// lengths over [`MAX_DATA`], incomplete input, and trailing bytes.
    /// The reserved length is checked even for uncompressed data.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        match Self::parse_limited(b, MAX_DATA)? {
            Some((packet, used)) if used == b.len() => Ok(packet),
            Some(_) => Err(Error::Trailing),
            None => Err(Error::Truncated),
        }
    }

    /// Appends the header and data. Refuses invalid flags and data or
    /// reserved lengths over [`MAX_DATA`] without changing `out`.
    /// Compressed bytes remain unchanged.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.data.len() > MAX_DATA || self.reserved > MAX_DATA as u64 {
            return Err(Error::Unwritable);
        }
        let header = Header {
            flags: self.flags,
            data_len: self.data.len() as u64,
            reserved: self.reserved,
        };
        header.write(out)?;
        out.extend_from_slice(&self.data);
        Ok(())
    }
}

fictionet::prefixed! {
    /// Reads Zabbix packets without holding input bytes.
    ///
    /// Use with [`fictionet::stdlib::codec::Stream`] for input bounded by [`LARGE_HEADER_LEN`]
    /// plus [`Frames::limit`](fictionet::stdlib::codec::Frames::limit). Partial packets return [`fictionet::stdlib::codec::Step::Need`], including at
    /// EOF. The stream reports truncation at EOF and framing errors once.
    /// Compressed payloads remain bytes. Body parsing stays separate.
    /// [`Wire`] accepts data up to [`MAX_DATA`], but [`codec::Frames<Packet>::new`](fictionet::stdlib::codec::Frames::new) refuses data
    /// over [`DEFAULT_LIMIT`]; use [`codec::Frames<Packet>::with_limit`](fictionet::stdlib::codec::Frames::with_limit) for larger packets.
    ///
    /// ```
    /// use fictionet::stdlib::codec::Frames;
    /// use fictionet::stdlib::codec::{Stream, Wire, finish, pump};
    /// use fictionet::stdlib::protocols::zabbix::Packet;
    ///
    /// let packet = Packet::new(b"hello".to_vec());
    /// let bytes = Wire::to_bytes(&packet)?;
    /// let mut stream = Stream::new(Frames::<Packet>::with_limit(16));
    /// let mut packets = Vec::new();
    /// pump(&mut stream, &bytes[..3], |packet| packets.push(packet))?;
    /// pump(&mut stream, &bytes[3..], |packet| packets.push(packet))?;
    /// finish(&mut stream, |packet| packets.push(packet))?;
    /// assert_eq!(packets, [packet]);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    Packet => (Packet, Error, usize);
    name = "Zabbix";
    default { DEFAULT_LIMIT }
    normalize(limit) { limit.min(MAX_DATA) }
    capacity(limit) { let limit = *limit;
        LARGE_HEADER_LEN.saturating_add(limit) }

    #[inline]
    fn parse_prefix(
        input: &[u8],
        limit: &Self::Limit,
    ) -> Result<Option<(Self::Item, usize)>, Self::Error> {
        let limit = *limit;
        Packet::parse_limited(input, limit)
    }
}

/// What a JSON message is, from its top-level `request` or `response`
/// member.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    /// `"request":"active checks"`: an active agent asks which items to
    /// collect.
    ActiveChecks,
    /// `"request":"agent data"`: an active agent sends the values it
    /// collected.
    AgentData,
    /// `"request":"sender data"`: `zabbix_sender` or a similar tool sends
    /// values for trapper items.
    SenderData,
    /// Any other request, with its name.
    OtherRequest(String),
    /// A reply, with its `response` member, usually `success` or `failed`.
    Response(String),
}

/// One value `zabbix_sender` sends: which host and item it is for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SenderValue {
    /// The host's name as the server knows it.
    pub host: String,
    /// The item key.
    pub key: String,
    /// The value, as text.
    pub value: String,
}

/// One value an active agent sends, with its place in the agent's buffer
/// and when it was collected.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AgentValue {
    /// The host's name as the server knows it.
    pub host: String,
    /// The item key.
    pub key: String,
    /// The value, as text.
    pub value: String,
    /// The value's number, counting up within a session, so the server
    /// can drop values it has already seen.
    pub id: u64,
    /// When it was collected, in seconds since the Unix epoch.
    pub clock: u64,
    /// The nanoseconds past `clock`.
    pub ns: u32,
}

/// A Zabbix JSON message: its kind and its JSON text as it was sent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Message {
    kind: Kind,
    json: String,
}

impl Wire for Message {
    type ParseError = Error;
    type WriteError = core::convert::Infallible;

    /// Reads a message from a packet's uncompressed data. The JSON must be
    /// well formed, be an object, and have a string `request` or
    /// `response` member at the top level. If it has both, `request`
    /// decides the kind. If a member appears twice, the first one counts,
    /// and if that one is not a string it names no kind.
    /// Refuses invalid UTF-8, invalid JSON, excess depth or length, and a missing kind.
    fn parse(data: &[u8]) -> Result<Message, Error> {
        if data.len() > MAX_DATA {
            return Err(Error::TooLong);
        }
        let json = core::str::from_utf8(data).map_err(|_| Error::Utf8)?;
        let (request, response) = scan(json.as_bytes())?;
        let kind = match (request, response) {
            (Some(r), _) => match r.as_str() {
                "active checks" => Kind::ActiveChecks,
                "agent data" => Kind::AgentData,
                "sender data" => Kind::SenderData,
                _ => Kind::OtherRequest(r),
            },
            (None, Some(r)) => Kind::Response(r),
            (None, None) => return Err(Error::NoKind),
        };
        Ok(Message {
            kind,
            json: json.to_string(),
        })
    }

    /// Appends the original JSON text. Refuses no constructed values.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Self::WriteError> {
        out.extend_from_slice(self.json.as_bytes());
        Ok(())
    }
}

impl Message {
    /// What the message is.
    pub fn kind(&self) -> &Kind {
        &self.kind
    }

    /// The JSON text, as it was sent or written.
    pub fn json(&self) -> &str {
        &self.json
    }

    /// The JSON text, taken out of the message without a copy.
    pub fn into_json(self) -> String {
        self.json
    }

    /// The message in a packet of uncompressed data.
    pub fn to_packet(&self) -> Packet {
        Packet::new(self.json.as_bytes().to_vec())
    }

    /// An active agent's request for the items to collect for `host`.
    pub fn active_checks(host: &str) -> Result<Message, Error> {
        let mut j = String::from(r#"{"request":"active checks","host":"#);
        push_str(&mut j, host)?;
        j.push('}');
        Message::finish(Kind::ActiveChecks, j)
    }

    /// A sender's values for trapper items.
    pub fn sender_data(values: &[SenderValue]) -> Result<Message, Error> {
        let mut j = String::from(r#"{"request":"sender data","data":["#);
        for (i, v) in values.iter().enumerate() {
            if i > 0 {
                j.push(',');
            }
            j.push_str(r#"{"host":"#);
            push_str(&mut j, &v.host)?;
            j.push_str(r#","key":"#);
            push_str(&mut j, &v.key)?;
            j.push_str(r#","value":"#);
            push_str(&mut j, &v.value)?;
            j.push('}');
            if j.len() > MAX_DATA {
                return Err(Error::TooLong);
            }
        }
        j.push_str("]}");
        Message::finish(Kind::SenderData, j)
    }

    /// An active agent's collected values, in session `session`, sent at
    /// `clock` seconds and `ns` nanoseconds. The caller gives the time,
    /// since this module reads no clock.
    pub fn agent_data(
        session: &str,
        values: &[AgentValue],
        clock: u64,
        ns: u32,
    ) -> Result<Message, Error> {
        let mut j = String::from(r#"{"request":"agent data","session":"#);
        push_str(&mut j, session)?;
        j.push_str(r#","data":["#);
        for (i, v) in values.iter().enumerate() {
            if i > 0 {
                j.push(',');
            }
            j.push_str(r#"{"host":"#);
            push_str(&mut j, &v.host)?;
            j.push_str(r#","key":"#);
            push_str(&mut j, &v.key)?;
            j.push_str(r#","value":"#);
            push_str(&mut j, &v.value)?;
            j.push_str(&format!(
                r#","id":{},"clock":{},"ns":{}}}"#,
                v.id, v.clock, v.ns
            ));
            if j.len() > MAX_DATA {
                return Err(Error::TooLong);
            }
        }
        j.push_str(&format!(r#"],"clock":{clock},"ns":{ns}}}"#));
        Message::finish(Kind::AgentData, j)
    }

    /// A server's reply: `success` or `failed`, with an optional `info`
    /// text such as `processed: 1; failed: 0; total: 1`.
    pub fn response(success: bool, info: Option<&str>) -> Result<Message, Error> {
        let word = if success { "success" } else { "failed" };
        let mut j = format!(r#"{{"response":"{word}""#);
        if let Some(info) = info {
            j.push_str(r#","info":"#);
            push_str(&mut j, info)?;
        }
        j.push('}');
        Message::finish(Kind::Response(word.to_string()), j)
    }

    fn finish(kind: Kind, json: String) -> Result<Message, Error> {
        if json.len() > MAX_DATA {
            return Err(Error::TooLong);
        }
        Ok(Message { kind, json })
    }
}

/// Appends `s` as a JSON string, quoted and escaped.
fn push_str(out: &mut String, s: &str) -> Result<(), Error> {
    let length = s
        .chars()
        .try_fold(2usize, |n, c| {
            n.checked_add(match c {
                '"' | '\\' | '\n' | '\r' | '\t' => 2,
                c if (c as u32) < 0x20 => 6,
                c => c.len_utf8(),
            })
        })
        .and_then(|n| out.len().checked_add(n));
    if length.is_none_or(|n| n > MAX_DATA) {
        return Err(Error::TooLong);
    }
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    Ok(())
}

/// Checks that `b` is one JSON value, and an object, and returns the
/// values of its first top-level `request` and `response` members, each
/// only if it is a string. It loops instead of
/// recursing, with a stack no deeper than [`MAX_DEPTH`].
fn scan(b: &[u8]) -> Result<(Option<String>, Option<String>), Error> {
    let mut s = Scanner { b, i: 0 };
    s.ws();
    // Any well-formed JSON value is read to the end first, so text that is
    // not JSON at all is a syntax error rather than "not an object".
    let object = s.peek() == Some(b'{');
    let mut request = None;
    let mut response = None;
    // true for an object, false for an array.
    let mut stack: Vec<bool> = Vec::new();
    // The top-level key whose value comes next, if it is the first
    // `request` or `response` member.
    let mut pending: Option<String> = None;
    // Whether a top-level `request` and `response` member have come yet.
    let mut seen = [false; 2];
    'value: loop {
        // A value is expected.
        s.ws();
        let at = s.i;
        match s.peek() {
            Some(b'{') => {
                s.i += 1;
                pending = None;
                if stack.len() >= MAX_DEPTH {
                    return Err(Error::TooDeep);
                }
                stack.push(true);
                s.ws();
                if s.peek() == Some(b'}') {
                    s.i += 1;
                    stack.pop();
                } else {
                    let key = s.key()?;
                    if stack.len() == 1 {
                        pending = claim(key, &mut seen);
                    }
                    continue 'value;
                }
            }
            Some(b'[') => {
                s.i += 1;
                pending = None;
                if stack.len() >= MAX_DEPTH {
                    return Err(Error::TooDeep);
                }
                stack.push(false);
                s.ws();
                if s.peek() == Some(b']') {
                    s.i += 1;
                    stack.pop();
                } else {
                    continue 'value;
                }
            }
            Some(b'"') => {
                let v = s.string()?;
                match pending.take().as_deref() {
                    Some("request") => request = Some(v),
                    Some("response") => response = Some(v),
                    _ => {}
                }
            }
            Some(b'-' | b'0'..=b'9') => {
                pending = None;
                s.number()?;
            }
            Some(b't') => {
                pending = None;
                s.literal(b"true")?;
            }
            Some(b'f') => {
                pending = None;
                s.literal(b"false")?;
            }
            Some(b'n') => {
                pending = None;
                s.literal(b"null")?;
            }
            _ => return Err(Error::Syntax(at)),
        }
        // A value ended.
        loop {
            s.ws();
            let Some(&top) = stack.last() else {
                // The top-level object ended.
                return if s.i != b.len() {
                    Err(Error::Syntax(s.i))
                } else if !object {
                    Err(Error::NotObject)
                } else {
                    Ok((request, response))
                };
            };
            match s.peek() {
                Some(b',') => {
                    s.i += 1;
                    if top {
                        s.ws();
                        let key = s.key()?;
                        if stack.len() == 1 {
                            pending = claim(key, &mut seen);
                        }
                    }
                    continue 'value;
                }
                Some(b'}') if top => {
                    s.i += 1;
                    stack.pop();
                }
                Some(b']') if !top => {
                    s.i += 1;
                    stack.pop();
                }
                _ => return Err(Error::Syntax(s.i)),
            }
        }
    }
}

/// Keeps a top-level key only if it is the first `request` or the first
/// `response` member, so a later one never stands in for an earlier one.
fn claim(key: String, seen: &mut [bool; 2]) -> Option<String> {
    let slot = match key.as_str() {
        "request" => &mut seen[0],
        "response" => &mut seen[1],
        _ => return None,
    };
    if core::mem::replace(slot, true) {
        None
    } else {
        Some(key)
    }
}

struct Scanner<'a> {
    b: &'a [u8],
    i: usize,
}

impl Scanner<'_> {
    fn peek(&self) -> Option<u8> {
        self.b.get(self.i).copied()
    }

    fn ws(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            self.i += 1;
        }
    }

    /// An object key, then the colon after it.
    fn key(&mut self) -> Result<String, Error> {
        if self.peek() != Some(b'"') {
            return Err(Error::Syntax(self.i));
        }
        let key = self.string()?;
        self.ws();
        if self.peek() != Some(b':') {
            return Err(Error::Syntax(self.i));
        }
        self.i += 1;
        Ok(key)
    }

    fn literal(&mut self, word: &[u8]) -> Result<(), Error> {
        if self
            .b
            .get(self.i..)
            .is_some_and(|rest| rest.starts_with(word))
        {
            self.i += word.len();
            Ok(())
        } else {
            Err(Error::Syntax(self.i))
        }
    }

    fn number(&mut self) -> Result<(), Error> {
        self.i = json_syntax::scan_number(self.b, self.i)
            .map_err(|error| Error::Syntax(error.offset()))?;
        Ok(())
    }

    /// A string starting at the opening quote, decoded. The input is
    /// already known to be UTF-8, so the lexer finds no invalid UTF-8.
    fn string(&mut self) -> Result<String, Error> {
        let (text, end) = json_syntax::read_string(self.b, self.i)
            .map_err(|error| Error::Syntax(error.offset()))?;
        self.i = end;
        Ok(text)
    }
}

