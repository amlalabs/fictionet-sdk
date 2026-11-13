//! WebSocket (RFC 6455): the opening handshake, frames and messages, with
//! no I/O.
//!
//! `Frame` implements `Wire`. `Frames` and `Messages` decode frames and
//! reassemble messages. Handshake helpers do not implement an HTTP Upgrade
//! transport or a WebSocket session or server layer. Ping replies, closing, and
//! TLS belong to the caller. Extensions, including compression, are
//! unsupported.
//!
//! A WebSocket is a long-lived, two-way channel that starts as an HTTP/1.1
//! request. The client sends a `GET` with `Upgrade: websocket` and a random
//! `Sec-WebSocket-Key`. The server answers `101 Switching Protocols` with a
//! `Sec-WebSocket-Accept` value worked out from that key. From then on both
//! sides send frames: text, binary, ping, pong and close. A message may be
//! split over several frames, and every frame a client sends is masked with
//! a 4-byte key. This module follows RFC 6455 and the IANA registry of
//! close codes. It negotiates no extensions, so the three reserved bits of
//! every frame must be 0.
//!
//! Construct decoders with [`Frames::for_receiver`] or
//! [`Messages::for_receiver`]. The side names the receiving endpoint:
//! `Side::Server` requires masked frames from a client, and `Side::Client`
//! requires unmasked frames from a server. [`Frames::receiver`] returns
//! that endpoint.
//!
//! Nothing here reads a socket. A world that plays a WebSocket server
//! parses the request line and header fields itself, hands the fields to
//! [`check_request`], and writes back the fields from
//! [`Upgrade::response_headers`]. It pushes connection bytes to
//! [`Stream<Frames>`](fictionet::stdlib::codec::Stream) for frames or
//! [`Stream<Messages>`](fictionet::stdlib::codec::Stream) for whole [`Message`]s.
//! After the handshake, a [layer](fictionet::stdlib::layer) over the byte
//! stream, or code given the upgraded connection, can use [`Frames`] or
//! [`Messages`] to read the WebSocket connection.
//! Replies become frames through [`Message::to_frame`] or
//! [`Message::to_frames`]. Answering pings and deciding when to close
//! belong to world code.
//!
//! A frame or message that breaks the specification becomes an
//! [`Error`], and [`Error::close_code`] says which close code a real server
//! sends before it drops the connection.
//!
//! ```
//! use fictionet::stdlib::codec::{Side, Stream, Wire};
//! use fictionet::stdlib::protocols::websocket::{check_request, Frame, Message, Messages, Opcode};
//!
//! // The client's opening request, from RFC 6455 section 1.3.
//! let headers = [
//!     ("Host", "server.example.com"),
//!     ("Upgrade", "websocket"),
//!     ("Connection", "Upgrade"),
//!     ("Sec-WebSocket-Key", "dGhlIHNhbXBsZSBub25jZQ=="),
//!     ("Origin", "http://example.com"),
//!     ("Sec-WebSocket-Protocol", "chat, superchat"),
//!     ("Sec-WebSocket-Version", "13"),
//! ];
//! let upgrade = check_request(&headers).unwrap();
//! assert_eq!(upgrade.accept, "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=");
//! assert_eq!(upgrade.protocols, ["chat", "superchat"]);
//! // The world answers "101 Switching Protocols" with these fields.
//! let reply = upgrade.response_headers(Some("chat")).unwrap();
//! assert!(reply.contains(&("Sec-WebSocket-Accept".to_string(), upgrade.accept.clone())));
//!
//! // A masked text frame from the client, from section 5.7.
//! let mut stream = Stream::new(Messages::for_receiver(Side::Server));
//! let bytes = [0x81, 0x85, 0x37, 0xfa, 0x21, 0x3d, 0x7f, 0x9f, 0x4d, 0x51, 0x58];
//! assert_eq!(stream.push(&bytes), bytes.len());
//! let message = stream.next().unwrap().unwrap();
//! assert_eq!(message, Message::Text("Hello".to_string()));
//! assert!(stream.next().is_none());
//! // A server sends its frames unmasked.
//! let frame = Frame::new(Opcode::Text, b"Hello".to_vec());
//! assert_eq!(Wire::to_bytes(&frame).unwrap(), [0x81, 0x05, b'H', b'e', b'l', b'l', b'o']);
//! ```

use fictionet::stdlib::codec::ascii::is_tchar;
use fictionet::stdlib::codec::base64::{self, Padding, encode as base64_encode};
use fictionet::stdlib::codec::{self, Step, Wire};

/// The fixed string a server appends to the client's key before hashing it
/// into `Sec-WebSocket-Accept`.
pub const GUID: &str = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11";
/// The only protocol version this module speaks, as sent in
/// `Sec-WebSocket-Version`.
pub const VERSION: &str = "13";
/// How many random bytes a client's `Sec-WebSocket-Key` encodes.
pub const KEY_LEN: usize = 16;
/// The longest frame header: 2 bytes, an 8-byte length and a masking key.
pub const MAX_HEADER_LEN: usize = 14;
/// The longest payload a control frame (close, ping or pong) may carry.
pub const MAX_CONTROL_PAYLOAD: usize = 125;
/// The longest close reason, after the 2-byte code.
pub const MAX_CLOSE_REASON: usize = MAX_CONTROL_PAYLOAD - 2;
/// The longest payload one frame may carry here. The RFC allows up to
/// 2^63 - 1 bytes. This module refuses more than 16 MiB, so a reader never
/// holds more than that for one frame.
pub const MAX_PAYLOAD: usize = 1 << 24;
/// The longest message [`Messages`] reassembles,
/// and the most a writer puts in one message.
pub const MAX_MESSAGE: usize = 1 << 24;
/// The most header fields [`check_request`] and [`check_response`] read.
pub const MAX_HEADERS: usize = 256;
/// The most subprotocols a request may offer.
pub const MAX_PROTOCOLS: usize = 32;
/// The most extensions a request may offer.
pub const MAX_EXTENSIONS: usize = 32;
/// The longest value, in bytes, of a header field the handshake reads.
/// RFC 9110 section 5.4 lets a server set such a limit; this one keeps
/// what a check holds small whatever the fields hold.
pub const MAX_FIELD_LEN: usize = 8192;

/// Close codes, sent in the first two bytes of a close frame's payload.
/// The numbers come from RFC 6455 section 7.4.1 and the IANA registry.
pub mod close_code {
    /// The purpose of the connection has been met.
    pub const NORMAL: u16 = 1000;
    /// The endpoint is going away, such as a server shutting down.
    pub const GOING_AWAY: u16 = 1001;
    /// The peer broke the protocol.
    pub const PROTOCOL_ERROR: u16 = 1002;
    /// The peer sent a kind of data the endpoint cannot accept.
    pub const UNSUPPORTED_DATA: u16 = 1003;
    /// No code was present. Never sent on the wire.
    pub const NO_STATUS: u16 = 1005;
    /// The connection dropped without a close frame. Never sent on the wire.
    pub const ABNORMAL: u16 = 1006;
    /// A message's data was not what its type says, such as text that is
    /// not UTF-8.
    pub const INVALID_DATA: u16 = 1007;
    /// The peer broke the endpoint's policy.
    pub const POLICY_VIOLATION: u16 = 1008;
    /// A message was too big to process.
    pub const MESSAGE_TOO_BIG: u16 = 1009;
    /// The client needed an extension the server did not agree to.
    pub const MANDATORY_EXTENSION: u16 = 1010;
    /// The server hit an unexpected condition.
    pub const INTERNAL_ERROR: u16 = 1011;
    /// The server is restarting.
    pub const SERVICE_RESTART: u16 = 1012;
    /// The server is overloaded; the client may try again later.
    pub const TRY_AGAIN_LATER: u16 = 1013;
    /// A gateway got a bad answer from the server behind it.
    pub const BAD_GATEWAY: u16 = 1014;
    /// The TLS handshake failed. Never sent on the wire.
    pub const TLS_HANDSHAKE: u16 = 1015;

    /// Whether a close frame may carry this code: the registered codes
    /// that may be sent, and the 3000 to 4999 range left to libraries and
    /// applications. Codes below 1000, 1004 to 1006, 1015 and the rest of
    /// the reserved 1000 to 2999 range may not.
    pub fn is_sendable(code: u16) -> bool {
        matches!(code, 1000..=1003 | 1007..=1014 | 3000..=4999)
    }
}

/// What a frame carries, from its 4-bit opcode.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Opcode {
    /// More of the message an earlier text or binary frame started (0x0).
    Continuation,
    /// The start of a UTF-8 text message (0x1).
    Text,
    /// The start of a binary message (0x2).
    Binary,
    /// A close frame (0x8).
    Close,
    /// A ping, which the other side answers with a pong (0x9).
    Ping,
    /// A pong, the answer to a ping (0xA).
    Pong,
}

impl Opcode {
    /// The opcode for a 4-bit value, or `None` for the reserved values.
    pub fn from_u8(value: u8) -> Option<Opcode> {
        match value {
            0x0 => Some(Opcode::Continuation),
            0x1 => Some(Opcode::Text),
            0x2 => Some(Opcode::Binary),
            0x8 => Some(Opcode::Close),
            0x9 => Some(Opcode::Ping),
            0xa => Some(Opcode::Pong),
            _ => None,
        }
    }

    /// The opcode's 4-bit value.
    pub fn to_u8(self) -> u8 {
        match self {
            Opcode::Continuation => 0x0,
            Opcode::Text => 0x1,
            Opcode::Binary => 0x2,
            Opcode::Close => 0x8,
            Opcode::Ping => 0x9,
            Opcode::Pong => 0xa,
        }
    }

    /// Whether frames with this opcode are control frames: close, ping and
    /// pong. Control frames are never split and carry at most 125 bytes.
    pub fn is_control(self) -> bool {
        matches!(self, Opcode::Close | Opcode::Ping | Opcode::Pong)
    }
}

/// Why WebSocket bytes, a handshake, or a value to write are not valid.
///
/// A frame or message reader stops at the first one. A real endpoint then
/// sends a close frame with [`Error::close_code`] and drops the
/// connection. A server that refuses an opening handshake answers with
/// [`Error::status_code`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// One of the three reserved bits was set, and no extension that uses
    /// them was agreed. The value holds the three bits.
    ReservedBits(u8),
    /// The opcode was one of the reserved values.
    ReservedOpcode(u8),
    /// A control frame did not have its final bit set.
    FragmentedControl,
    /// A control frame's payload was longer than 125 bytes.
    ControlTooLong,
    /// The length used a longer form than it needed. A 16-bit length must
    /// be at least 126, and a 64-bit length more than 65535.
    NonMinimalLength,
    /// The most significant bit of a 64-bit length was set.
    LengthHighBit,
    /// A frame's payload was longer than [`MAX_PAYLOAD`].
    PayloadTooLarge(u64),
    /// A close frame's payload was shorter than the two-byte code.
    CloseShort,
    /// A close frame's payload was longer than a control frame may carry.
    CloseTooLong,
    /// The close code may not be sent in a close frame.
    CloseCode(u16),
    /// The close reason was not UTF-8.
    CloseUtf8,
    /// A server read a frame that was not masked.
    Unmasked,
    /// A client read a frame that was masked.
    Masked,
    /// A continuation frame came with no message in progress.
    UnexpectedContinuation,
    /// A new text or binary frame came before the last message ended.
    ExpectedContinuation,
    /// A text message was not UTF-8.
    InvalidUtf8,
    /// A message was longer than the decoder's limit.
    TooBig,
    /// The bytes ended before the frame did.
    Truncated,
    /// Bytes followed the frame.
    Trailing,
    /// The value cannot be written without changing it.
    Unwritable,
    /// The output could not be allocated.
    Allocation,
    /// There were more than [`MAX_HEADERS`] header fields.
    TooManyHeaders,
    /// A field the handshake reads had a value longer than
    /// [`MAX_FIELD_LEN`] bytes. A server answers `431 Request Header
    /// Fields Too Large`.
    FieldTooLong,
    /// The request had no `Host` field, more than one, or one that is not
    /// a host with an optional port (RFC 3986 section 3.2).
    MissingHost,
    /// The request had more than one `Origin` field (RFC 6454 section
    /// 7.3).
    Origin,
    /// A request's `Upgrade` did not list `websocket`, or a response's
    /// `Upgrade` held anything other than `websocket` alone.
    Upgrade,
    /// `Connection` did not list `Upgrade`.
    Connection,
    /// `Sec-WebSocket-Version` named a version other than 13. A server
    /// answers `426 Upgrade Required` with `Sec-WebSocket-Version: 13`, so
    /// the client can retry.
    Version,
    /// `Sec-WebSocket-Version` was missing or repeated. The request is
    /// malformed, and a server answers `400 Bad Request`.
    MissingVersion,
    /// `Sec-WebSocket-Key` was missing, repeated, or not base64 for 16
    /// bytes.
    Key,
    /// `Sec-WebSocket-Accept` was missing or did not match the key.
    Accept,
    /// `Sec-WebSocket-Protocol` held something other than tokens, no
    /// name at all, too many of them, a name twice, or, in a response,
    /// one the client did not offer.
    Protocol,
    /// `Sec-WebSocket-Extensions` did not follow the grammar of RFC 6455
    /// section 9.1, held no extension at all, or too many of them; or a
    /// response held the field at all, since this module offers none.
    Extension,
}

impl Error {
    /// The close code a real endpoint sends for this error: 1007 for bad
    /// text, 1009 for a message or frame too big, and 1002 for the rest.
    pub fn close_code(self) -> u16 {
        match self {
            Error::InvalidUtf8 | Error::CloseUtf8 => close_code::INVALID_DATA,
            Error::TooBig | Error::PayloadTooLarge(_) => close_code::MESSAGE_TOO_BIG,
            _ => close_code::PROTOCOL_ERROR,
        }
    }

    /// The HTTP status a server answers a request it refuses with: 426
    /// (with `Sec-WebSocket-Version: 13`) for [`Error::Version`], 431 for
    /// [`Error::FieldTooLong`], and 400 for the rest. The errors only
    /// [`check_response`] gives have no status, since a client answers
    /// nothing; they get 400 too.
    pub fn status_code(self) -> u16 {
        match self {
            Error::Version => 426,
            Error::FieldTooLong => 431,
            _ => 400,
        }
    }
}

fictionet::error_display!(Error, f, {
    Error::ReservedBits(b) => {
        write!(f, "reserved bits {b:#05b} set with no extension agreed")
    }
    Error::ReservedOpcode(o) => write!(f, "reserved opcode {o:#x}"),
    Error::FragmentedControl => write!(f, "control frame without the final bit"),
    Error::ControlTooLong => {
        write!(f, "control frame payload over {MAX_CONTROL_PAYLOAD} bytes")
    }
    Error::NonMinimalLength => write!(f, "payload length not in its shortest form"),
    Error::LengthHighBit => write!(f, "64-bit payload length with its top bit set"),
    Error::PayloadTooLarge(n) => write!(
        f,
        "payload of {n} bytes is over the {MAX_PAYLOAD}-byte limit"
    ),
    Error::CloseShort => write!(f, "close payload shorter than 2 bytes"),
    Error::CloseTooLong => write!(f, "close payload over {MAX_CONTROL_PAYLOAD} bytes"),
    Error::CloseCode(c) => write!(f, "close code {c} may not be sent"),
    Error::CloseUtf8 => write!(f, "close reason is not UTF-8"),
    Error::Unmasked => write!(f, "client frame not masked"),
    Error::Masked => write!(f, "server frame masked"),
    Error::UnexpectedContinuation => {
        write!(f, "continuation frame with no message in progress")
    }
    Error::ExpectedContinuation => write!(f, "new message before the last one ended"),
    Error::InvalidUtf8 => write!(f, "text message is not UTF-8"),
    Error::TooBig => write!(f, "message over the decoder's size limit"),
    Error::Truncated => f.write_str("incomplete WebSocket frame"),
    Error::Trailing => f.write_str("bytes after WebSocket frame"),
    Error::Unwritable => f.write_str("value cannot be written without changing it"),
    Error::Allocation => f.write_str("WebSocket output allocation failed"),
    Error::TooManyHeaders => f.write_str("too many header fields"),
    Error::FieldTooLong => f.write_str("header field value too long"),
    Error::MissingHost => f.write_str("no single, valid Host field"),
    Error::Origin => f.write_str("more than one Origin field"),
    Error::Upgrade => f.write_str("Upgrade does not list websocket"),
    Error::Connection => f.write_str("Connection does not list Upgrade"),
    Error::Version => f.write_str("Sec-WebSocket-Version is not 13"),
    Error::MissingVersion => f.write_str("no single Sec-WebSocket-Version field"),
    Error::Key => f.write_str("Sec-WebSocket-Key is missing or not 16 bytes of base64"),
    Error::Accept => f.write_str("Sec-WebSocket-Accept does not match the key"),
    Error::Protocol => f.write_str("bad Sec-WebSocket-Protocol"),
    Error::Extension => f.write_str("bad Sec-WebSocket-Extensions"),
});

/// A frame header: everything before the payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    /// Whether this is the last frame of its message.
    pub fin: bool,
    /// What the frame carries.
    pub opcode: Opcode,
    /// The masking key, present on every frame a client sends.
    pub mask: Option<[u8; 4]>,
    /// The payload length, at most [`MAX_PAYLOAD`].
    pub len: usize,
    /// The header's own length, 2 to [`MAX_HEADER_LEN`] bytes.
    pub header_len: usize,
}

impl Header {
    /// Reads the header at the start of `b`. It returns `Ok(None)` when `b`
    /// ends before the header does. An error depends only on the bytes it
    /// has seen, so it shows up as soon as the bad byte arrives.
    pub fn parse(b: &[u8]) -> Result<Option<Header>, Error> {
        let Some(&b0) = b.first() else {
            return Ok(None);
        };
        let rsv = (b0 >> 4) & 0x07;
        if rsv != 0 {
            return Err(Error::ReservedBits(rsv));
        }
        let opcode = Opcode::from_u8(b0 & 0x0f).ok_or(Error::ReservedOpcode(b0 & 0x0f))?;
        let fin = b0 & 0x80 != 0;
        if opcode.is_control() && !fin {
            return Err(Error::FragmentedControl);
        }
        let Some(&b1) = b.get(1) else { return Ok(None) };
        let short = b1 & 0x7f;
        if opcode.is_control() && usize::from(short) > MAX_CONTROL_PAYLOAD {
            return Err(Error::ControlTooLong);
        }
        let (len, mut at) = match short {
            126 => {
                let Some(x) = b.get(2..4) else {
                    return Ok(None);
                };
                let n = u16::from_be_bytes([x[0], x[1]]);
                if n < 126 {
                    return Err(Error::NonMinimalLength);
                }
                (u64::from(n), 4)
            }
            127 => {
                let Some(x) = b.get(2..10) else {
                    return Ok(None);
                };
                let mut a = [0u8; 8];
                a.copy_from_slice(x);
                let n = u64::from_be_bytes(a);
                if n >> 63 != 0 {
                    return Err(Error::LengthHighBit);
                }
                if n <= 0xffff {
                    return Err(Error::NonMinimalLength);
                }
                (n, 10)
            }
            n => (u64::from(n), 2),
        };
        let len = match usize::try_from(len) {
            Ok(n) if n <= MAX_PAYLOAD => n,
            _ => return Err(Error::PayloadTooLarge(len)),
        };
        let mask = if b1 & 0x80 != 0 {
            let Some(x) = b.get(at..at + 4) else {
                return Ok(None);
            };
            at += 4;
            Some([x[0], x[1], x[2], x[3]])
        } else {
            None
        };
        Ok(Some(Header {
            fin,
            opcode,
            mask,
            len,
            header_len: at,
        }))
    }

    fn parse_exact(bytes: &[u8]) -> Result<Header, Error> {
        let header = Self::parse(bytes)?.ok_or(Error::Truncated)?;
        match header.frame_len().cmp(&bytes.len()) {
            core::cmp::Ordering::Less => Err(Error::Trailing),
            core::cmp::Ordering::Greater => Err(Error::Truncated),
            core::cmp::Ordering::Equal => Ok(header),
        }
    }

    /// The header and payload lengths together: the whole frame. For a
    /// header built by hand with a huge length it stops at `usize::MAX`.
    pub fn frame_len(&self) -> usize {
        self.header_len.saturating_add(self.len)
    }

    fn payload(self, bytes: &[u8]) -> Option<&[u8]> {
        bytes.get(self.header_len..self.frame_len())
    }
}

/// One WebSocket frame. The payload is kept unmasked; the masking key, if
/// any, is applied when the frame is written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame {
    /// Whether this is the last frame of its message.
    pub fin: bool,
    /// What the frame carries.
    pub opcode: Opcode,
    /// The masking key. A client must mask every frame and a server none.
    pub mask: Option<[u8; 4]>,
    /// The payload, unmasked.
    pub payload: Vec<u8>,
}

impl Frame {
    /// A final, unmasked frame.
    pub fn new(opcode: Opcode, payload: Vec<u8>) -> Frame {
        Frame {
            fin: true,
            opcode,
            mask: None,
            payload,
        }
    }

    fn from_header(b: &[u8], h: Header) -> Option<Frame> {
        let body = h.payload(b)?;
        let mut payload = body.to_vec();
        if let Some(key) = h.mask {
            apply_mask(&mut payload, key, 0);
        }
        Some(Frame {
            fin: h.fin,
            opcode: h.opcode,
            mask: h.mask,
            payload,
        })
    }
}

/// Masks or unmasks `data` in place with a 4-byte key. Masking twice with
/// the same key gives the data back. `offset` is how far into the payload
/// `data` starts, for a payload handled in pieces.
pub fn apply_mask(data: &mut [u8], key: [u8; 4], offset: usize) {
    for (i, byte) in data.iter_mut().enumerate() {
        // 2^64 is a multiple of 4, so wrapping keeps the key's phase.
        *byte ^= key[offset.wrapping_add(i) % 4];
    }
}

/// The code and reason a close frame carries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Close {
    /// Why the connection is closing; see [`close_code`].
    pub code: u16,
    /// Text for people reading logs, at most [`MAX_CLOSE_REASON`] bytes.
    pub reason: String,
}

impl Close {
    /// A close with a code and an empty reason.
    pub fn new(code: u16) -> Close {
        Close {
            code,
            reason: String::new(),
        }
    }
}

/// Reads an optional close code and reason; empty payloads carry neither.
fn parse_close(payload: &[u8]) -> Result<Option<Close>, Error> {
    if payload.is_empty() {
        Ok(None)
    } else {
        Close::parse(payload).map(Some)
    }
}

impl Wire for Close {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a close payload with a code. Refuses fewer than two bytes,
    /// more than [`MAX_CONTROL_PAYLOAD`] bytes, reserved codes, and invalid
    /// UTF-8. An empty close frame is represented by [`Message::Close`].
    fn parse(payload: &[u8]) -> Result<Self, Error> {
        match payload {
            [] | [_] => Err(Error::CloseShort),
            _ if payload.len() > MAX_CONTROL_PAYLOAD => Err(Error::CloseTooLong),
            [hi, lo, rest @ ..] => {
                let code = u16::from_be_bytes([*hi, *lo]);
                if !close_code::is_sendable(code) {
                    return Err(Error::CloseCode(code));
                }
                let reason = std::str::from_utf8(rest).map_err(|_| Error::CloseUtf8)?;
                Ok(Close {
                    code,
                    reason: reason.to_string(),
                })
            }
        }
    }

    /// Writes the code and UTF-8 reason. Refuses reserved codes and reasons
    /// over [`MAX_CLOSE_REASON`] bytes without changing `out`.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if !close_code::is_sendable(self.code) || self.reason.len() > MAX_CLOSE_REASON {
            return Err(Error::Unwritable);
        }
        let size = self.reason.len().checked_add(2).ok_or(Error::Unwritable)?;
        out.try_reserve(size).map_err(|_| Error::Allocation)?;
        out.extend_from_slice(&self.code.to_be_bytes());
        out.extend_from_slice(self.reason.as_bytes());
        Ok(())
    }
}

/// A whole message, put back together from its frames.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Message {
    /// A text message, checked to be UTF-8.
    Text(String),
    /// A binary message.
    Binary(Vec<u8>),
    /// A ping and its payload. The other side should answer with a pong
    /// carrying the same payload.
    Ping(Vec<u8>),
    /// A pong and its payload.
    Pong(Vec<u8>),
    /// A close frame, with its code and reason if it had one. The other
    /// side should answer with a close frame of its own, then stop.
    Close(Option<Close>),
}

impl Message {
    /// The opcode of the message's first frame.
    pub fn opcode(&self) -> Opcode {
        match self {
            Message::Text(_) => Opcode::Text,
            Message::Binary(_) => Opcode::Binary,
            Message::Ping(_) => Opcode::Ping,
            Message::Pong(_) => Opcode::Pong,
            Message::Close(_) => Opcode::Close,
        }
    }

    /// Builds one final frame, masked when `mask` is present. Refuses data
    /// over [`MAX_MESSAGE`], control payloads over [`MAX_CONTROL_PAYLOAD`],
    /// reserved close codes, and reasons over [`MAX_CLOSE_REASON`].
    pub fn to_frame(&self, mask: Option<[u8; 4]>) -> Result<Frame, Error> {
        let data: &[u8] = match self {
            Self::Text(text) => text.as_bytes(),
            Self::Binary(data) | Self::Ping(data) | Self::Pong(data) => data,
            Self::Close(close) => {
                let mut payload = Vec::new();
                if let Some(close) = close {
                    close.write(&mut payload)?;
                }
                return Ok(Frame {
                    fin: true,
                    opcode: Opcode::Close,
                    mask,
                    payload,
                });
            }
        };
        let limit = if self.opcode().is_control() {
            MAX_CONTROL_PAYLOAD
        } else {
            MAX_MESSAGE
        };
        if data.len() > limit {
            return Err(Error::Unwritable);
        }
        let mut payload = Vec::new();
        payload
            .try_reserve_exact(data.len())
            .map_err(|_| Error::Allocation)?;
        payload.extend_from_slice(data);
        Ok(Frame {
            fin: true,
            opcode: self.opcode(),
            mask,
            payload,
        })
    }

    /// Builds frames of at most `max_fragment` data bytes. Clamps the fragment
    /// size to 1 through [`MAX_PAYLOAD`]. Refuses values that [`Self::to_frame`]
    /// refuses. Control messages stay in one frame. Text may split inside a
    /// character; readers validate the whole message. Clients should use
    /// [`Self::to_masked_frames`] for a fresh key per frame.
    pub fn to_frames(
        &self,
        max_fragment: usize,
        mask: Option<[u8; 4]>,
    ) -> Result<Vec<Frame>, Error> {
        let frame = self.to_frame(mask)?;
        let size = max_fragment.clamp(1, MAX_PAYLOAD);
        if frame.opcode.is_control() || frame.payload.len() <= size {
            return Ok(vec![frame]);
        }
        let count = frame.payload.len().div_ceil(size);
        let mut frames = Vec::new();
        frames
            .try_reserve_exact(count)
            .map_err(|_| Error::Allocation)?;
        for (i, chunk) in frame.payload.chunks(size).enumerate() {
            frames.push(Frame {
                fin: i.saturating_add(1) == count,
                opcode: if i == 0 {
                    frame.opcode
                } else {
                    Opcode::Continuation
                },
                mask,
                payload: chunk.to_vec(),
            });
        }
        Ok(frames)
    }

    /// Builds fragments with a separate key from `next_key` for each frame.
    /// Refuses the same values as [`Self::to_frame`] before calling `next_key`.
    /// The caller supplies four fresh random bytes on each call.
    pub fn to_masked_frames(
        &self,
        max_fragment: usize,
        mut next_key: impl FnMut() -> [u8; 4],
    ) -> Result<Vec<Frame>, Error> {
        let mut frames = self.to_frames(max_fragment, None)?;
        for frame in &mut frames {
            frame.mask = Some(next_key());
        }
        Ok(frames)
    }
}

use fictionet::stdlib::codec::Side;

/// A text or binary message whose last frame has not come yet.
#[derive(Debug)]
struct Partial {
    opcode: Opcode,
    data: Vec<u8>,
    /// How many bytes of text are known to be valid UTF-8.
    checked: usize,
}

impl Partial {
    /// Appends a continuation's payload. The allocation grows by doubling,
    /// as a vector's does, but never past `limit`: `check_header` keeps
    /// the message within it, so its allocation stays within it too.
    fn append(&mut self, payload: &[u8], limit: usize) {
        let want = self.data.len() + payload.len();
        if want > self.data.capacity() {
            let to = self.data.capacity().saturating_mul(2).min(limit).max(want);
            self.data.reserve_exact(to - self.data.len());
        }
        self.data.extend_from_slice(payload);
    }
}

/// A copy holds what the original holds, its allocation included, so the
/// two report the same [`held`](codec::Decode::held) and grow alike.
impl Clone for Partial {
    fn clone(&self) -> Self {
        let mut data = Vec::with_capacity(self.data.capacity());
        data.extend_from_slice(&self.data);
        Partial {
            opcode: self.opcode,
            data,
            checked: self.checked,
        }
    }
}

impl Wire for Frame {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one frame and unmasks its payload. Refuses incomplete
    /// or trailing bytes, invalid headers, and invalid close payloads.
    /// [`Frames`] checks mask direction; [`Messages`] also checks continuation
    /// order and text. A fragment may end inside a UTF-8 character.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let header = Header::parse_exact(bytes)?;
        let frame = Self::from_header(bytes, header).ok_or(Error::Truncated)?;
        if frame.opcode == Opcode::Close {
            parse_close(&frame.payload)?;
        }
        Ok(frame)
    }

    /// Writes the shortest length form and applies the masking key. Refuses
    /// non-final control frames, oversized payloads, and invalid close
    /// payloads without changing `out`. A frame carries at most [`MAX_PAYLOAD`]
    /// bytes, or [`MAX_CONTROL_PAYLOAD`] for a control frame.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        write_frame(out, self.fin, self.opcode, self.mask, &self.payload)
    }
}

fn write_frame(
    out: &mut Vec<u8>,
    fin: bool,
    opcode: Opcode,
    mask: Option<[u8; 4]>,
    payload: &[u8],
) -> Result<(), Error> {
    if payload.len() > MAX_PAYLOAD
        || opcode.is_control() && (!fin || payload.len() > MAX_CONTROL_PAYLOAD)
        || opcode == Opcode::Close && parse_close(payload).is_err()
    {
        return Err(Error::Unwritable);
    }
    let size = payload
        .len()
        .checked_add(MAX_HEADER_LEN)
        .ok_or(Error::Unwritable)?;
    out.try_reserve(size).map_err(|_| Error::Allocation)?;
    write_header(out, fin, opcode, mask, payload.len());
    let start = out.len();
    out.extend_from_slice(payload);
    if let Some(key) = mask {
        apply_mask(&mut out[start..], key, 0);
    }
    Ok(())
}

// Shared by the writer and its bounded proof; payload copying stays in write_frame.
fn write_header(out: &mut Vec<u8>, fin: bool, opcode: Opcode, mask: Option<[u8; 4]>, len: usize) {
    out.push(if fin { 0x80 } else { 0 } | opcode.to_u8());
    let masked = if mask.is_some() { 0x80 } else { 0 };
    match len {
        n if n < 126 => out.push(masked | n as u8),
        n if n <= 0xffff => {
            out.push(masked | 126);
            out.extend_from_slice(&(n as u16).to_be_bytes());
        }
        n => {
            out.push(masked | 127);
            out.extend_from_slice(&(n as u64).to_be_bytes());
        }
    }
    if let Some(key) = mask {
        out.extend_from_slice(&key);
    }
}

/// Reads one frame per call without retaining input bytes.
///
/// The side is the receiver: servers require masked frames, and clients
/// require unmasked frames. Data payloads are bounded by [`Self::limit`];
/// control payloads may still use all 125 bytes.
/// Lengths are refused from the header. Partial frames return [`Step::Need`],
/// including at EOF, so [`codec::Stream`] reports truncation.
/// A valid close payload yields its frame, then [`Step::End`]. Use
/// [`codec::Stream::into_parts`] or [`codec::Stream::swap`] to retain the
/// unread suffix. Keep any bytes not accepted by [`codec::pump`] as well.
/// Use [`Messages`] for continuation order and text validation.
#[derive(Clone, Debug)]
pub struct Frames {
    receiver: Side,
    limit: usize,
    closed: bool,
}

/// The complete configuration and terminal state of a frame decoder.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FramesSnapshot {
    /// The side receiving frames.
    pub receiver: Side,
    /// The largest accepted data payload.
    pub limit: usize,
    /// Whether a close frame has been received.
    pub closed: bool,
}

impl Frames {
    /// Copies every field that affects subsequent frame decoding.
    pub fn snapshot(&self) -> FramesSnapshot {
        FramesSnapshot {
            receiver: self.receiver,
            limit: self.limit,
            closed: self.closed,
        }
    }

    /// Reads frames for `receiver` with data payloads up to [`MAX_PAYLOAD`].
    /// Servers require masked frames from clients. Clients require unmasked
    /// frames from servers.
    pub fn for_receiver(receiver: Side) -> Self {
        Self {
            receiver,
            limit: MAX_PAYLOAD,
            closed: false,
        }
    }

    /// Sets the data payload limit, clamped to [`MAX_PAYLOAD`]. Zero
    /// permits empty data frames. Control frames keep their protocol limit.
    pub fn with_limit(self, limit: usize) -> Self {
        Self {
            limit: limit.min(MAX_PAYLOAD),
            ..self
        }
    }

    /// The largest accepted data payload, excluding its header.
    pub fn limit(&self) -> usize {
        self.limit
    }

    /// The endpoint receiving these frames.
    pub fn receiver(&self) -> Side {
        self.receiver
    }

    fn header(&self, input: &[u8]) -> Result<Option<Header>, Error> {
        let Some(h) = Header::parse(input)? else {
            return Ok(None);
        };
        match (self.receiver, h.mask.is_some()) {
            (Side::Server, false) => return Err(Error::Unmasked),
            (Side::Client, true) => return Err(Error::Masked),
            _ => {}
        }
        if !h.opcode.is_control() && h.len > self.limit {
            return Err(Error::TooBig);
        }
        Ok(Some(h))
    }
}

impl codec::Decode for Frames {
    type Item = Frame;
    type Error = Error;
    const NAME: &'static str = "WebSocket frames";

    fn capacity(&self) -> usize {
        MAX_HEADER_LEN + self.limit.max(MAX_CONTROL_PAYLOAD)
    }

    fn decode(&mut self, input: &[u8], _eof: bool) -> Result<Step<Frame>, Error> {
        if self.closed {
            return Ok(Step::End);
        }
        let Some(h) = self.header(input)? else {
            return Ok(Step::Need);
        };
        let Some(frame) = Frame::from_header(input, h) else {
            return Ok(Step::Need);
        };
        if h.opcode == Opcode::Close {
            parse_close(&frame.payload)?;
            self.closed = true;
        }
        Ok(Step::Item(frame, h.frame_len()))
    }
}

/// Joins [`Frames`] into messages as one [`codec::Decode`] stack.
///
/// Unlike a byte [`codec::Pipe`], this layer keeps frame opcodes and FIN
/// boundaries. Ping and pong pass through without changing the partial
/// message. Close releases that partial message and yields its own item,
/// then `End`, preserving unread bytes for handoff. Continuation errors
/// and invalid UTF-8 are terminal. Text is checked incrementally, including
/// characters split across fragments. EOF inside a frame is truncation;
/// EOF between fragments is [`codec::AssembleError::Incomplete`], even
/// when the unfinished message is empty. Held bytes never exceed the
/// configured message limit, which is clamped to [`MAX_MESSAGE`].
///
/// Errors use [`codec::AssembleError::Inner`] for protocol failures and
/// [`codec::AssembleError::Incomplete`] for EOF between fragments. A message
/// over the limit, in one frame or several, gives `Inner(Error::TooBig)`,
/// whose [`Error::close_code`] is [`close_code::MESSAGE_TOO_BIG`]. The
/// handshake and write variants are not returned by this decoder.
///
/// ```
/// use fictionet::stdlib::{codec::{Side, Stream, Wire}, protocols::websocket::{Messages, Frame, Opcode}};
/// let mut stream = Stream::new(Messages::for_receiver(Side::Server));
/// let frame = Frame { fin: true, opcode: Opcode::Close, mask: Some([1; 4]), payload: vec![] };
/// let mut bytes = Wire::to_bytes(&frame)?;
/// bytes.extend_from_slice(b"next protocol");
/// assert_eq!(stream.push(&bytes), bytes.len());
/// assert!(stream.next().is_some());
/// assert!(stream.next().is_none());
/// let (buffer, _) = stream.into_parts();
/// assert_eq!(buffer.unread(), b"next protocol");
/// # Ok::<(), Box<dyn core::error::Error>>(())
/// ```
#[derive(Clone, Debug)]
pub struct Messages {
    frames: Frames,
    limit: usize,
    partial: Option<Partial>,
}

/// The complete state of a message decoder, including retained allocation.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct MessagesSnapshot {
    /// The side receiving the frames.
    pub receiver: Side,
    /// The frame payload limit.
    pub frame_limit: usize,
    /// Whether a close has been received.
    pub closed: bool,
    /// The assembled message limit.
    pub limit: usize,
    /// The unfinished message, if any.
    pub partial: Option<PartialSnapshot>,
}

/// The retained bytes and validation progress of an unfinished message.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PartialSnapshot {
    /// The message's original opcode.
    pub opcode: Opcode,
    /// The bytes received so far.
    pub data: Vec<u8>,
    /// The allocation retained by the decoder.
    pub capacity: usize,
    /// The prefix already validated as UTF-8.
    pub checked: usize,
}

impl Messages {
    /// Copies every field that can affect subsequent decoding or accounting.
    pub fn snapshot(&self) -> MessagesSnapshot {
        MessagesSnapshot {
            receiver: self.frames.receiver,
            frame_limit: self.frames.limit,
            closed: self.frames.closed,
            limit: self.limit,
            partial: self.partial.as_ref().map(|partial| PartialSnapshot {
                opcode: partial.opcode,
                data: partial.data.clone(),
                capacity: partial.data.capacity(),
                checked: partial.checked,
            }),
        }
    }

    /// Reads messages up to [`MAX_MESSAGE`] for `receiver`.
    /// Servers require masked frames from clients. Clients require unmasked
    /// frames from servers.
    pub fn for_receiver(receiver: Side) -> Self {
        Self::from_frames(
            Frames::for_receiver(receiver).with_limit(MAX_MESSAGE),
            MAX_MESSAGE,
        )
    }

    /// Uses `limit` for data frames and assembled messages, clamped to
    /// [`MAX_MESSAGE`]. Control frames retain their 125-byte limit. Call it
    /// before decoding: a message in progress is dropped.
    pub fn with_limit(self, limit: usize) -> Self {
        Self::from_frames(self.frames.with_limit(limit), limit)
    }

    /// Wraps a frame decoder with a separate message limit. The frame
    /// decoder keeps its own input capacity. Assembly refuses an excessive
    /// sum from the next frame's header, before copying its payload.
    pub fn from_frames(frames: Frames, limit: usize) -> Self {
        Self {
            frames,
            limit: limit.min(MAX_MESSAGE),
            partial: None,
        }
    }

    /// The largest assembled data message in bytes.
    pub fn limit(&self) -> usize {
        self.limit
    }

    fn check_header(&self, input: &[u8]) -> Result<(), Error> {
        if let Some(h) = self.frames.header(input).map_err(|error| match error {
            Error::PayloadTooLarge(_) => Error::TooBig,
            other => other,
        })? {
            match (&self.partial, h.opcode) {
                (None, Opcode::Continuation) => return Err(Error::UnexpectedContinuation),
                (Some(_), Opcode::Text | Opcode::Binary) => {
                    return Err(Error::ExpectedContinuation);
                }
                _ => {}
            }
            if !h.opcode.is_control() && self.assembled().saturating_add(h.len) > self.limit {
                return Err(Error::TooBig);
            }
        }
        Ok(())
    }

    /// The bytes of the message in progress so far.
    fn assembled(&self) -> usize {
        self.partial.as_ref().map_or(0, |p| p.data.len())
    }
}

impl codec::Decode for Messages {
    type Item = Message;
    type Error = codec::AssembleError<Error>;
    const NAME: &'static str = "WebSocket messages";

    fn capacity(&self) -> usize {
        self.frames.capacity()
    }

    /// What the message in progress holds: its allocation, never past the
    /// limit.
    fn held(&self) -> usize {
        self.partial.as_ref().map_or(0, |p| p.data.capacity())
    }

    fn decode(&mut self, input: &[u8], eof: bool) -> Result<Step<Message>, Self::Error> {
        use codec::AssembleError::{Incomplete, Inner};
        if self.frames.closed {
            return Ok(Step::End);
        }
        self.check_header(input).map_err(Inner)?;
        let (frame, used) = match self.frames.decode(input, eof).map_err(Inner)? {
            Step::Item(frame, used) => (frame, used),
            Step::Need if eof && input.is_empty() && self.partial.is_some() => {
                return Err(Incomplete { held: self.held() });
            }
            Step::Need => return Ok(Step::Need),
            Step::Skip(n) => return Ok(Step::Skip(n)),
            Step::End => return Ok(Step::End),
        };
        match frame.opcode {
            Opcode::Ping => return Ok(Step::Item(Message::Ping(frame.payload), used)),
            Opcode::Pong => return Ok(Step::Item(Message::Pong(frame.payload), used)),
            Opcode::Close => {
                let close = parse_close(&frame.payload).map_err(Inner)?;
                self.partial = None;
                return Ok(Step::Item(Message::Close(close), used));
            }
            Opcode::Text | Opcode::Binary => {
                self.partial = Some(Partial {
                    opcode: frame.opcode,
                    data: frame.payload,
                    checked: 0,
                });
            }
            Opcode::Continuation => {
                if let Some(p) = self.partial.as_mut() {
                    p.append(&frame.payload, self.limit);
                }
            }
        }
        if let Some(p) = self.partial.as_mut() {
            if p.opcode == Opcode::Text {
                validate_text(&p.data, &mut p.checked, frame.fin).map_err(Inner)?;
            }
            if frame.fin {
                let data = core::mem::take(&mut p.data);
                let message = if p.opcode == Opcode::Text {
                    Message::Text(String::from_utf8(data).map_err(|_| Inner(Error::InvalidUtf8))?)
                } else {
                    Message::Binary(data)
                };
                self.partial = None;
                return Ok(Step::Item(message, used));
            }
        }
        Ok(Step::Skip(used))
    }
}

fn validate_text(data: &[u8], checked: &mut usize, fin: bool) -> Result<(), Error> {
    let rest = data.get(*checked..).unwrap_or_default();
    match core::str::from_utf8(rest) {
        Ok(_) => *checked = data.len(),
        Err(e) if e.error_len().is_some() || fin => return Err(Error::InvalidUtf8),
        Err(e) => *checked = checked.saturating_add(e.valid_up_to()),
    }
    Ok(())
}

/// A valid client upgrade request, as [`check_request`] reads it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Upgrade {
    /// The client's `Sec-WebSocket-Key`, trimmed.
    pub key: String,
    /// The `Sec-WebSocket-Accept` value the server must answer with, as
    /// [`accept_key`] works it out from `key`.
    pub accept: String,
    /// The subprotocols the client offered, in its order of preference.
    pub protocols: Vec<String>,
    /// The names of the extensions the client offered. This module agrees
    /// to none of them.
    pub extensions: Vec<String>,
    /// The `Origin` field, which browsers send.
    pub origin: Option<String>,
}

impl Upgrade {
    /// Builds the fields of a `101 Switching Protocols` reply. Refuses an
    /// invalid key, an accept value that does not match it, or a selected
    /// protocol that is invalid or was not offered. The caller writes the
    /// HTTP response using these fields.
    pub fn response_headers(&self, protocol: Option<&str>) -> Result<Vec<(String, String)>, Error> {
        if self.key.len() != 24
            || base64::decode(self.key.as_bytes(), Padding::Canonical)
                .is_none_or(|bytes| bytes.len() != KEY_LEN)
            || self.accept != accept_key(&self.key)
        {
            return Err(Error::Unwritable);
        }
        if let Some(protocol) = protocol
            && (!is_token(protocol)
                || protocol.len() > MAX_FIELD_LEN
                || !self.protocols.iter().any(|p| p == protocol))
        {
            return Err(Error::Unwritable);
        }
        let mut out = vec![
            ("Upgrade".to_string(), "websocket".to_string()),
            ("Connection".to_string(), "Upgrade".to_string()),
            ("Sec-WebSocket-Accept".to_string(), self.accept.clone()),
        ];
        if let Some(protocol) = protocol {
            out.push(("Sec-WebSocket-Protocol".to_string(), protocol.to_string()));
        }
        Ok(out)
    }
}

/// The `Sec-WebSocket-Accept` value for a client's key: the base64 of the
/// SHA-1 of the key followed by [`GUID`].
pub fn accept_key(key: &str) -> String {
    base64_encode(&sha1(&[key.as_bytes(), GUID.as_bytes()]))
}

/// The `Sec-WebSocket-Key` value for 16 random bytes a client picked.
pub fn key_from_bytes(nonce: [u8; KEY_LEN]) -> String {
    base64_encode(&nonce)
}

/// Checks the header fields of a client's opening request, given as name
/// and value pairs, and works out the accept value. Names are matched
/// without regard to case. The caller checks the request line itself: a
/// `GET` with HTTP/1.1 or later.
pub fn check_request<N: AsRef<str>, V: AsRef<str>>(headers: &[(N, V)]) -> Result<Upgrade, Error> {
    if headers.len() > MAX_HEADERS {
        return Err(Error::TooManyHeaders);
    }
    check_lengths(headers)?;
    let mut hosts = fields(headers, "host");
    match (hosts.next(), hosts.next()) {
        (Some(h), None) if is_authority(h) => {}
        _ => return Err(Error::MissingHost),
    }
    if !field_list(headers, "upgrade")
        .iter()
        .any(|t| t.eq_ignore_ascii_case("websocket"))
    {
        return Err(Error::Upgrade);
    }
    check_connection(headers)?;
    let mut versions = fields(headers, "sec-websocket-version");
    match (versions.next(), versions.next()) {
        (Some(v), None) if v == VERSION => {}
        (Some(_), None) => return Err(Error::Version),
        _ => return Err(Error::MissingVersion),
    }
    let mut keys = fields(headers, "sec-websocket-key");
    let key = match (keys.next(), keys.next()) {
        (Some(k), None)
            if k.len() == 24
                && base64::decode((k).as_bytes(), Padding::Canonical)
                    .is_some_and(|b| b.len() == KEY_LEN) =>
        {
            k
        }
        _ => return Err(Error::Key),
    };
    let mut protocols = Vec::new();
    for value in fields(headers, "sec-websocket-protocol") {
        // Section 4.1: the field is 1#token, so it holds at least one.
        let items = split_list(value);
        if items.is_empty() {
            return Err(Error::Protocol);
        }
        for item in items {
            if !is_token(item)
                || protocols.len() >= MAX_PROTOCOLS
                || protocols.iter().any(|p| p == item)
            {
                return Err(Error::Protocol);
            }
            protocols.push(item.to_string());
        }
    }
    let mut extensions = Vec::new();
    for value in fields(headers, "sec-websocket-extensions") {
        // Section 9.1: the field is 1#extension.
        let items = split_list(value);
        if items.is_empty() {
            return Err(Error::Extension);
        }
        for item in items {
            match extension_name(item) {
                Some(name) if extensions.len() < MAX_EXTENSIONS => {
                    extensions.push(name.to_string())
                }
                _ => return Err(Error::Extension),
            }
        }
    }
    let mut origins = fields(headers, "origin");
    let origin = origins.next().map(str::to_string);
    if origins.next().is_some() {
        return Err(Error::Origin);
    }
    Ok(Upgrade {
        key: key.to_string(),
        accept: accept_key(key),
        protocols,
        extensions,
        origin,
    })
}

/// Builds fields for a client's opening request. The caller writes them
/// after `GET <path> HTTP/1.1`. `nonce` should be 16 fresh random bytes.
/// Refuses an invalid or oversized host, invalid or repeated protocols,
/// more than [`MAX_PROTOCOLS`] protocols, or a protocol field longer than
/// [`MAX_FIELD_LEN`]. No requested protocol is omitted.
pub fn request_headers(
    host: &str,
    nonce: [u8; KEY_LEN],
    protocols: &[&str],
) -> Result<Vec<(String, String)>, Error> {
    if host.len() > MAX_FIELD_LEN || !is_authority(host) || protocols.len() > MAX_PROTOCOLS {
        return Err(Error::Unwritable);
    }
    let mut len = 0usize;
    for (i, &protocol) in protocols.iter().enumerate() {
        let add = protocol
            .len()
            .checked_add(if i == 0 { 0 } else { 2 })
            .ok_or(Error::Unwritable)?;
        len = len.checked_add(add).ok_or(Error::Unwritable)?;
        if len > MAX_FIELD_LEN || !is_token(protocol) || protocols[..i].contains(&protocol) {
            return Err(Error::Unwritable);
        }
    }
    let mut out = vec![
        ("Host".to_string(), host.to_string()),
        ("Upgrade".to_string(), "websocket".to_string()),
        ("Connection".to_string(), "Upgrade".to_string()),
        ("Sec-WebSocket-Key".to_string(), key_from_bytes(nonce)),
        ("Sec-WebSocket-Version".to_string(), VERSION.to_string()),
    ];
    if !protocols.is_empty() {
        out.push(("Sec-WebSocket-Protocol".to_string(), protocols.join(", ")));
    }
    Ok(out)
}

/// Checks the header fields of a server's reply to the request a client
/// sent with `key` and the subprotocols `offered`. It returns the
/// subprotocol the server picked, if any. The caller checks the status
/// line itself: status 101.
pub fn check_response<N: AsRef<str>, V: AsRef<str>>(
    headers: &[(N, V)],
    key: &str,
    offered: &[&str],
) -> Result<Option<String>, Error> {
    if headers.len() > MAX_HEADERS {
        return Err(Error::TooManyHeaders);
    }
    check_lengths(headers)?;
    // Section 4.1: the reply's Upgrade field holds "websocket" and nothing
    // else.
    match field_list(headers, "upgrade")[..] {
        [t] if t.eq_ignore_ascii_case("websocket") => {}
        _ => return Err(Error::Upgrade),
    }
    check_connection(headers)?;
    let mut accepts = fields(headers, "sec-websocket-accept");
    match (accepts.next(), accepts.next()) {
        (Some(a), None) if a == accept_key(key.trim_matches(OWS)) => {}
        _ => return Err(Error::Accept),
    }
    // Section 4.1: the client offered no extensions, so the reply may
    // name none, and an empty field is not valid either.
    if fields(headers, "sec-websocket-extensions").next().is_some() {
        return Err(Error::Extension);
    }
    let mut protocols = fields(headers, "sec-websocket-protocol");
    match (protocols.next(), protocols.next()) {
        (None, _) => Ok(None),
        (Some(p), None) if offered.contains(&p) => Ok(Some(p.to_string())),
        _ => Err(Error::Protocol),
    }
}

/// The spaces and tabs HTTP allows around a field value.
const OWS: &[char] = &[' ', '\t'];

/// The trimmed values of every field named `name`, which must be lower
/// case. Names are not trimmed: HTTP allows no whitespace around them.
fn fields<'a, N: AsRef<str>, V: AsRef<str>>(
    headers: &'a [(N, V)],
    name: &'a str,
) -> impl Iterator<Item = &'a str> {
    headers
        .iter()
        .filter(move |(n, _)| n.as_ref().eq_ignore_ascii_case(name))
        .map(|(_, v)| v.as_ref().trim_matches(OWS))
}

/// The items of every field named `name`, as one list.
fn field_list<'a, N: AsRef<str>, V: AsRef<str>>(
    headers: &'a [(N, V)],
    name: &'a str,
) -> Vec<&'a str> {
    fields(headers, name).flat_map(split_list).collect()
}

/// Checks that the `Connection` field both sides send lists `Upgrade`.
fn check_connection<N: AsRef<str>, V: AsRef<str>>(headers: &[(N, V)]) -> Result<(), Error> {
    if field_list(headers, "connection")
        .iter()
        .any(|t| t.eq_ignore_ascii_case("upgrade"))
    {
        Ok(())
    } else {
        Err(Error::Connection)
    }
}

/// The header fields a handshake check reads.
const READ_FIELDS: [&str; 9] = [
    "host",
    "upgrade",
    "connection",
    "sec-websocket-version",
    "sec-websocket-key",
    "sec-websocket-accept",
    "sec-websocket-protocol",
    "sec-websocket-extensions",
    "origin",
];

/// Checks that no field a handshake check reads is longer than
/// [`MAX_FIELD_LEN`], so what the check holds stays small.
fn check_lengths<N: AsRef<str>, V: AsRef<str>>(headers: &[(N, V)]) -> Result<(), Error> {
    let read = |n: &str| READ_FIELDS.iter().any(|r| n.eq_ignore_ascii_case(r));
    if headers
        .iter()
        .any(|(n, v)| v.as_ref().len() > MAX_FIELD_LEN && read(n.as_ref()))
    {
        return Err(Error::FieldTooLong);
    }
    Ok(())
}

/// Splits `value` on `sep` where it falls outside a quoted string.
fn split_unquoted(value: &str, sep: char) -> Vec<&str> {
    let mut out = Vec::new();
    let (mut start, mut quoted, mut escaped) = (0, false, false);
    for (i, c) in value.char_indices() {
        match c {
            _ if escaped => escaped = false,
            '\\' if quoted => escaped = true,
            '"' => quoted = !quoted,
            c if c == sep && !quoted => {
                out.push(&value[start..i]);
                start = i + c.len_utf8();
            }
            _ => {}
        }
    }
    out.push(&value[start..]);
    out
}

/// Splits an HTTP list on commas outside quoted strings, trims each item
/// and drops empty ones.
fn split_list(value: &str) -> Vec<&str> {
    split_unquoted(value, ',')
        .into_iter()
        .map(|s| s.trim_matches(OWS))
        .filter(|s| !s.is_empty())
        .collect()
}

/// The name of one extension in `Sec-WebSocket-Extensions`, if the item
/// follows RFC 6455 section 9.1: a token, then parameters, each
/// `; name` or `; name=value`. A value is a token, or a quoted string
/// that is a token once its escapes are undone.
fn extension_name(item: &str) -> Option<&str> {
    let mut parts = split_unquoted(item, ';').into_iter();
    let name = parts.next()?.trim_matches(OWS);
    if !is_token(name) {
        return None;
    }
    for param in parts {
        let param = param.trim_matches(OWS);
        let (key, value) = match param.split_once('=') {
            Some((k, v)) => (k.trim_matches(OWS), Some(v.trim_matches(OWS))),
            None => (param, None),
        };
        if !is_token(key) || value.is_some_and(|v| !is_token(v) && !is_quoted_token(v)) {
            return None;
        }
    }
    Some(name)
}

/// Whether `s` is a quoted string (RFC 9110 section 5.6.4) whose value,
/// with its escapes undone, is a token.
fn is_quoted_token(s: &str) -> bool {
    let Some(inner) = s.strip_prefix('"').and_then(|r| r.strip_suffix('"')) else {
        return false;
    };
    let (mut any, mut escaped) = (false, false);
    for b in inner.bytes() {
        if escaped {
            escaped = false;
        } else if b == b'\\' {
            escaped = true;
            continue;
        }
        if !is_tchar(b) {
            return false;
        }
        any = true;
    }
    any && !escaped
}

/// Whether `s` is a host with an optional port, as the `Host` field
/// holds it (RFC 9110 section 7.2, RFC 3986 section 3.2): a bracketed IP
/// literal or a non-empty registered name or IPv4 address, then `:` and
/// digits if there is a port.
fn is_authority(s: &str) -> bool {
    let (host_ok, port) = match s.strip_prefix('[') {
        Some(rest) => match rest.split_once(']') {
            Some((literal, after)) => (
                fictionet::stdlib::codec::ascii::is_uri_ip_literal(literal),
                after,
            ),
            None => return false,
        },
        None => {
            let (host, port) = s.split_at(s.find(':').unwrap_or(s.len()));
            (!host.is_empty() && is_reg_name(host), port)
        }
    };
    host_ok
        && (port.is_empty()
            || port
                .strip_prefix(':')
                .is_some_and(|p| p.bytes().all(|b| b.is_ascii_digit())))
}

/// Whether `s` is an RFC 3986 registered name: unreserved characters,
/// sub-delimiters and `%` with two hex digits.
fn is_reg_name(s: &str) -> bool {
    fictionet::stdlib::codec::ascii::is_uri_component(s.as_bytes(), b"")
}

/// Whether `s` is an HTTP token: one or more of the characters RFC 9110
/// allows in names.
fn is_token(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(is_tchar)
}

/// SHA-1 (FIPS 180-4), with fixed storage across input slices. It is broken
/// for signatures, but the handshake only uses it to show the server read the key.
fn sha1(parts: &[&[u8]]) -> [u8; 20] {
    let mut h: [u32; 5] = [
        0x6745_2301,
        0xefcd_ab89,
        0x98ba_dcfe,
        0x1032_5476,
        0xc3d2_e1f0,
    ];
    let mut tail = [0u8; 128];
    let mut used = 0usize;
    let mut bits = 0u64;
    for part in parts {
        // SHA-1 records the length modulo 2^64 bits.
        bits = bits.wrapping_add((part.len() as u64).wrapping_mul(8));
        for &byte in *part {
            tail[used] = byte;
            used += 1; // Reset at the fixed block size.
            if used == 64 {
                sha1_block(&mut h, &tail[..64]);
                used = 0;
            }
        }
    }
    tail[used..].fill(0);
    tail[used] = 0x80;
    let n = if used < 56 { 64 } else { 128 };
    tail[n - 8..n].copy_from_slice(&bits.to_be_bytes());
    for block in tail[..n].as_chunks::<64>().0 {
        sha1_block(&mut h, block);
    }
    let mut out = [0u8; 20];
    for (o, word) in out.as_chunks_mut::<4>().0.iter_mut().zip(h) {
        o.copy_from_slice(&word.to_be_bytes());
    }
    out
}

fn sha1_block(h: &mut [u32; 5], block: &[u8]) {
    let mut w = [0u32; 80];
    for (wi, b) in w.iter_mut().zip(block.as_chunks::<4>().0) {
        *wi = u32::from_be_bytes([b[0], b[1], b[2], b[3]]);
    }
    for i in 16..80 {
        w[i] = (w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16]).rotate_left(1);
    }
    let [mut a, mut b, mut c, mut d, mut e] = *h;
    for (i, wi) in w.iter().enumerate() {
        let (f, k) = match i {
            0..=19 => ((b & c) | (!b & d), 0x5a82_7999),
            20..=39 => (b ^ c ^ d, 0x6ed9_eba1),
            40..=59 => ((b & c) | (b & d) | (c & d), 0x8f1b_bcdc),
            _ => (b ^ c ^ d, 0xca62_c1d6),
        };
        let t = a
            .rotate_left(5)
            .wrapping_add(f)
            .wrapping_add(e)
            .wrapping_add(k)
            .wrapping_add(*wi);
        e = d;
        d = c;
        c = b.rotate_left(30);
        b = a;
        a = t;
    }
    for (x, y) in h.iter_mut().zip([a, b, c, d, e]) {
        *x = x.wrapping_add(y);
    }
}

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::*;
    use fictionet::stdlib::codec::{Decode, Stream};
    use fictionet::stdlib::test_support::{assert_write, chunks, decode_all, decode_chunks};

    /// Checks decoding with at most twice the decoder capacity allocated.
    pub fn bounded<D: Decode>(make: impl Fn() -> D, bytes: &[u8])
    where
        D::Item: PartialEq + core::fmt::Debug,
        D::Error: Clone + PartialEq + core::fmt::Debug,
    {
        let limit = make().capacity().checked_mul(2).unwrap();
        assert_eq!(
            decode_chunks(
                &mut Stream::new(make()),
                chunks(bytes, &[1, 7, 64]),
                |s| assert!(s.allocated() <= limit)
            ),
            decode_all(make, bytes)
        );
    }

    fn check_clone(mut decoder: Messages, data: &[u8]) {
        let middle = data.len() / 2;
        let mut at = 0;
        loop {
            match decoder.decode(&data[at..middle], false) {
                Ok(Step::Item(_, used) | Step::Skip(used)) => at += used,
                Ok(Step::Need | Step::End) => break,
                Err(_) => return,
            }
        }
        let mut cloned = decoder.clone();
        loop {
            let step = decoder.decode(&data[at..], true);
            assert_eq!(cloned.decode(&data[at..], true), step);
            assert_eq!(cloned.held(), decoder.held());
            match step {
                Ok(Step::Item(_, used) | Step::Skip(used)) => at += used,
                _ => break,
            }
        }
    }

    /// Checks frame and close wire contracts, header lengths, and message
    /// round trips. For both receivers, checks allocation and held limits,
    /// mid-decode clones, and single-frame and fragmented message round trips
    /// with `limit`. Also checks frame rewriting at the default limit.
    ///
    /// Called by `random_buffers_never_panic` with random bytes and generated
    /// and mutated messages at default and small limits, and by
    /// `fuzz/fuzz_targets/websocket.rs` with fuzzer bytes and byte-derived
    /// limits. `fragment` must be nonzero. Each caller owns its input
    /// generator. Handshake checks remain in `random_headers_never_panic` and
    /// the fuzz target.
    pub fn check_buffer(data: &[u8], limit: usize, fragment: usize) {
        if let Ok(value) = Frame::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = Close::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(close) = Close::parse(data) {
            assert_eq!(close.to_bytes().unwrap(), data);
        }
        for receiver in [Side::Server, Side::Client] {
            let frames = || Frames::for_receiver(receiver).with_limit(limit);
            let messages = || Messages::for_receiver(receiver).with_limit(limit);
            bounded(frames, data);
            bounded(messages, data);
            assert_eq!(
                decode_chunks(
                    &mut Stream::new(messages()),
                    chunks(data, &[1, 7, 64]),
                    |s| assert!(s.held() <= limit)
                ),
                decode_all(messages, data)
            );
            check_clone(messages(), data);
            let mask = if receiver == Side::Server {
                Some([1, 2, 3, 4])
            } else {
                None
            };
            for message in decode_all(messages, data).0 {
                let frame = message.to_frame(mask).unwrap();
                let _ = assert_write(&frame);
                assert_eq!(
                    decode_all(messages, &frame.to_bytes().unwrap()),
                    (vec![message.clone()], None)
                );
                let frames = match receiver {
                    Side::Server => {
                        let mut key = 0u8;
                        message.to_masked_frames(fragment, || {
                            key = key.wrapping_add(1);
                            [key; 4]
                        })
                    }
                    Side::Client => message.to_frames(fragment, None),
                }
                .unwrap();
                let mut bytes = Vec::new();
                for frame in frames {
                    frame.write(&mut bytes).unwrap();
                }
                assert_eq!(decode_all(messages, &bytes), (vec![message], None));
            }
            let mut written = Vec::new();
            for frame in decode_all(|| Frames::for_receiver(receiver), data).0 {
                let _ = assert_write(&frame);
                frame.write(&mut written).unwrap();
            }
            assert!(data.starts_with(&written));
        }
        let payload: Vec<_> = data.iter().take(4096).copied().collect();
        for opcode in [
            Opcode::Text,
            Opcode::Binary,
            Opcode::Continuation,
            Opcode::Close,
            Opcode::Ping,
            Opcode::Pong,
        ] {
            let _ = assert_write(&Frame {
                fin: data.first().is_some_and(|b| b & 1 != 0),
                opcode,
                mask: data
                    .first()
                    .is_some_and(|b| b & 2 != 0)
                    .then_some([1, 2, 3, 4]),
                payload: payload.clone(),
            });
        }
        let code = u16::from_be_bytes([
            data.first().copied().unwrap_or(0),
            data.get(1).copied().unwrap_or(0),
        ]);
        let reason = String::from_utf8_lossy(&payload).into_owned();
        let close = Close {
            code,
            reason: reason.clone(),
        };
        let _ = assert_write(&close);
        for message in [
            Message::Ping(payload.clone()),
            Message::Pong(payload.clone()),
            Message::Binary(payload),
            Message::Text(reason),
            Message::Close(Some(close)),
            Message::Close(None),
        ] {
            if let Ok(frame) = message.to_frame(Some([7; 4])) {
                let _ = assert_write(&frame);
                assert_eq!(
                    decode_all(
                        || Messages::for_receiver(Side::Server),
                        &frame.to_bytes().unwrap()
                    ),
                    (vec![message], None)
                );
            }
        }
        if let Ok(Some(header)) = Header::parse(data) {
            assert!(header.header_len <= header.frame_len());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::harness::check_buffer;
    use super::*;
    use fictionet::stdlib::codec::{AssembleError, Decode, Fail, Lcg, Stream};
    use fictionet::stdlib::test_support::rounds;
    use fictionet::stdlib::test_support::{
        assert_write, chunks, decode_all, decode_chunks, mutate,
    };

    // RFC 6455 section 5.7.
    const HELLO: [u8; 7] = [0x81, 0x05, 0x48, 0x65, 0x6c, 0x6c, 0x6f];
    const HELLO_MASKED: [u8; 11] = [
        0x81, 0x85, 0x37, 0xfa, 0x21, 0x3d, 0x7f, 0x9f, 0x4d, 0x51, 0x58,
    ];
    const HEL: [u8; 5] = [0x01, 0x03, 0x48, 0x65, 0x6c];
    const LO: [u8; 4] = [0x80, 0x02, 0x6c, 0x6f];
    const PING: [u8; 7] = [0x89, 0x05, 0x48, 0x65, 0x6c, 0x6c, 0x6f];
    const PONG_MASKED: [u8; 11] = [
        0x8a, 0x85, 0x37, 0xfa, 0x21, 0x3d, 0x7f, 0x9f, 0x4d, 0x51, 0x58,
    ];

    fn rfc_request() -> Vec<(&'static str, &'static str)> {
        vec![
            ("Host", "server.example.com"),
            ("Upgrade", "websocket"),
            ("Connection", "Upgrade"),
            ("Sec-WebSocket-Key", "dGhlIHNhbXBsZSBub25jZQ=="),
            ("Origin", "http://example.com"),
            ("Sec-WebSocket-Protocol", "chat, superchat"),
            ("Sec-WebSocket-Version", "13"),
        ]
    }

    fn without(name: &str) -> Vec<(&'static str, &'static str)> {
        rfc_request()
            .into_iter()
            .filter(|(n, _)| *n != name)
            .collect()
    }

    fn with<'a>(name: &'static str, value: &'a str) -> Vec<(&'a str, &'a str)> {
        let mut h = without(name);
        h.push((name, value));
        h
    }

    /// Pushes a fixture that fits in the stream's buffer.
    fn push(d: &mut Stream<Messages>, b: &[u8]) {
        assert_eq!(d.push(b), b.len());
    }

    fn hex(b: &[u8]) -> String {
        b.iter().map(|x| format!("{x:02x}")).collect()
    }

    fn decode(receiver: Side, bytes: &[u8]) -> (Vec<Message>, Option<Fail<AssembleError<Error>>>) {
        decode_all(|| Messages::for_receiver(receiver), bytes)
    }

    fn failure(error: Error) -> Option<Fail<AssembleError<Error>>> {
        Some(Fail::Protocol(AssembleError::Inner(error)))
    }

    #[test]
    fn sha1_vectors() {
        assert_eq!(
            hex(&sha1(&[b""])),
            "da39a3ee5e6b4b0d3255bfef95601890afd80709"
        );
        assert_eq!(
            hex(&sha1(&[b"abc"])),
            "a9993e364706816aba3e25717850c26c9cd0d89d"
        );
        assert_eq!(sha1(&[b"a", b"", b"bc"]), sha1(&[b"abc"]));
        for cut in [0, 1, 55, 56, 63, 64, 65, 127, 128, 129] {
            let data = [b'a'; 129];
            assert_eq!(sha1(&[&data[..cut], &data[cut..]]), sha1(&[&data]));
        }
        fictionet::assert_cases!(|input| hex(&sha1(&[input]));
            long_vector: b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" =>
                "84983e441c3bd26ebaae4aa1f95129e5e54670f1",
            million_bytes: &[b'a'; 1_000_000] => "34aa973cd4c4daa4f61eeb2bdbad27316534016f",
            // Lengths around the padding boundary.
            before_padding_boundary: &[b'a'; 55] => "c1c8bbdc22796e28c0e15163d20899b65621d65a",
            padding_boundary: &[b'a'; 56] => "c2db330f6083854c99d4b5bfb6e8f29f201be699",
            full_block: &[b'a'; 64] => "0098ba824b5c16427bd7a1122a5a442a25ec644d",
        );
    }

    #[test]
    fn base64_vectors() {
        // RFC 4648 section 10.
        let cases = [
            ("", ""),
            ("f", "Zg=="),
            ("fo", "Zm8="),
            ("foo", "Zm9v"),
            ("foob", "Zm9vYg=="),
            ("fooba", "Zm9vYmE="),
            ("foobar", "Zm9vYmFy"),
        ];
        for (plain, coded) in cases {
            assert_eq!(base64_encode(plain.as_bytes()), coded);
            assert_eq!(
                base64::decode((coded).as_bytes(), Padding::Canonical).as_deref(),
                Some(plain.as_bytes())
            );
        }
        assert_eq!(base64_encode(&[0xfb, 0xff]), "+/8=");
        for bad in [
            "Zg", "Zg=", "Zh==", "Zm9=", "Zg==Zg==", "Z===", "====", "Zm9v\n", "Zm 9", "A=B=",
        ] {
            assert_eq!(
                base64::decode((bad).as_bytes(), Padding::Canonical),
                None,
                "{bad}"
            );
        }
    }

    #[test]
    fn accept_key_example() {
        // RFC 6455 section 1.3.
        assert_eq!(
            accept_key("dGhlIHNhbXBsZSBub25jZQ=="),
            "s3pPLMBiTxaQ9kYGzzhZRbK+xOo="
        );
        // Section 4.2.1's key.
        assert_eq!(
            key_from_bytes(*b"the sample nonce"),
            "dGhlIHNhbXBsZSBub25jZQ=="
        );
    }

    #[test]
    fn handshake_request_example() {
        let u = check_request(&rfc_request()).unwrap();
        assert_eq!(u.key, "dGhlIHNhbXBsZSBub25jZQ==");
        assert_eq!(u.accept, "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=");
        assert_eq!(u.protocols, ["chat", "superchat"]);
        assert!(u.extensions.is_empty());
        assert_eq!(u.origin.as_deref(), Some("http://example.com"));
        let reply = u.response_headers(Some("chat")).unwrap();
        assert_eq!(
            check_response(&reply, &u.key, &["chat", "superchat"]),
            Ok(Some("chat".to_string()))
        );
        assert_eq!(u.response_headers(Some("other")), Err(Error::Unwritable));
        let reply = u.response_headers(None).unwrap();
        assert_eq!(check_response(&reply, &u.key, &["chat"]), Ok(None));
    }

    #[test]
    fn handshake_is_lenient_where_http_is() {
        let h = vec![
            ("host", "x"),
            ("UPGRADE", "  WebSocket "),
            ("connection", "keep-alive, upgrade"),
            ("sec-websocket-key", " dGhlIHNhbXBsZSBub25jZQ== "),
            ("Sec-WebSocket-Version", "13"),
            ("Sec-WebSocket-Protocol", "a,, b"),
            ("Sec-WebSocket-Protocol", "c"),
            (
                "Sec-WebSocket-Extensions",
                "permessage-deflate; client_max_window_bits, x-foo; q=\"a\\b\"",
            ),
        ];
        let u = check_request(&h).unwrap();
        assert_eq!(u.accept, "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=");
        assert_eq!(u.protocols, ["a", "b", "c"]);
        assert_eq!(u.extensions, ["permessage-deflate", "x-foo"]);
        assert_eq!(u.origin, None);
    }

    #[test]
    fn handshake_request_errors() {
        fictionet::assert_cases!(|request| check_request(request);
            missing_host: &without("Host") => Err(Error::MissingHost),
            missing_upgrade: &without("Upgrade") => Err(Error::Upgrade),
            wrong_upgrade: &with("Upgrade", "h2c") => Err(Error::Upgrade),
            missing_connection: &without("Connection") => Err(Error::Connection),
            wrong_connection: &with("Connection", "keep-alive") => Err(Error::Connection),
            missing_version: &without("Sec-WebSocket-Version") => Err(Error::MissingVersion),
            wrong_version: &with("Sec-WebSocket-Version", "8") => Err(Error::Version),
            missing_key: &without("Sec-WebSocket-Key") => Err(Error::Key),
            invalid_base64: &with("Sec-WebSocket-Key", "not base64!") => Err(Error::Key),
            // Fifteen bytes, then seventeen.
            short_key: &with("Sec-WebSocket-Key", "AAAAAAAAAAAAAAAAAAAA") => Err(Error::Key),
            long_key: &with("Sec-WebSocket-Key", "AAAAAAAAAAAAAAAAAAAAAAA=") => Err(Error::Key),
        );
        let mut twice = rfc_request();
        twice.push(("Sec-WebSocket-Key", "dGhlIHNhbXBsZSBub25jZQ=="));
        assert_eq!(check_request(&twice), Err(Error::Key));
        assert_eq!(
            check_request(&with("Sec-WebSocket-Protocol", "a b")),
            Err(Error::Protocol)
        );
        let many = vec!["p"; MAX_PROTOCOLS + 1].join(",");
        let mut h: Vec<(&str, &str)> = without("Sec-WebSocket-Protocol");
        h.push(("Sec-WebSocket-Protocol", &many));
        assert_eq!(check_request(&h), Err(Error::Protocol));
        assert_eq!(
            check_request(&with("Sec-WebSocket-Extensions", "a/b")),
            Err(Error::Extension)
        );
        assert_eq!(
            check_request(&with("Sec-WebSocket-Extensions", "; x=1")),
            Err(Error::Extension)
        );
        let many = vec!["e"; MAX_EXTENSIONS + 1].join(",");
        let mut h: Vec<(&str, &str)> = rfc_request();
        h.push(("Sec-WebSocket-Extensions", &many));
        assert_eq!(check_request(&h), Err(Error::Extension));
        let mut h = rfc_request();
        h.extend(std::iter::repeat_n(("X", "y"), MAX_HEADERS));
        assert_eq!(check_request(&h), Err(Error::TooManyHeaders));
        assert_eq!(check_response(&h, "k", &[]), Err(Error::TooManyHeaders));
    }

    #[test]
    fn subprotocols_offered_must_be_unique() {
        // Section 4.1: the protocol names a client offers "MUST all be
        // unique strings".
        assert_eq!(
            check_request(&with("Sec-WebSocket-Protocol", "chat, chat")),
            Err(Error::Protocol)
        );
        let mut h = rfc_request();
        h.push(("Sec-WebSocket-Protocol", "chat"));
        assert_eq!(check_request(&h), Err(Error::Protocol));
        // Names differing in case are different strings.
        assert!(check_request(&with("Sec-WebSocket-Protocol", "chat, Chat")).is_ok());
        assert_eq!(
            request_headers("example.com", [1; KEY_LEN], &["a", "b", "a"]),
            Err(Error::Unwritable)
        );
    }

    #[test]
    fn response_upgrade_must_be_websocket_alone() {
        // Section 4.1: the client fails the connection if the response's
        // Upgrade field holds a value other than "websocket".
        let key = "dGhlIHNhbXBsZSBub25jZQ==";
        for upgrade in ["websocket, h2c", "h2c, websocket", "websocket, websocket"] {
            let h = [
                ("Upgrade", upgrade),
                ("Connection", "Upgrade"),
                ("Sec-WebSocket-Accept", "s3pPLMBiTxaQ9kYGzzhZRbK+xOo="),
            ];
            assert_eq!(
                check_response(&h, key, &[]),
                Err(Error::Upgrade),
                "{upgrade}"
            );
        }
        let h = [
            ("Upgrade", " WebSocket"),
            ("Connection", "upgrade"),
            ("Sec-WebSocket-Accept", "s3pPLMBiTxaQ9kYGzzhZRbK+xOo="),
        ];
        assert_eq!(check_response(&h, key, &[]), Ok(None));
        // A request may still list other protocols beside websocket.
        assert!(check_request(&with("Upgrade", "h2c, websocket")).is_ok());
    }

    #[test]
    fn host_must_be_present_once_and_not_empty() {
        // Section 4.1: the Host field's value holds the host, and HTTP
        // allows one Host field per request.
        assert_eq!(check_request(&with("Host", "")), Err(Error::MissingHost));
        assert_eq!(check_request(&with("Host", "   ")), Err(Error::MissingHost));
        let mut h = rfc_request();
        h.push(("Host", "other.example.com"));
        assert_eq!(check_request(&h), Err(Error::MissingHost));
    }

    #[test]
    fn field_names_are_not_trimmed() {
        // HTTP allows no whitespace in or around a field name, so "Host "
        // is not the Host field.
        let mut h = without("Host");
        h.push(("Host ", "server.example.com"));
        assert_eq!(check_request(&h), Err(Error::MissingHost));
        let mut h = without("Sec-WebSocket-Key");
        h.push((" Sec-WebSocket-Key", "dGhlIHNhbXBsZSBub25jZQ=="));
        assert_eq!(check_request(&h), Err(Error::Key));
    }

    #[test]
    fn handshake_response_errors() {
        let key = "dGhlIHNhbXBsZSBub25jZQ==";
        let good = [
            ("Upgrade", "websocket"),
            ("Connection", "Upgrade"),
            ("Sec-WebSocket-Accept", "s3pPLMBiTxaQ9kYGzzhZRbK+xOo="),
        ];
        assert_eq!(check_response(&good, key, &[]), Ok(None));
        assert_eq!(
            check_response(&good, "AAAAAAAAAAAAAAAAAAAAAA==", &[]),
            Err(Error::Accept)
        );
        assert_eq!(check_response(&good[..2], key, &[]), Err(Error::Accept));
        assert_eq!(check_response(&good[1..], key, &[]), Err(Error::Upgrade));
        assert_eq!(
            check_response(&[good[0], good[2]], key, &[]),
            Err(Error::Connection)
        );
        let mut h = good.to_vec();
        h.push(("Sec-WebSocket-Extensions", "permessage-deflate"));
        assert_eq!(check_response(&h, key, &[]), Err(Error::Extension));
        let mut h = good.to_vec();
        h.push(("Sec-WebSocket-Protocol", "chat"));
        assert_eq!(
            check_response(&h, key, &["superchat"]),
            Err(Error::Protocol)
        );
        assert_eq!(
            check_response(&h, key, &["chat"]),
            Ok(Some("chat".to_string()))
        );
        h.push(("Sec-WebSocket-Protocol", "chat"));
        assert_eq!(check_response(&h, key, &["chat"]), Err(Error::Protocol));
    }

    #[test]
    fn request_headers_round_trip() {
        // A host the request could not carry is refused, not cleaned up.
        for bad in ["example.com\r\nX-Evil: 1", "", " example.com", "a/b"] {
            assert_eq!(
                request_headers(bad, [0; KEY_LEN], &[]),
                Err(Error::Unwritable),
                "{bad:?}"
            );
        }
        assert_eq!(
            request_headers(
                "example.com:8080",
                [0; KEY_LEN],
                &["chat", "bad token", "v2"]
            ),
            Err(Error::Unwritable)
        );
        let h = request_headers("example.com:8080", *b"the sample nonce", &["chat", "v2"]).unwrap();
        assert_eq!(h[0].1, "example.com:8080");
        let u = check_request(&h).unwrap();
        assert_eq!(u.key, "dGhlIHNhbXBsZSBub25jZQ==");
        assert_eq!(u.protocols, ["chat", "v2"]);
        let reply = u.response_headers(Some("v2")).unwrap();
        assert_eq!(
            check_response(&reply, &u.key, &["chat", "v2"]),
            Ok(Some("v2".to_string()))
        );
        let h = request_headers("[::1]:80", [0; KEY_LEN], &[]).unwrap();
        assert!(check_request(&h).unwrap().protocols.is_empty());
    }

    #[test]
    fn rfc_frame_examples() {
        let f = Frame::parse(&HELLO).unwrap();
        assert_eq!(f, Frame::new(Opcode::Text, b"Hello".to_vec()));
        assert_eq!(f.to_bytes().unwrap(), HELLO);
        let f = Frame::parse(&HELLO_MASKED).unwrap();
        assert_eq!(f.payload, b"Hello");
        assert_eq!(f.mask, Some([0x37, 0xfa, 0x21, 0x3d]));
        assert_eq!(f.to_bytes().unwrap(), HELLO_MASKED);
        let f = Frame::parse(&HEL).unwrap();
        assert_eq!(
            (f.fin, f.opcode, &f.payload[..]),
            (false, Opcode::Text, &b"Hel"[..])
        );
        let f = Frame::parse(&LO).unwrap();
        assert_eq!(
            (f.fin, f.opcode, &f.payload[..]),
            (true, Opcode::Continuation, &b"lo"[..])
        );
        let f = Frame::parse(&PING).unwrap();
        assert_eq!(f, Frame::new(Opcode::Ping, b"Hello".to_vec()));
        let f = Frame::parse(&PONG_MASKED).unwrap();
        assert_eq!((f.opcode, &f.payload[..]), (Opcode::Pong, &b"Hello"[..]));
        // 256 bytes of binary data: the 16-bit form.
        let f = Frame::new(Opcode::Binary, vec![7; 256]);
        let bytes = f.to_bytes().unwrap();
        assert_eq!(bytes[..4], [0x82, 0x7e, 0x01, 0x00]);
        assert_eq!(bytes.len(), 260);
        assert_eq!(Frame::parse(&bytes).unwrap(), f);
        // 64 KiB: the 64-bit form.
        let f = Frame::new(Opcode::Binary, vec![7; 65536]);
        let bytes = f.to_bytes().unwrap();
        assert_eq!(bytes[..10], [0x82, 0x7f, 0, 0, 0, 0, 0, 1, 0, 0]);
        assert_eq!(Frame::parse(&bytes).unwrap(), f);
    }

    #[test]
    fn length_forms_are_minimal() {
        for (n, header) in [(0, 2), (125, 2), (126, 4), (65535, 4), (65536, 10)] {
            for mask in [None, Some([1, 2, 3, 4])] {
                let f = Frame {
                    fin: true,
                    opcode: Opcode::Binary,
                    mask,
                    payload: vec![0xa5; n],
                };
                let bytes = f.to_bytes().unwrap();
                let extra = if mask.is_some() { 4 } else { 0 };
                assert_eq!(bytes.len(), header + extra + n);
                let h = Header::parse(&bytes).unwrap().unwrap();
                assert_eq!(
                    (h.len, h.header_len, h.frame_len()),
                    (n, header + extra, bytes.len())
                );
                assert_eq!(Frame::parse(&bytes).unwrap(), f);
            }
        }
        fictionet::assert_cases!(|input| Header::parse(input);
            short_extended_length: &[0x82, 126, 0, 125] => Err(Error::NonMinimalLength),
            zero_extended_length: &[0x82, 126, 0, 0] => Err(Error::NonMinimalLength),
            short_wide_length: &[0x82, 127, 0, 0, 0, 0, 0, 0, 0xff, 0xff] =>
                Err(Error::NonMinimalLength),
            high_bit: &[0x82, 127, 0x80, 0, 0, 0, 0, 0, 0, 0] => Err(Error::LengthHighBit),
            excessive_payload: &[0x82, 127, 0, 0, 0, 0, 1, 0, 0, 1] =>
                Err(Error::PayloadTooLarge((1 << 24) + 1)),
        );
        assert!(
            Header::parse(&[0x82, 127, 0, 0, 0, 0, 1, 0, 0, 0])
                .unwrap()
                .is_some()
        );
    }

    #[test]
    fn frame_errors() {
        assert_eq!(Header::parse(&[0xc1]), Err(Error::ReservedBits(4)));
        assert_eq!(Header::parse(&[0x91]), Err(Error::ReservedBits(1)));
        for op in [3, 4, 5, 6, 7, 0xb, 0xc, 0xd, 0xe, 0xf] {
            assert_eq!(Header::parse(&[0x80 | op]), Err(Error::ReservedOpcode(op)));
            assert_eq!(Opcode::from_u8(op), None);
        }
        assert_eq!(Header::parse(&[0x09]), Err(Error::FragmentedControl));
        assert_eq!(Header::parse(&[0x88, 126]), Err(Error::ControlTooLong));
        assert_eq!(Header::parse(&[0x8a, 0xff]), Err(Error::ControlTooLong));
        assert!(Header::parse(&[0x89, 125]).unwrap().is_some());
        for e in [
            Error::ReservedBits(1),
            Error::ReservedOpcode(3),
            Error::FragmentedControl,
            Error::ControlTooLong,
            Error::NonMinimalLength,
            Error::LengthHighBit,
            Error::PayloadTooLarge(1),
        ] {
            assert!(!e.to_string().is_empty());
        }
        for op in 0..16u8 {
            if let Some(o) = Opcode::from_u8(op) {
                assert_eq!(o.to_u8(), op);
            }
        }
    }

    #[test]
    fn truncated_frames_wait_for_more() {
        let long = Frame {
            fin: true,
            opcode: Opcode::Binary,
            mask: Some([9, 8, 7, 6]),
            payload: vec![1; 300],
        }
        .to_bytes()
        .unwrap();
        let longer = Frame::new(Opcode::Binary, vec![2; 70000])
            .to_bytes()
            .unwrap();
        let close = Message::Close(Some(Close {
            code: 1001,
            reason: "bye".into(),
        }))
        .to_frame(Some([1, 2, 3, 4]))
        .unwrap()
        .to_bytes()
        .unwrap();
        for valid in [
            &HELLO[..],
            &HELLO_MASKED,
            &HEL,
            &LO,
            &PING,
            &PONG_MASKED,
            &long,
            &close,
        ] {
            for n in 0..valid.len() {
                assert_eq!(
                    Frame::parse(&valid[..n]),
                    Err(Error::Truncated),
                    "{n} bytes of {valid:?}"
                );
            }
        }
        for n in (0..longer.len()).step_by(997).chain([longer.len() - 1]) {
            assert_eq!(Frame::parse(&longer[..n]), Err(Error::Truncated));
        }
        // The decoder too, for a masked stream.
        let stream: Vec<u8> = [&HELLO_MASKED[..], &long, &close].concat();
        for n in 0..stream.len() {
            let mut d = Stream::new(Messages::for_receiver(Side::Server));
            push(&mut d, &stream[..n]);
            while let Some(m) = d.next() {
                assert!(m.is_ok(), "{n} bytes");
            }
        }
    }

    #[test]
    fn decoder_joins_fragments_around_control_frames() {
        // Client side: section 5.7's fragmented "Hello" with a ping between.
        let stream: Vec<u8> = [&HEL[..], &PING, &LO, &HELLO].concat();
        let want = vec![
            Message::Ping(b"Hello".to_vec()),
            Message::Text("Hello".into()),
            Message::Text("Hello".into()),
        ];
        assert_eq!(decode(Side::Client, &stream), (want.clone(), None));
        assert_eq!(
            decode_chunks(
                &mut Stream::new(Messages::for_receiver(Side::Client)),
                chunks(&stream, &[1, 7, 64]),
                |s| assert!(s.allocated() <= 2 * (MAX_HEADER_LEN + MAX_PAYLOAD))
            ),
            decode_all(|| Messages::for_receiver(Side::Client), &stream)
        );
        // Server side.
        let stream: Vec<u8> = [&HELLO_MASKED[..], &PONG_MASKED].concat();
        let (got, err) = decode(Side::Server, &stream);
        assert_eq!(
            got,
            [
                Message::Text("Hello".into()),
                Message::Pong(b"Hello".to_vec())
            ]
        );
        assert_eq!(err, None);
        // Empty frames and messages.
        let stream = [0x02, 0x00, 0x00, 0x00, 0x80, 0x00, 0x81, 0x00];
        let (got, _) = decode(Side::Client, &stream);
        assert_eq!(got, [Message::Binary(vec![]), Message::Text(String::new())]);
    }

    #[test]
    fn utf8_is_checked_across_fragments() {
        // "é" is c3 a9, split between two frames.
        let stream = [0x01, 0x01, 0xc3, 0x80, 0x01, 0xa9];
        assert_eq!(
            decode(Side::Client, &stream),
            (vec![Message::Text("é".into())], None)
        );
        // Bad text in one frame.
        assert_eq!(
            decode(Side::Client, &[0x81, 0x02, 0xc3, 0x28]).1,
            failure(Error::InvalidUtf8)
        );
        // A bad byte fails at once, before the last frame.
        let mut d = Stream::new(Messages::for_receiver(Side::Client));
        push(&mut d, &[0x01, 0x02, 0x61, 0xff]);
        assert_eq!(
            d.next(),
            Some(Err(Fail::Protocol(AssembleError::Inner(
                Error::InvalidUtf8
            ))))
        );
        // A character cut off at the end of the message.
        assert_eq!(
            decode(Side::Client, &[0x01, 0x01, 0x61, 0x80, 0x01, 0xc3]).1,
            failure(Error::InvalidUtf8)
        );
        // Binary messages are not checked.
        assert_eq!(
            decode(Side::Client, &[0x82, 0x01, 0xff]).0,
            [Message::Binary(vec![0xff])]
        );
        // Surrogates encoded in UTF-8 are invalid.
        assert_eq!(
            decode(Side::Client, &[0x81, 0x03, 0xed, 0xa0, 0x80]).1,
            failure(Error::InvalidUtf8)
        );
    }

    #[test]
    fn decoder_errors() {
        fictionet::assert_cases!(|side, input| decode(side, input).1;
            (Side::Server, &HELLO) => failure(Error::Unmasked),
            (Side::Client, &HELLO_MASKED) => failure(Error::Masked),
            (Side::Client, &LO) => failure(Error::UnexpectedContinuation),
            (Side::Client, &[&HEL[..], &HELLO].concat()) => failure(Error::ExpectedContinuation),
            (Side::Client, &[0xc1, 0]) => failure(Error::ReservedBits(4)),
            (Side::Client, &[0x88, 0x01, 0x03]) => failure(Error::CloseShort),
            (Side::Client, &[0x88, 0x02, 0x03, 0xed]) => failure(Error::CloseCode(1005)),
            (Side::Client, &[0x88, 0x03, 0x03, 0xe8, 0xff]) => failure(Error::CloseUtf8),
        );
        // A broken stream reports its error once and keeps unread bytes for handoff.
        let mut d = Stream::new(Messages::for_receiver(Side::Server));
        push(&mut d, &HELLO);
        assert_eq!(
            d.next(),
            Some(Err(Fail::Protocol(AssembleError::Inner(Error::Unmasked))))
        );
        push(&mut d, &HELLO_MASKED);
        assert_eq!(d.next(), None);
        assert_eq!(d.failed(), failure(Error::Unmasked).as_ref());
        assert_eq!(d.unread(), HELLO);
        // Close codes for each error.
        assert_eq!(Error::InvalidUtf8.close_code(), 1007);
        assert_eq!(Error::CloseUtf8.close_code(), 1007);
        assert_eq!(Error::TooBig.close_code(), 1009);
        assert_eq!(Error::PayloadTooLarge(1 << 30).close_code(), 1009);
        for e in [
            Error::Unmasked,
            Error::Masked,
            Error::UnexpectedContinuation,
            Error::ExpectedContinuation,
            Error::NonMinimalLength,
            Error::CloseShort,
        ] {
            assert_eq!(e.close_code(), 1002);
            assert!(!e.to_string().is_empty());
        }
    }

    #[test]
    fn decoder_bounds_message_size() {
        // A frame over the limit is refused from its header alone.
        let mut d = Stream::new(Messages::for_receiver(Side::Client).with_limit(10));
        push(&mut d, &[0x82, 11]);
        assert_eq!(
            d.next(),
            Some(Err(Fail::Protocol(AssembleError::Inner(Error::TooBig))))
        );
        // Fragments that add up to more than the limit.
        let mut d = Stream::new(Messages::for_receiver(Side::Client).with_limit(10));
        push(&mut d, &[0x02, 6, 0, 0, 0, 0, 0, 0]);
        assert_eq!(d.next(), None);
        push(&mut d, &[0x80, 5]);
        assert_eq!(
            d.next(),
            Some(Err(Fail::Protocol(AssembleError::Inner(Error::TooBig))))
        );
        // Exactly the limit is fine, and control frames do not count.
        let mut d = Stream::new(Messages::for_receiver(Side::Client).with_limit(3));
        push(&mut d, &[0x02, 2, 1, 2, 0x89, 5, 1, 2, 3, 4, 5, 0x80, 1, 3]);
        assert_eq!(d.next(), Some(Ok(Message::Ping(vec![1, 2, 3, 4, 5]))));
        assert_eq!(d.next(), Some(Ok(Message::Binary(vec![1, 2, 3]))));
        // The limit is clamped.
        assert_eq!(
            Messages::for_receiver(Side::Client)
                .with_limit(usize::MAX)
                .limit(),
            MAX_MESSAGE
        );
    }

    #[test]
    fn decoder_reads_many_frames_from_one_push() {
        for size in [rounds(524288), 4 * (rounds(524288))] {
            let n = size;
            let stream: Vec<u8> = [0x8a, 0x00].repeat(n);
            let mut d = Stream::new(Messages::for_receiver(Side::Client));
            push(&mut d, &stream);
            let mut count = 0;
            while let Some(m) = d.next() {
                assert_eq!(m, Ok(Message::Pong(vec![])));
                count += 1;
            }
            assert_eq!(count, n);
            assert_eq!(d.buffered(), 0);
            // Pushing after some frames are taken out keeps the order.
            let mut d = Stream::new(Messages::for_receiver(Side::Client));
            push(&mut d, &[&PING[..], &HEL, &PING].concat());
            assert_eq!(d.next(), Some(Ok(Message::Ping(b"Hello".to_vec()))));
            assert_eq!(d.buffered(), HEL.len() + PING.len());
            push(&mut d, &LO[..1]);
            assert_eq!(d.next(), Some(Ok(Message::Ping(b"Hello".to_vec()))));
            assert_eq!(d.buffered(), 1);
            assert_eq!(d.next(), None);
            push(&mut d, &LO[1..]);
            assert_eq!(d.next(), Some(Ok(Message::Text("Hello".into()))));
            assert_eq!(d.buffered(), 0);
        }
    }

    #[test]
    fn receiver_determines_masking_direction() {
        for (receiver, accepted, rejected, error) in [
            (Side::Client, &HELLO[..], &HELLO_MASKED[..], Error::Masked),
            (Side::Server, &HELLO_MASKED[..], &HELLO[..], Error::Unmasked),
        ] {
            let mut frames = Frames::for_receiver(receiver);
            assert_eq!(frames.receiver(), receiver);
            assert_eq!(
                frames.decode(accepted, false),
                Ok(Step::Item(Frame::parse(accepted).unwrap(), accepted.len()))
            );
            assert_eq!(frames.decode(rejected, false), Err(error));

            let mut messages = Messages::for_receiver(receiver);
            assert_eq!(
                messages.decode(accepted, false),
                Ok(Step::Item(Message::Text("Hello".into()), accepted.len()))
            );
            assert_eq!(
                messages.decode(rejected, false),
                Err(AssembleError::Inner(error))
            );
        }
    }

    #[test]
    fn decoder_has_accessors_and_clones() {
        let frames = Frames::for_receiver(Side::Server).with_limit(100);
        assert_eq!((frames.receiver(), frames.limit()), (Side::Server, 100));
        let mut messages = Messages::for_receiver(Side::Client).with_limit(100);
        assert_eq!(
            messages.decode(&HEL, false),
            Ok(codec::Step::Skip(HEL.len()))
        );
        let mut copy = messages.clone();
        assert_eq!(messages.decode(&LO, false), copy.decode(&LO, false));
        assert_eq!(messages.limit(), 100);
        assert_eq!(messages.held(), 0);
    }

    /// A message in fragments grows its allocation by doubling, but never
    /// past the limit, and `held()` reports the allocation, not the bytes
    /// so far. Before, six bytes and then three at a limit of ten grew it
    /// to twelve while `held()` said nine.
    #[test]
    fn a_message_in_fragments_holds_no_more_than_its_limit() {
        let limit = 10;
        let mut messages = Messages::for_receiver(Side::Client).with_limit(limit);
        let frames: [&[u8]; 3] = [
            &[0x02, 6, 0, 0, 0, 0, 0, 0],
            &[0x00, 3, 0, 0, 0],
            &[0x80, 1, 0],
        ];
        for bytes in frames {
            let step = messages.decode(bytes, false);
            assert!(step.is_ok(), "{step:?}");
            let capacity = messages.partial.as_ref().map_or(0, |p| p.data.capacity());
            assert!(
                capacity <= limit,
                "{capacity} bytes allocated, past {limit}"
            );
            assert_eq!(messages.held(), capacity, "held() is the allocation");
        }
        // A fragment that would take the message past the limit is refused
        // from its header, before its payload is copied.
        let mut messages = Messages::for_receiver(Side::Client).with_limit(limit);
        assert!(messages.decode(&[0x02, 6, 0, 0, 0, 0, 0, 0], false).is_ok());
        assert_eq!(
            messages.decode(&[0x80, 5], false),
            Err(AssembleError::Inner(Error::TooBig))
        );
    }

    #[test]
    fn frame_len_of_a_hand_built_header_never_overflows() {
        // Header's fields are public, so a world can build one with any
        // length.
        let h = Header {
            fin: true,
            opcode: Opcode::Binary,
            mask: None,
            len: usize::MAX,
            header_len: 2,
        };
        assert_eq!(h.frame_len(), usize::MAX);
    }

    #[test]
    fn version_errors_tell_400_from_426() {
        // Section 4.2.2: a version the server does not speak gets 426 with
        // Sec-WebSocket-Version: 13. Section 4.2.1: a request without the
        // field, or with it twice, is malformed and gets 400.
        assert_eq!(
            check_request(&with("Sec-WebSocket-Version", "8")),
            Err(Error::Version)
        );
        assert_eq!(Error::Version.status_code(), 426);
        assert_eq!(
            check_request(&without("Sec-WebSocket-Version")),
            Err(Error::MissingVersion)
        );
        let mut twice = rfc_request();
        twice.push(("Sec-WebSocket-Version", "13"));
        assert_eq!(check_request(&twice), Err(Error::MissingVersion));
        for e in [
            Error::TooManyHeaders,
            Error::MissingHost,
            Error::Origin,
            Error::Upgrade,
            Error::Connection,
            Error::MissingVersion,
            Error::Key,
            Error::Protocol,
            Error::Extension,
        ] {
            assert_eq!(e.status_code(), 400, "{e:?}");
        }
    }

    #[test]
    fn decoder_stops_after_close() {
        let mut d = Stream::new(Messages::for_receiver(Side::Client));
        push(&mut d, &[0x88, 0x02, 0x03, 0xe8]);
        push(&mut d, &HELLO);
        assert_eq!(d.next(), Some(Ok(Message::Close(Some(Close::new(1000))))));
        assert_eq!(d.next(), None);
        assert!(d.is_done());
        push(&mut d, &HELLO);
        assert_eq!(d.next(), None);
        assert_eq!(d.unread(), HELLO);
        assert_eq!(
            decode(Side::Client, &[0x88, 0x00]).0,
            [Message::Close(None)]
        );
    }

    /// How a stream of frames ends, as RFC 6455 has it.
    #[derive(Debug, PartialEq)]
    enum Ending {
        /// A Close was delivered; nothing after it is read.
        Closed,
        /// The receiver must fail the connection.
        Failed,
        /// The bytes ended inside a fragmented message.
        Incomplete,
        /// The bytes ended between messages.
        Clean,
    }

    /// What a receiver makes of unmasked frames (opcode, FIN, payload),
    /// written from RFC 6455 rather than from this module: 5.2 (reserved
    /// opcodes), 5.4 (fragment order, control frames between fragments,
    /// the message is its fragments joined in order), 5.5 (control frames
    /// are final), 5.5.1 and 7.4 (a Close body is empty or a sendable code
    /// and a UTF-8 reason), 5.6 and 8.1 (text is UTF-8, and a prefix that
    /// no later bytes can make valid fails at once). Rust's validator
    /// defines UTF-8, as in the Kani text harness.
    fn rfc_receive(frames: &[(u8, bool, &[u8])]) -> (Vec<Message>, Ending) {
        let mut out = Vec::new();
        let mut message: Option<(bool, Vec<u8>)> = None;
        for &(op, fin, payload) in frames {
            if !matches!(op, 0 | 1 | 2 | 8 | 9 | 10) || op >= 8 && !fin {
                return (out, Ending::Failed);
            }
            match op {
                0 => match message.as_mut() {
                    Some((_, data)) => data.extend_from_slice(payload),
                    None => return (out, Ending::Failed),
                },
                1 | 2 if message.is_some() => return (out, Ending::Failed),
                1 | 2 => message = Some((op == 1, payload.to_vec())),
                8 => {
                    let close = match payload {
                        [] => None,
                        [hi, lo, reason @ ..] => {
                            let code = u16::from_be_bytes([*hi, *lo]);
                            let sendable = (1000..=1003).contains(&code)
                                || (1007..=1014).contains(&code)
                                || (3000..=4999).contains(&code);
                            match core::str::from_utf8(reason) {
                                Ok(reason) if sendable => Some(Close {
                                    code,
                                    reason: reason.to_string(),
                                }),
                                _ => return (out, Ending::Failed),
                            }
                        }
                        [_] => return (out, Ending::Failed),
                    };
                    out.push(Message::Close(close));
                    return (out, Ending::Closed);
                }
                9 => out.push(Message::Ping(payload.to_vec())),
                _ => out.push(Message::Pong(payload.to_vec())),
            }
            if op > 2 {
                continue;
            }
            let Some((text, data)) = message.take() else {
                unreachable!("a data frame leaves a message in progress");
            };
            if text {
                match core::str::from_utf8(&data) {
                    Ok(_) => {}
                    Err(e) if e.error_len().is_none() && !fin => {}
                    Err(_) => return (out, Ending::Failed),
                }
            }
            if !fin {
                message = Some((text, data));
            } else if text {
                out.push(Message::Text(String::from_utf8(data).unwrap()));
            } else {
                out.push(Message::Binary(data));
            }
        }
        let ending = if message.is_some() {
            Ending::Incomplete
        } else {
            Ending::Clean
        };
        (out, ending)
    }

    fn check_against_rfc(frames: &[(u8, bool, &[u8])]) {
        let mut wire = Vec::new();
        for &(op, fin, payload) in frames {
            wire.push(if fin { 0x80 } else { 0 } | op);
            wire.push(payload.len() as u8);
            wire.extend_from_slice(payload);
        }
        let (got, failure) = decode(Side::Client, &wire);
        let ending = match failure {
            None if matches!(got.last(), Some(Message::Close(_))) => Ending::Closed,
            None => Ending::Clean,
            Some(Fail::Protocol(AssembleError::Incomplete { .. })) => Ending::Incomplete,
            Some(Fail::Protocol(AssembleError::Inner(_))) => Ending::Failed,
            Some(other) => panic!("{frames:?}: unexpected failure {other:?}"),
        };
        assert_eq!((got, ending), rfc_receive(frames), "{frames:?}");
    }

    /// Every frame over all 16 opcodes, both FIN values and these payloads.
    fn every_frame<'a>(payloads: &[&'a [u8]]) -> Vec<(u8, bool, &'a [u8])> {
        let mut frames = Vec::new();
        for op in 0..16 {
            for fin in [false, true] {
                for &payload in payloads {
                    frames.push((op, fin, payload));
                }
            }
        }
        frames
    }

    #[test]
    fn decoder_follows_rfc_on_every_short_stream() {
        // Every stream of up to three frames, with payloads that are empty,
        // ASCII, the two halves of "é" (so text can split inside a
        // character) and a byte that is never UTF-8. Streams of up to two
        // frames also take close bodies: a sendable code, a code that may
        // not be sent, and a sendable code with a reason that is not UTF-8.
        let short: [&[u8]; 5] = [b"", b"a", &[0xc3], &[0xa9], &[0xff]];
        let with_close: [&[u8]; 8] = [
            b"",
            b"a",
            &[0xc3],
            &[0xa9],
            &[0xff],
            &[0x03, 0xe8],
            &[0x03, 0xed],
            &[0x03, 0xe8, 0xff],
        ];
        let short = every_frame(&short);
        let with_close = every_frame(&with_close);
        check_against_rfc(&[]);
        for &a in &with_close {
            check_against_rfc(&[a]);
            for &b in &with_close {
                check_against_rfc(&[a, b]);
            }
        }
        for &a in &short {
            for &b in &short {
                for &c in &short {
                    check_against_rfc(&[a, b, c]);
                }
            }
        }
    }

    #[test]
    fn close_payloads() {
        let p = [0x03, 0xe8, b'b', b'y', b'e'];
        let c = Close::parse(&p).unwrap();
        assert_eq!(
            c,
            Close {
                code: 1000,
                reason: "bye".into()
            }
        );
        assert_eq!(c.to_bytes().unwrap(), p);
        if let Ok(value) = Close::parse(&p) {
            assert_write(&value).unwrap();
        }
        assert_eq!(Close::parse(&[]), Err(Error::CloseShort));
        assert_eq!(Close::parse(&[3]), Err(Error::CloseShort));
        assert_eq!(Close::parse(&[0x03, 0xe8, 0xc3]), Err(Error::CloseUtf8));
        assert_eq!(Close::parse(&[0x03; 126]), Err(Error::CloseTooLong));
        for code in [0u16, 999, 1004, 1005, 1006, 1015, 1016, 2999, 5000, 65535] {
            assert!(!close_code::is_sendable(code));
            assert_eq!(
                Close::parse(&code.to_be_bytes()),
                Err(Error::CloseCode(code))
            );
            assert_eq!(Close::new(code).to_bytes(), Err(Error::Unwritable));
            let _ = assert_write(&Close::new(code));
        }
        for code in [
            1000u16, 1001, 1002, 1003, 1007, 1011, 1012, 1014, 3000, 4999,
        ] {
            assert_eq!(Close::parse(&code.to_be_bytes()), Ok(Close::new(code)));
        }
        for (reason, valid) in [
            ("é".repeat(61), true),
            ("é".repeat(100), false),
            ("a".repeat(123), true),
        ] {
            let close = Close { code: 4000, reason };
            let _ = assert_write(&close);
            assert_eq!(close.to_bytes().is_ok(), valid);
        }
        for e in [
            Error::CloseShort,
            Error::CloseTooLong,
            Error::CloseCode(1),
            Error::CloseUtf8,
        ] {
            assert!(!e.to_string().is_empty());
        }
    }

    #[test]
    fn writers_refuse_values_that_would_change() {
        for frame in [
            Frame {
                fin: false,
                opcode: Opcode::Ping,
                mask: None,
                payload: vec![1; 125],
            },
            Frame::new(Opcode::Ping, vec![1; 300]),
            Frame::new(Opcode::Binary, vec![0; MAX_PAYLOAD + 5]),
        ] {
            let mut out = vec![7];
            assert_eq!(frame.write(&mut out), Err(Error::Unwritable));
            assert_eq!(out, [7]);
            let _ = assert_write(&frame);
        }
        let mut text = "a".repeat(MAX_MESSAGE - 1);
        text.push('é');
        for message in [
            Message::Text(text),
            Message::Binary(vec![0; MAX_MESSAGE + 1]),
            Message::Pong(vec![2; 200]),
            Message::Close(Some(Close::new(1006))),
            Message::Close(Some(Close {
                code: 1000,
                reason: "é".repeat(100),
            })),
        ] {
            assert_eq!(message.to_frame(None), Err(Error::Unwritable));
            assert_eq!(message.to_frames(1, None), Err(Error::Unwritable));
            assert_eq!(
                message.to_masked_frames(1, || panic!("key requested for refused value")),
                Err(Error::Unwritable)
            );
        }
        assert_eq!(
            Message::Binary(vec![1, 2, 3])
                .to_frames(0, None)
                .unwrap()
                .len(),
            3
        );
    }

    #[test]
    fn messages_round_trip_through_fragments() {
        let messages = [
            Message::Text("Grüße, мир! 😀".into()),
            Message::Binary((0..=255).collect()),
            Message::Text(String::new()),
            Message::Binary(vec![]),
            Message::Ping(b"are you there".to_vec()),
            Message::Pong(vec![]),
            Message::Close(Some(Close {
                code: 4001,
                reason: "done".into(),
            })),
        ];
        for size in [1, 2, 3, 7, 1000] {
            let mut stream = Vec::new();
            for m in &messages {
                let frames = m.to_frames(size, Some([0xde, 0xad, 0xbe, 0xef])).unwrap();
                assert!(m.opcode().is_control() || frames.iter().all(|f| f.payload.len() <= size));
                assert!(frames.last().unwrap().fin);
                for f in frames {
                    stream.extend(f.to_bytes().unwrap());
                }
            }
            assert_eq!(decode(Side::Server, &stream), (messages.to_vec(), None));
            assert_eq!(
                decode_chunks(
                    &mut Stream::new(Messages::for_receiver(Side::Server)),
                    chunks(&stream, &[1, 7, 64]),
                    |s| assert!(s.allocated() <= 2 * (MAX_HEADER_LEN + MAX_PAYLOAD))
                ),
                decode_all(|| Messages::for_receiver(Side::Server), &stream)
            );
        }
        assert_eq!(Message::Text("x".into()).opcode(), Opcode::Text);
        assert_eq!(Message::Close(None).opcode(), Opcode::Close);
    }

    #[test]
    fn masking() {
        let mut d = *b"Hello";
        apply_mask(&mut d, [0x37, 0xfa, 0x21, 0x3d], 0);
        assert_eq!(d, HELLO_MASKED[6..]);
        // In two pieces, with an offset.
        let mut d = *b"Hello";
        let (a, b) = d.split_at_mut(3);
        apply_mask(a, [0x37, 0xfa, 0x21, 0x3d], 0);
        apply_mask(b, [0x37, 0xfa, 0x21, 0x3d], 3);
        assert_eq!(d, HELLO_MASKED[6..]);
        apply_mask(&mut d, [0x37, 0xfa, 0x21, 0x3d], usize::MAX - 3);
        assert_eq!(&d, b"Hello");
        assert!(Opcode::Close.is_control() && !Opcode::Continuation.is_control());
        for e in [
            Error::TooManyHeaders,
            Error::MissingHost,
            Error::Origin,
            Error::Upgrade,
            Error::Connection,
            Error::Version,
            Error::FieldTooLong,
            Error::MissingVersion,
            Error::Key,
            Error::Accept,
            Error::Protocol,
            Error::Extension,
        ] {
            assert!(!e.to_string().is_empty());
        }
    }

    fn message(rng: &mut Lcg) -> Message {
        const CHARS: [char; 6] = ['a', 'Z', ' ', 'é', '€', '😀'];
        let n = if rng.index(20) == 0 {
            126 + rng.index(200)
        } else {
            rng.index(30)
        };
        match rng.index(5) {
            0 => Message::Text((0..n).map(|_| CHARS[rng.index(CHARS.len())]).collect()),
            1 => Message::Binary(rng.bytes(n)),
            2 => Message::Ping(rng.bytes(n.min(125))),
            3 => Message::Pong(rng.bytes(n.min(125))),
            _ => {
                let codes = [1000, 1001, 1011, 3000, 4999];
                Message::Close(Some(Close {
                    code: codes[rng.index(codes.len())],
                    reason: rng.text(40),
                }))
            }
        }
    }

    #[test]
    fn random_buffers_never_panic() {
        let mut rng = Lcg::new(0x5eed_1234);
        for round in 0..4000 {
            let data = if round % 3 == 0 {
                rng.bytes(48)
            } else {
                let masked = rng.coin();
                let mut data = Vec::new();
                let mut sent = Vec::new();
                for _ in 0..1 + rng.index(4) {
                    let message = message(&mut rng);
                    let mask = masked.then(|| [rng.next() as u8, 3, 1, 4]);
                    for frame in message.to_frames(1 + rng.index(40), mask).unwrap() {
                        frame.write(&mut data).unwrap();
                    }
                    sent.push(message);
                }
                let receiver = if masked { Side::Server } else { Side::Client };
                let ends = sent
                    .iter()
                    .position(|m| matches!(m, Message::Close(_)))
                    .map_or(sent.len(), |i| i + 1);
                assert_eq!(decode(receiver, &data), (sent[..ends].to_vec(), None));
                assert_eq!(
                    decode_chunks(
                        &mut Stream::new(Messages::for_receiver(receiver)),
                        chunks(&data, &[1, 7, 64]),
                        |s| assert!(s.allocated() <= 2 * (MAX_HEADER_LEN + MAX_PAYLOAD))
                    ),
                    decode_all(|| Messages::for_receiver(receiver), &data)
                );
                for _ in 0..rng.index(4) {
                    mutate(&mut rng, &mut data);
                }
                data
            };
            check_buffer(&data, MAX_MESSAGE, 1 + rng.index(40));
            check_buffer(&data, 1 + rng.index(255), 1 + rng.index(40));
        }
    }

    #[test]
    fn random_headers_never_panic() {
        let mut rng = Lcg::new(42);
        let names = [
            "Host",
            "Upgrade",
            "Connection",
            "Sec-WebSocket-Key",
            "Sec-WebSocket-Version",
            "Sec-WebSocket-Protocol",
            "Sec-WebSocket-Extensions",
            "Sec-WebSocket-Accept",
            "Origin",
        ];
        let values = [
            "websocket",
            "Upgrade",
            "13",
            "dGhlIHNhbXBsZSBub25jZQ==",
            "a, b",
            "\"x,y\"",
            "",
            "  ",
            "é",
            "a;b=\"c\\\"",
            "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=",
        ];
        for _ in 0..3000 {
            let mut h: Vec<(&str, &str)> = rfc_request();
            for _ in 0..rng.index(6) {
                let i = rng.index(h.len());
                if rng.coin() {
                    h.remove(i);
                } else {
                    h.push((
                        names[rng.index(names.len())],
                        values[rng.index(values.len())],
                    ));
                }
                if h.is_empty() {
                    break;
                }
            }
            if let Ok(u) = check_request(&h) {
                assert_eq!(u.accept, accept_key(&u.key));
                let pick = u.protocols.first().map(String::as_str);
                let offered: Vec<&str> = u.protocols.iter().map(String::as_str).collect();
                assert_eq!(
                    check_response(&u.response_headers(pick).unwrap(), &u.key, &offered),
                    Ok(pick.map(str::to_string))
                );
            }
            let _ = check_response(&h, "dGhlIHNhbXBsZSBub25jZQ==", &["chat"]);
        }
    }

    #[test]
    fn push_is_bounded() {
        // One large push with a tiny limit holds at most one control frame.
        let mut d = Stream::new(Messages::for_receiver(Side::Client).with_limit(1));
        #[expect(
            clippy::let_underscore_must_use,
            reason = "an oversized push; the test checks the buffered bound, not how much of it was taken"
        )]
        let _ = d.push(&vec![0x82; 1 << 20]);
        assert!(
            d.buffered() <= MAX_HEADER_LEN + MAX_CONTROL_PAYLOAD,
            "{}",
            d.buffered()
        );
        // Repeated pushes without taking messages out stop growing.
        let mut d = Stream::new(Messages::for_receiver(Side::Client));
        let chunk = [0x8a, 0x00].repeat(rounds(1 << 22));
        for _ in 0..3 {
            #[expect(
                clippy::let_underscore_must_use,
                reason = "undrained pushes fill the stream; the test checks the buffered bound, not how much each push took"
            )]
            let _ = d.push(&chunk);
        }
        assert!(
            d.buffered() <= MAX_HEADER_LEN + MAX_PAYLOAD,
            "{}",
            d.buffered()
        );
    }

    #[test]
    fn field_values_are_bounded() {
        let commas = format!("Upgrade{}", ",".repeat(1 << 20));
        let key = "A".repeat(1 << 20);
        let origin = "o".repeat(MAX_FIELD_LEN + 1);
        for (name, value) in [
            ("Connection", &commas),
            ("Sec-WebSocket-Key", &key),
            ("Origin", &origin),
        ] {
            let mut h = without(name);
            h.push((name, value));
            assert_eq!(check_request(&h), Err(Error::FieldTooLong), "{name}");
            assert_eq!(
                check_response(&h, "k", &[]),
                Err(Error::FieldTooLong),
                "{name}"
            );
        }
        assert_eq!(Error::FieldTooLong.status_code(), 431);
        // Exactly the limit is read, and fields the check does not read
        // may be longer.
        let origin = "o".repeat(MAX_FIELD_LEN);
        let cookie = "c".repeat(4 * MAX_FIELD_LEN);
        let mut h = with("Origin", &origin);
        h.push(("Cookie", &cookie));
        assert_eq!(
            check_request(&h).unwrap().origin.as_deref(),
            Some(&origin[..])
        );
        // A key of the wrong length is refused before it is decoded.
        assert_eq!(
            check_request(&with("Sec-WebSocket-Key", &key[..MAX_FIELD_LEN])),
            Err(Error::Key)
        );
        // The field builder refuses a protocol list over the limit.
        let long = "p".repeat(MAX_FIELD_LEN / 3);
        let names: Vec<String> = (0..4).map(|i| format!("{long}{i}")).collect();
        let names: Vec<&str> = names.iter().map(String::as_str).collect();
        assert_eq!(
            request_headers("example.com", [2; KEY_LEN], &names),
            Err(Error::Unwritable)
        );
        let h = request_headers("example.com", [2; KEY_LEN], &names[..2]).unwrap();
        assert_eq!(check_request(&h).unwrap().protocols, names[..2]);
        assert_eq!(
            request_headers("x", [0; KEY_LEN], &vec!["p"; MAX_PROTOCOLS + 1]),
            Err(Error::Unwritable)
        );
    }

    #[test]
    fn extension_grammar() {
        for bad in [
            "permessage-deflate; =bad",
            "permessage-deflate;",
            "permessage-deflate; a=\"b",
            "x-foo; q=\"a,b\"",
            "x; a=b=c",
            "x; a=\"b c\"",
            "x; a=\"\"",
            "",
            ",",
            " , ,",
        ] {
            assert_eq!(
                check_request(&with("Sec-WebSocket-Extensions", bad)),
                Err(Error::Extension),
                "{bad:?}"
            );
        }
        for good in [
            "x; a",
            "x;a=b",
            "x ; a = b",
            "x; a=\"b\"",
            "x; a=\"\\b\"",
            "a, b; c=1,, d",
        ] {
            assert!(
                check_request(&with("Sec-WebSocket-Extensions", good)).is_ok(),
                "{good:?}"
            );
        }
        for bad in ["", ",", " , "] {
            assert_eq!(
                check_request(&with("Sec-WebSocket-Protocol", bad)),
                Err(Error::Protocol),
                "{bad:?}"
            );
        }
        let key = "dGhlIHNhbXBsZSBub25jZQ==";
        let h = [
            ("Upgrade", "websocket"),
            ("Connection", "Upgrade"),
            ("Sec-WebSocket-Accept", "s3pPLMBiTxaQ9kYGzzhZRbK+xOo="),
            ("Sec-WebSocket-Extensions", ""),
        ];
        assert_eq!(check_response(&h, key, &[]), Err(Error::Extension));
    }

    #[test]
    fn uri_lexical_policies() {
        for (host, valid) in [
            ("a%2f+b", true),
            ("a,b:", true),
            ("a:65536", true),
            ("a:999999999999999999999999", true),
            ("[Vf.a:b]", true),
            ("", false),
            ("a%", false),
            ("a%4", false),
            ("a%gg", false),
            ("[v1.%41]", false),
            ("a@b", false),
        ] {
            assert_eq!(check_request(&with("Host", host)).is_ok(), valid, "{host}");
            let headers = request_headers(host, [0; KEY_LEN], &[]);
            assert_eq!(headers.is_ok(), valid, "{host}");
            if valid {
                assert_eq!(headers.unwrap()[0].1, host);
            }
        }
    }

    #[test]
    fn host_is_an_authority() {
        for bad in [
            "example.com/path",
            "example.com:abc",
            "a b",
            "example.comX-Evil: 1",
            "[::1",
            "[zz]",
            "[::1]x",
            "user@example.com",
            "%4",
            "a:1:2",
        ] {
            assert_eq!(
                check_request(&with("Host", bad)),
                Err(Error::MissingHost),
                "{bad:?}"
            );
        }
        for good in [
            "example.com",
            "example.com:8080",
            "example.com:",
            "[::1]:443",
            "[::1]",
            "127.0.0.1",
            "%41b",
            "[v1.x:y]",
            "a-b_c~d!$&'()*+,;=",
        ] {
            assert!(check_request(&with("Host", good)).is_ok(), "{good:?}");
        }
    }

    #[test]
    fn response_fields_refuse_invalid_values() {
        let mut upgrade = check_request(&rfc_request()).unwrap();
        upgrade.accept.clear();
        assert_eq!(upgrade.response_headers(None), Err(Error::Unwritable));
        upgrade.accept = accept_key(&upgrade.key);
        upgrade.protocols.push("a\r\nb".to_string());
        assert_eq!(
            upgrade.response_headers(Some("a\r\nb")),
            Err(Error::Unwritable)
        );
        upgrade.key = "bad key".into();
        upgrade.accept = accept_key(&upgrade.key);
        assert_eq!(upgrade.response_headers(None), Err(Error::Unwritable));
    }

    #[test]
    fn origin_appears_once() {
        let mut h = rfc_request();
        h.push(("Origin", "https://other.example"));
        assert_eq!(check_request(&h), Err(Error::Origin));
        assert_eq!(Error::Origin.status_code(), 400);
    }

    #[test]
    fn split_messages_get_a_key_per_frame() {
        let m = Message::Text("abcdé".into());
        let mut n = 0u8;
        let frames = m
            .to_masked_frames(2, || {
                n += 1;
                [n, n, n, n]
            })
            .unwrap();
        assert_eq!(frames.len(), 3);
        let keys: Vec<_> = frames.iter().map(|f| f.mask).collect();
        assert_eq!(keys, [Some([1; 4]), Some([2; 4]), Some([3; 4])]);
        let mut stream = Vec::new();
        for frame in frames {
            frame.write(&mut stream).unwrap();
        }
        assert_eq!(decode(Side::Server, &stream), (vec![m], None));
        let close = Message::Close(None).to_masked_frames(1, || [9; 4]).unwrap();
        assert_eq!(
            close,
            [Frame {
                fin: true,
                opcode: Opcode::Close,
                mask: Some([9; 4]),
                payload: vec![]
            }]
        );
    }

    #[test]
    fn push_takes_what_fits_and_loops_end() {
        let mut d = Stream::new(Messages::for_receiver(Side::Client).with_limit(3));
        assert_eq!(d.decoder().capacity(), MAX_HEADER_LEN + MAX_CONTROL_PAYLOAD);
        let stream = [0x8a, 0x00].repeat(200);
        let took = d.push(&stream);
        assert_eq!(took, d.decoder().capacity());
        assert_eq!(d.push(&stream[took..]), 0);
        assert_eq!(d.next(), Some(Ok(Message::Pong(vec![]))));
        assert_eq!(d.push(&stream[took..]), 2);
        // A frame over the limit fails from its header, so a full decoder
        // never waits for more.
        let mut d = Stream::new(Messages::for_receiver(Side::Client).with_limit(3));
        let big = [&[0x82, 126, 0x01, 0x00][..], &[0; 256]].concat();
        let took = d.push(&big);
        assert_eq!(took, d.decoder().capacity());
        assert_eq!(
            d.next(),
            Some(Err(Fail::Protocol(AssembleError::Inner(Error::TooBig))))
        );
        assert_eq!(d.push(&big[took..]), big.len() - took);
        assert_eq!(d.buffered(), took);
        // After a close, bytes are taken and dropped.
        let mut d = Stream::new(Messages::for_receiver(Side::Client));
        push(&mut d, &[0x88, 0x00]);
        assert_eq!(d.next(), Some(Ok(Message::Close(None))));
        assert_eq!(d.next(), None);
        assert_eq!(d.push(&stream), stream.len());
        assert_eq!(d.buffered(), 0);
    }
}

#[cfg(kani)]
#[path = "../../../verification/websocket/kani/frames.rs"]
mod verification;

#[cfg(kani)]
#[path = "../../../verification/websocket/kani/resources.rs"]
mod resource_proofs;
