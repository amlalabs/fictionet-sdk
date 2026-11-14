//! The NetBIOS Session Service: reading and writing session packets, with
//! no I/O.
//!
//! `Packet` implements `Wire` and supports `codec::Frames<Packet>` stream
//! decoding. Despite the protocol name, this module has no session state
//! machine or server layer. The caller handles session acceptance, SMB payloads,
//! and TCP.
//!
//! Before SMB ran straight over TCP port 445, Windows file sharing ran over
//! NetBIOS sessions on TCP port 139, and many hosts still answer there. A
//! client opens a TCP connection, sends a session request that names the
//! server it wants (the called name) and itself (the calling name), and
//! waits for a positive response, a negative response with an error code,
//! or a retarget response that points it at another address and port. Once
//! the session is up, each SMB message travels in a session message, and
//! either side may send keepalives. Every packet starts with a 4-byte
//! header: a type, a flags byte, and a 16-bit length that the flags byte's
//! low bit extends to 17 bits. This module follows RFC 1001, section 14,
//! and RFC 1002, sections 4.1 and 4.3.
//!
//! A world that plays a file server pushes bytes from a TCP connection
//! into a [`Stream<codec::Frames<Packet>>`](fictionet::stdlib::codec::Stream), gets [`Packet`]s
//! back, and writes the bytes of its answers back to the connection. Which
//! names it listens on, and what it says to a session request, is up to
//! world code.
//!
//! Names are carried in the first-level encoding: each of a name's 16
//! bytes becomes two letters from `A` to `P`, so `F` (0x46) becomes `EG`.
//! The encoded name is a 32-byte label, which may be followed by the
//! labels of a scope.
//!
//! A packet that breaks the specification is an [`Error`], and the
//! stream cannot be read past it. A stream holds at most one packet's
//! bytes. Writers return an [`Error::Unwritable`] rather than write bytes a
//! reader would refuse or read back as a different value.
//!
//! ```
//! use fictionet::stdlib::codec::{Frames, Stream, Wire};
//! use fictionet::stdlib::protocols::nbss::{Name, NegativeCode, Packet};
//!
//! /// A server that answers to FILESERVER and to *SMBSERVER.
//! fn answer(packet: &Packet) -> Option<Packet> {
//!     match packet {
//!         Packet::Request { called, .. } => {
//!             let ours = [Name::new("FILESERVER", 0x20), Name::new("*SMBSERVER", 0x20)];
//!             if ours.contains(called) {
//!                 Some(Packet::Positive)
//!             } else {
//!                 Some(Packet::Negative(NegativeCode::CalledNameNotPresent))
//!             }
//!         }
//!         _ => None,
//!     }
//! }
//!
//! let request = Packet::Request {
//!     called: Name::new("fileserver", 0x20),
//!     calling: Name::new("LAPTOP", 0x00),
//! };
//! let bytes = request.to_bytes().unwrap();
//! // The header: type 0x81, no flags, a body of two 34-byte names.
//! assert_eq!(bytes[..4], [0x81, 0x00, 0x00, 68]);
//! // The called name starts with F (0x46), encoded as "EG".
//! assert_eq!(bytes[4..7], [0x20, b'E', b'G']);
//!
//! let mut decoder = Stream::new(Frames::<Packet>::new());
//! // The request arrives in two pieces.
//! assert_eq!(decoder.push(&bytes[..10]), 10);
//! assert_eq!(decoder.next(), None);
//! assert_eq!(decoder.push(&bytes[10..]), bytes.len() - 10);
//! let packet = decoder.next().unwrap().unwrap();
//! assert_eq!(packet, request);
//! let reply = answer(&packet).unwrap();
//! assert_eq!(reply.to_bytes().unwrap(), [0x82, 0x00, 0x00, 0x00]);
//! ```

use fictionet::stdlib::codec::Wire;
use fictionet::stdlib::protocols::netbios::{self, ENCODED_LEN, MAX_NAME_LEN, NAME_LEN};

/// The TCP port the session service listens on.
pub const PORT: u16 = 139;
/// The length of a packet's header, before its body.
pub const HEADER_LEN: usize = 4;
/// The longest body a packet may carry: 17 bits of length.
pub const MAX_LENGTH: usize = 0x1_ffff;
/// The longest packet: the header and the longest body.
pub const MAX_PACKET: usize = HEADER_LEN + MAX_LENGTH;
/// The length of a retarget response's body: an IPv4 address and a port.
pub const RETARGET_LEN: usize = 6;

/// The packet types RFC 1002 defines.
pub mod kind {
    /// Carries data, such as an SMB message, once a session is up.
    pub const MESSAGE: u8 = 0x00;
    /// Asks for a session, naming the server and the client.
    pub const REQUEST: u8 = 0x81;
    /// Accepts a session request.
    pub const POSITIVE: u8 = 0x82;
    /// Refuses a session request, with an error code.
    pub const NEGATIVE: u8 = 0x83;
    /// Points the client at another address and port.
    pub const RETARGET: u8 = 0x84;
    /// Keeps an idle session open.
    pub const KEEP_ALIVE: u8 = 0x85;
}

/// The flags byte's bits.
pub mod flags {
    /// The length extension: the 17th bit of the body's length.
    pub const EXTEND: u8 = 0x01;
    /// The bits RFC 1002 reserves. They must be zero.
    pub const RESERVED: u8 = 0xfe;
}

/// A NetBIOS name, with its scope.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Name {
    /// The 16 bytes: up to 15 characters padded with spaces, then the
    /// suffix.
    pub bytes: [u8; NAME_LEN],
    /// The scope's labels, such as `["NETBIOS", "COM"]`. Most networks use
    /// none. Each label must hold 1 to [`MAX_LABEL`](netbios::MAX_LABEL) bytes, and the
    /// encoded name must fit in [`MAX_NAME_LEN`]; [`Name::to_bytes`]
    /// refuses a name that breaks either rule.
    pub scope: Vec<Vec<u8>>,
}

impl Name {
    /// The name `name` with suffix `suffix` and no scope. ASCII letters
    /// are put in uppercase, as Windows does, and the name is cut to 15
    /// bytes, at a character boundary, and padded with spaces. File
    /// servers use suffix 0x20. The bytes are the string's UTF-8 bytes.
    /// Windows writes a name with letters outside ASCII in the host's OEM
    /// code page instead, so build such a name by setting
    /// [`Name::bytes`] directly.
    pub fn new(name: &str, suffix: u8) -> Name {
        let mut end = name.len().min(NAME_LEN - 1);
        while !name.is_char_boundary(end) {
            end -= 1;
        }
        Name {
            bytes: netbios::name_bytes(&name.as_bytes()[..end], suffix),
            scope: Vec::new(),
        }
    }

    /// The name's characters: its first 15 bytes, without the spaces that
    /// pad them.
    pub fn base(&self) -> &[u8] {
        netbios::base(&self.bytes)
    }

    /// The suffix: the last byte, which says what kind of service the
    /// name is for.
    pub fn suffix(&self) -> u8 {
        self.bytes[NAME_LEN - 1]
    }

    /// Reads an uncompressed name and how many bytes it took.
    fn read_prefix(b: &[u8]) -> Result<(Name, usize), Error> {
        let prefix = netbios::read_name(b, Error::Name, Error::Name)?;
        Ok((
            Name {
                bytes: prefix.bytes,
                scope: prefix.scope,
            },
            prefix.len,
        ))
    }
}

impl Wire for Name {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one complete name. Refuses invalid first-level labels, compression
    /// pointers, labels over 63 bytes, names over 255 bytes, and trailing bytes.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let (name, used) = Self::read_prefix(bytes)?;
        if used != bytes.len() {
            return Err(Error::Trailing {
                remaining: bytes.len() - used,
            });
        }
        Ok(name)
    }

    /// Appends the first-level label, scope, and terminal zero. Refuses empty
    /// scope labels, labels over 63 bytes, and names over 255 bytes.
    /// Leaves the destination unchanged on error.
    fn write(&self, destination: &mut Vec<u8>) -> Result<(), Error> {
        netbios::write_name(destination, &self.bytes, &self.scope).map_err(|_| Error::Unwritable)
    }
}

/// The error codes of a negative session response.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NegativeCode {
    /// 0x80: the server does not listen on the called name.
    NotListeningOnCalledName,
    /// 0x81: the server listens on the called name, but not for this
    /// calling name.
    NotListeningForCallingName,
    /// 0x82: the called name is not on this host.
    CalledNameNotPresent,
    /// 0x83: the called name is here, but the server has no room for
    /// another session.
    InsufficientResources,
    /// 0x8F: some other error.
    Unspecified,
    /// Any other code. RFC 1002 defines only the codes above, but a
    /// reader keeps any other as it is. A packet that carries one of the
    /// codes above reads back as that code's own variant, so a writer
    /// refuses `Other` holding one of them with [`Error::Unwritable`].
    /// Build codes with [`NegativeCode::from_code`] when the code is a
    /// number.
    Other(u8),
}

impl NegativeCode {
    /// The error code's number.
    pub fn code(self) -> u8 {
        match self {
            NegativeCode::NotListeningOnCalledName => 0x80,
            NegativeCode::NotListeningForCallingName => 0x81,
            NegativeCode::CalledNameNotPresent => 0x82,
            NegativeCode::InsufficientResources => 0x83,
            NegativeCode::Unspecified => 0x8f,
            NegativeCode::Other(c) => c,
        }
    }

    /// The error for code `c`.
    pub fn from_code(c: u8) -> NegativeCode {
        match c {
            0x80 => NegativeCode::NotListeningOnCalledName,
            0x81 => NegativeCode::NotListeningForCallingName,
            0x82 => NegativeCode::CalledNameNotPresent,
            0x83 => NegativeCode::InsufficientResources,
            0x8f => NegativeCode::Unspecified,
            c => NegativeCode::Other(c),
        }
    }
}

/// One session packet.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Packet {
    /// A session message: data for the session, such as an SMB message.
    Message(Vec<u8>),
    /// A session request.
    Request {
        /// The name of the server the client wants.
        called: Name,
        /// The client's own name.
        calling: Name,
    },
    /// A positive session response: the session is up.
    Positive,
    /// A negative session response: the request is refused.
    Negative(NegativeCode),
    /// A retarget session response: the client should try again at this
    /// IPv4 address and TCP port.
    Retarget {
        /// The address, in network order.
        address: [u8; 4],
        /// The port.
        port: u16,
    },
    /// A session keepalive.
    KeepAlive,
}

/// Why a session packet or name could not be read or written.
/// An error from [`codec::Frames<Packet>`](fictionet::stdlib::codec::Frames) ends the stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Error {
    /// The type is not one RFC 1002 defines.
    Type(u8),
    /// A reserved bit of the flags byte was set. The byte is given whole.
    Flags(u8),
    /// The body's length is past the limit: [`MAX_LENGTH`], or a
    /// decoder's own limit.
    TooLong(u32),
    /// The body does not fit the type given: a positive response or
    /// keepalive with a body, a negative response that is not one byte, a
    /// retarget response that is not six, or a session request that is
    /// not two well-formed names. The type is given.
    Body(u8),
    /// The encoded name is incomplete or invalid.
    Name,
    /// The input ends before the packet is complete.
    Incomplete,
    /// Bytes follow a complete wire value.
    Trailing {
        /// Number of trailing bytes.
        remaining: usize,
    },
    /// The value cannot be written without changing it.
    Unwritable,
}

fictionet::error_display!(Error, f, {
    Error::Name => f.write_str("invalid NBSS name"),
    Error::Incomplete => f.write_str("incomplete NBSS packet"),
    Error::Trailing { remaining } => write!(f, "{remaining} bytes after NBSS value"),
    Error::Unwritable => f.write_str("NBSS value cannot be written without changing it"),
    Error::Type(t) => write!(f, "packet type {t:#04x} is not a session packet"),
    Error::Flags(b) => write!(f, "flags byte {b:#04x} sets reserved bits"),
    Error::TooLong(n) => write!(f, "body length {n} is past the limit"),
    Error::Body(t) => write!(f, "body is not well formed for packet type {t:#04x}"),
});

impl Packet {
    /// The packet's type, one of the values in [`kind`].
    pub fn kind(&self) -> u8 {
        match self {
            Packet::Message(_) => kind::MESSAGE,
            Packet::Request { .. } => kind::REQUEST,
            Packet::Positive => kind::POSITIVE,
            Packet::Negative(_) => kind::NEGATIVE,
            Packet::Retarget { .. } => kind::RETARGET,
            Packet::KeepAlive => kind::KEEP_ALIVE,
        }
    }
}

impl Wire for Packet {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one packet. Refuses unknown types, reserved flags,
    /// invalid bodies, incomplete packets, and trailing bytes.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        match parse_limited(bytes, MAX_LENGTH)? {
            Some((packet, used)) if used == bytes.len() => Ok(packet),
            Some((_, used)) => Err(Error::Trailing {
                remaining: bytes.len() - used,
            }),
            None => Err(Error::Incomplete),
        }
    }

    /// Appends a header and body. Refuses messages over [`MAX_LENGTH`],
    /// invalid names, and named negative codes stored as `Other`.
    /// Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let mut body = Vec::new();
        let body: &[u8] = match self {
            Packet::Message(data) => {
                if data.len() > MAX_LENGTH {
                    return Err(Error::Unwritable);
                }
                data
            }
            Packet::Request { called, calling } => {
                called.write(&mut body)?;
                calling.write(&mut body)?;
                &body
            }
            Packet::Positive | Packet::KeepAlive => &[],
            Packet::Negative(code) => {
                let c = code.code();
                if NegativeCode::from_code(c) != *code {
                    return Err(Error::Unwritable);
                }
                body.push(c);
                &body
            }
            Packet::Retarget { address, port } => {
                body.extend_from_slice(address);
                body.extend_from_slice(&port.to_be_bytes());
                &body
            }
        };
        out.push(self.kind());
        // The body is at most MAX_LENGTH, which fits in 17 bits.
        let flags = if body.len() > 0xffff {
            flags::EXTEND
        } else {
            0
        };
        out.push(flags);
        out.extend_from_slice(&((body.len() & 0xffff) as u16).to_be_bytes());
        out.extend_from_slice(body);
        Ok(())
    }
}

fictionet::prefixed! {
    /// Reads session packets without retaining input.
    ///
    /// Use with [`fictionet::stdlib::codec::Stream`] for bounded buffering. The header
    /// suffices to refuse a body above [`limit`](fictionet::stdlib::codec::Frames::limit). Partial packets
    /// return [`fictionet::stdlib::codec::Step::Need`], including at EOF. The driver reports truncation
    /// and reports errors once. All packet errors end this decoder.
    ///
    /// ```
    /// use fictionet::stdlib::codec::{Frames, Stream, Wire, finish, pump};
    /// use fictionet::stdlib::protocols::nbss::Packet;
    /// let packet = Packet::Message(b"hello".to_vec());
    /// let bytes = Wire::to_bytes(&packet)?;
    /// let mut stream = Stream::new(Frames::<Packet>::with_limit(1024));
    /// let mut packets = Vec::new();
    /// for chunk in bytes.chunks(3) {
    ///     pump(&mut stream, chunk, |item| packets.push(item))?;
    /// }
    /// finish(&mut stream, |item| packets.push(item))?;
    /// assert_eq!(packets, vec![packet]);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    Packet => (Packet, Error, usize);
    name = "NBSS";
    default { MAX_LENGTH }
    normalize(limit) { limit.min(MAX_LENGTH) }
    capacity(limit) { let limit = *limit;
        HEADER_LEN.saturating_add(limit) }

    #[inline]
    fn parse_prefix(
        input: &[u8],
        limit: &Self::Limit,
    ) -> Result<Option<(Self::Item, usize)>, Self::Error> {
        let limit = *limit;
        parse_limited(input, limit)
    }
}

/// Reads one packet whose body may be at most `limit` bytes.
fn parse_limited(b: &[u8], limit: usize) -> Result<Option<(Packet, usize)>, Error> {
    let Some(&t) = b.first() else { return Ok(None) };
    if !matches!(
        t,
        kind::MESSAGE
            | kind::REQUEST
            | kind::POSITIVE
            | kind::NEGATIVE
            | kind::RETARGET
            | kind::KEEP_ALIVE
    ) {
        return Err(Error::Type(t));
    }
    let Some(&f) = b.get(1) else { return Ok(None) };
    if f & flags::RESERVED != 0 {
        return Err(Error::Flags(f));
    }
    let (Some(&hi), Some(&lo)) = (b.get(2), b.get(3)) else {
        return Ok(None);
    };
    let length = u32::from(f & flags::EXTEND) << 16 | u32::from(hi) << 8 | u32::from(lo);
    let len = length as usize;
    if len > limit.min(MAX_LENGTH) {
        return Err(Error::TooLong(length));
    }
    // Fixed-size bodies are checked before the body arrives.
    let fixed = match t {
        kind::POSITIVE | kind::KEEP_ALIVE => Some(0),
        kind::NEGATIVE => Some(1),
        kind::RETARGET => Some(RETARGET_LEN),
        // Two names, each at least 34 bytes and at most MAX_NAME_LEN.
        kind::REQUEST if !(2 * (ENCODED_LEN + 2)..=2 * MAX_NAME_LEN).contains(&len) => {
            return Err(Error::Body(t));
        }
        _ => None,
    };
    if fixed.is_some_and(|n| n != len) {
        return Err(Error::Body(t));
    }
    let end = HEADER_LEN + len;
    let Some(body) = b.get(HEADER_LEN..end) else {
        return Ok(None);
    };
    let packet = match t {
        kind::MESSAGE => Packet::Message(body.to_vec()),
        kind::REQUEST => {
            let (called, used) = Name::read_prefix(body).map_err(|_| Error::Body(t))?;
            let rest = &body[used..];
            let (calling, used) = Name::read_prefix(rest).map_err(|_| Error::Body(t))?;
            if used != rest.len() {
                return Err(Error::Body(t));
            }
            Packet::Request { called, calling }
        }
        kind::POSITIVE => Packet::Positive,
        kind::NEGATIVE => Packet::Negative(NegativeCode::from_code(body[0])),
        kind::RETARGET => Packet::Retarget {
            address: [body[0], body[1], body[2], body[3]],
            port: u16::from_be_bytes([body[4], body[5]]),
        },
        _ => Packet::KeepAlive,
    };
    Ok(Some((packet, end)))
}

