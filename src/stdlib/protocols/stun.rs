//! STUN: reading and writing Session Traversal Utilities for NAT messages,
//! with no I/O.
//!
//! `Message` and `Frame` implement `Wire`, `codec::Frames<Frame>` yields `Frame` values, and
//! `answer_binding` builds a stateless Binding reply. There is no ICE or TURN
//! session, server layer, live transport, or HMAC computation or verification.
//!
//! STUN is how a host behind a NAT learns the public address and port its
//! packets leave from. A client sends a Binding request, usually over UDP to
//! port 3478, and the server answers with the source address it saw, in an
//! XOR-MAPPED-ADDRESS attribute. ICE, WebRTC and TURN are all built on it.
//! This module follows RFC 8489.
//!
//! Every message starts with a 20-byte header: a message type that packs a
//! method and a class, a body length, the magic cookie `0x2112A442` and a
//! 96-bit transaction ID the client picks. Attributes follow, each a type, a
//! length and a value padded to a multiple of 4 bytes. Attribute types
//! below `0x8000` are comprehension-required: a server that does not know
//! one must refuse the request with error 420 and list it in
//! UNKNOWN-ATTRIBUTES. [`Message::unknown_comprehension_required`] finds
//! them, and [`answer_binding`] does all of this for a Binding request.
//!
//! Nothing here reads a socket. A world that plays a STUN server takes each
//! UDP datagram it receives, reads it with [`Message::parse`], passes it and
//! the datagram's source address to [`answer_binding`], and sends the
//! reply's bytes back. Over TCP, [`Stream<Frames<Frame>>`](fictionet::stdlib::codec::Stream)
//! splits the byte stream into [`Frame`] values. Each frame's `.0` holds its
//! exact bytes, including padding. World code computes HMACs over those original bytes, including their padding.
//! Writing a [`Frame`] preserves those bytes. Writing a [`Message`] uses zero
//! padding and recomputes FINGERPRINT.
//! The message writer rejects invalid fields and leaves the destination unchanged.
//!
//! ```
//! use std::net::SocketAddr;
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::protocols::stun::{answer_binding, Class, Message, method};
//!
//! // The client asks for its public address, with a FINGERPRINT.
//! let tid = [7u8; 12];
//! let mut request = Message::binding_request(tid);
//! request.fingerprint = true;
//! let datagram = request.to_bytes().unwrap();
//! assert_eq!(datagram.len(), 20 + 8);
//!
//! // The server reads it and answers with the source address it saw.
//! let seen: SocketAddr = "192.0.2.1:32853".parse().unwrap();
//! let received = Message::parse(&datagram).unwrap();
//! assert_eq!((received.method, received.class), (method::BINDING, Class::Request));
//! let reply = answer_binding(&received, seen).unwrap().to_bytes().unwrap();
//!
//! // The client reads its address back.
//! let response = Message::parse(&reply).unwrap();
//! assert_eq!(response.class, Class::SuccessResponse);
//! assert_eq!(response.transaction, tid);
//! assert_eq!(response.xor_mapped_address(), Some(seen));
//! assert!(response.fingerprint);
//! ```

extern crate alloc;

use alloc::{
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV4, SocketAddrV6};
use fictionet::stdlib::codec::pad_to_4 as padded;
use fictionet::stdlib::codec::{Prefixed, Wire, be16, be32, crc32};

use fictionet::stdlib::codec;

/// The UDP and TCP port STUN servers listen on.
pub const PORT: u16 = 3478;
/// The port STUN servers listen on for TLS and DTLS.
pub const TLS_PORT: u16 = 5349;
/// The fixed value in bytes 4 to 7 of every message.
pub const MAGIC_COOKIE: u32 = 0x2112_a442;
/// The length of the message header, before the attributes.
pub const HEADER_LEN: usize = 20;
/// The longest body (all attributes) a message may have: the largest
/// 16-bit length that is a multiple of 4.
pub const MAX_BODY: usize = 65532;
/// The longest message: the header and the longest body.
pub const MAX_MESSAGE: usize = HEADER_LEN + MAX_BODY;
/// The most attributes one message may hold, FINGERPRINT included. A parser
/// refuses messages with more, so a reader never builds a huge list.
pub const MAX_ATTRIBUTES: usize = 256;
/// The longest value an [`Attribute::Other`] or UNKNOWN-ATTRIBUTES list may
/// have: the longest body, less one attribute header.
pub const MAX_VALUE: usize = MAX_BODY - 4;
/// The most bytes of UTF-8 a reader takes in USERNAME, SOFTWARE, REALM,
/// NONCE and an ERROR-CODE reason. RFC 8489 asks readers to take up to 763
/// bytes, for senders that follow the older RFC 5389.
pub const MAX_TEXT: usize = 763;
/// XORed into the CRC-32 of a message to make its FINGERPRINT value. It is
/// "STUN" in ASCII.
pub const FINGERPRINT_XOR: u32 = 0x5354_554e;

/// Methods, the 12-bit numbers that say what a message is about.
pub mod method {
    /// Binding: learn the address a server sees packets come from.
    pub const BINDING: u16 = 0x001;
}

/// Attribute types from RFC 8489. Types below `0x8000` are
/// comprehension-required.
pub mod attr {
    #![allow(missing_docs)]
    pub const MAPPED_ADDRESS: u16 = 0x0001;
    pub const USERNAME: u16 = 0x0006;
    pub const MESSAGE_INTEGRITY: u16 = 0x0008;
    pub const ERROR_CODE: u16 = 0x0009;
    pub const UNKNOWN_ATTRIBUTES: u16 = 0x000a;
    pub const REALM: u16 = 0x0014;
    pub const NONCE: u16 = 0x0015;
    pub const MESSAGE_INTEGRITY_SHA256: u16 = 0x001c;
    pub const PASSWORD_ALGORITHM: u16 = 0x001d;
    pub const USERHASH: u16 = 0x001e;
    pub const XOR_MAPPED_ADDRESS: u16 = 0x0020;
    pub const PASSWORD_ALGORITHMS: u16 = 0x8002;
    pub const ALTERNATE_DOMAIN: u16 = 0x8003;
    pub const SOFTWARE: u16 = 0x8022;
    pub const ALTERNATE_SERVER: u16 = 0x8023;
    pub const FINGERPRINT: u16 = 0x8028;
    /// The lowest comprehension-optional type. Types below it are
    /// comprehension-required.
    pub const OPTIONAL_START: u16 = 0x8000;
}

/// Error codes from RFC 8489, for ERROR-CODE.
pub mod code {
    #![allow(missing_docs)]
    pub const TRY_ALTERNATE: u16 = 300;
    pub const BAD_REQUEST: u16 = 400;
    pub const UNAUTHENTICATED: u16 = 401;
    pub const FORBIDDEN: u16 = 403;
    pub const UNKNOWN_ATTRIBUTE: u16 = 420;
    pub const STALE_NONCE: u16 = 438;
    pub const SERVER_ERROR: u16 = 500;
}

/// The reason phrase RFC 8489 suggests for an error code, or "Error" for a
/// code it does not name.
pub fn reason_phrase(code: u16) -> &'static str {
    match code {
        code::TRY_ALTERNATE => "Try Alternate",
        code::BAD_REQUEST => "Bad Request",
        code::UNAUTHENTICATED => "Unauthenticated",
        code::FORBIDDEN => "Forbidden",
        code::UNKNOWN_ATTRIBUTE => "Unknown Attribute",
        code::STALE_NONCE => "Stale Nonce",
        code::SERVER_ERROR => "Server Error",
        _ => "Error",
    }
}

/// A message's class: what role it plays in an exchange.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Class {
    /// Asks for an answer.
    Request,
    /// Says something and expects no answer.
    Indication,
    /// Answers a request that succeeded.
    SuccessResponse,
    /// Answers a request that failed. It carries an ERROR-CODE.
    ErrorResponse,
}

impl Class {
    /// The class's two bits, C1 and C0.
    pub fn bits(self) -> u16 {
        match self {
            Class::Request => 0b00,
            Class::Indication => 0b01,
            Class::SuccessResponse => 0b10,
            Class::ErrorResponse => 0b11,
        }
    }

    /// The class for two bits. Only the low two bits of `b` are read.
    pub fn from_bits(b: u16) -> Class {
        match b & 0b11 {
            0b00 => Class::Request,
            0b01 => Class::Indication,
            0b10 => Class::SuccessResponse,
            _ => Class::ErrorResponse,
        }
    }
}

/// The 14-bit message type for a method and a class. The method's 12 bits
/// are split around the class bits: `M11..M7 C1 M6..M4 C0 M3..M0`. Bits of
/// `method` above the low 12 are dropped.
pub fn message_type(method: u16, class: Class) -> u16 {
    let m = method & 0x0fff;
    let c = class.bits();
    (m & 0x000f) | ((m & 0x0070) << 1) | ((m & 0x0f80) << 2) | ((c & 1) << 4) | ((c & 2) << 7)
}

/// Splits a message type into its method and class. Bits above the low 14
/// are ignored.
pub fn split_type(t: u16) -> (u16, Class) {
    let m = (t & 0x000f) | ((t >> 1) & 0x0070) | ((t >> 2) & 0x0f80);
    let c = ((t >> 4) & 1) | ((t >> 7) & 2);
    (m, Class::from_bits(c))
}

/// Whether `b` starts like a STUN message: the top two bits are zero and
/// the magic cookie is in place. Use it to tell STUN apart from other
/// traffic on the same port. It reads at most 8 bytes and needs at least 8.
pub fn is_stun(b: &[u8]) -> bool {
    b.first().is_some_and(|first| first & 0xc0 == 0) && be32(b, 4) == Some(MAGIC_COOKIE)
}

/// One attribute. Types this module reads become their own variant. Every
/// other type stays as raw bytes in [`Attribute::Other`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Attribute {
    /// MAPPED-ADDRESS: an address in the clear. Old servers sent it in
    /// place of XOR-MAPPED-ADDRESS. On the wire an address is only an IP
    /// and a port. The writer refuses nonzero IPv6 flow labels and scope
    /// IDs. A reader sets both
    /// to zero. The same holds for the other address variants.
    MappedAddress(SocketAddr),
    /// XOR-MAPPED-ADDRESS: the address the server saw the request come
    /// from. On the wire it is XORed with the magic cookie and transaction
    /// ID, so NATs that rewrite addresses in packets leave it alone. Here
    /// it is the plain address.
    XorMappedAddress(SocketAddr),
    /// ALTERNATE-SERVER: another server to try, sent with error 300.
    AlternateServer(SocketAddr),
    /// USERNAME. The parser and writer accept up to [`MAX_TEXT`] bytes.
    Username(String),
    /// REALM. The parser and writer accept up to [`MAX_TEXT`] bytes.
    Realm(String),
    /// NONCE, with the same limits as REALM.
    Nonce(String),
    /// SOFTWARE: the sender's name and version, with the same limits as
    /// REALM.
    Software(String),
    /// ERROR-CODE: a code from 300 to 699 and a reason phrase with the same
    /// limits as REALM.
    ErrorCode {
        /// The code: the hundreds digit is its class, 3 to 6.
        code: u16,
        /// Words for people to read.
        reason: String,
    },
    /// UNKNOWN-ATTRIBUTES: the comprehension-required types a server did
    /// not know, sent with error 420.
    UnknownAttributes(Vec<u16>),
    /// Any other attribute, such as MESSAGE-INTEGRITY, kept as it came
    /// without its padding.
    Other {
        /// The attribute type. A parser never puts a type with its own
        /// variant here, nor FINGERPRINT.
        typ: u16,
        /// The value, without padding.
        value: Vec<u8>,
    },
}

impl Attribute {
    /// The attribute's type number.
    pub fn typ(&self) -> u16 {
        match self {
            Attribute::MappedAddress(_) => attr::MAPPED_ADDRESS,
            Attribute::XorMappedAddress(_) => attr::XOR_MAPPED_ADDRESS,
            Attribute::AlternateServer(_) => attr::ALTERNATE_SERVER,
            Attribute::Username(_) => attr::USERNAME,
            Attribute::Realm(_) => attr::REALM,
            Attribute::Nonce(_) => attr::NONCE,
            Attribute::Software(_) => attr::SOFTWARE,
            Attribute::ErrorCode { .. } => attr::ERROR_CODE,
            Attribute::UnknownAttributes(_) => attr::UNKNOWN_ATTRIBUTES,
            Attribute::Other { typ, .. } => *typ,
        }
    }

    /// Reads one attribute's value. `transaction` is the message's, needed
    /// to undo the XOR in XOR-MAPPED-ADDRESS. FINGERPRINT is not read here,
    /// since it depends on the bytes before it; it comes back as an error.
    /// A value longer than [`MAX_VALUE`], which no message can hold, is
    /// refused before anything is copied.
    pub fn parse(typ: u16, value: &[u8], transaction: &[u8; 12]) -> Result<Attribute, Error> {
        let bad = || Error::AttributeValue {
            typ,
            len: value.len(),
        };
        if value.len() > MAX_VALUE {
            return Err(bad());
        }
        match typ {
            attr::MAPPED_ADDRESS => Ok(Attribute::MappedAddress(read_address(typ, value, None)?)),
            attr::ALTERNATE_SERVER => {
                Ok(Attribute::AlternateServer(read_address(typ, value, None)?))
            }
            attr::XOR_MAPPED_ADDRESS => Ok(Attribute::XorMappedAddress(read_address(
                typ,
                value,
                Some(transaction),
            )?)),
            attr::USERNAME => Ok(Attribute::Username(read_text(typ, value, MAX_TEXT)?)),
            attr::REALM => Ok(Attribute::Realm(read_text(typ, value, MAX_TEXT)?)),
            attr::NONCE => Ok(Attribute::Nonce(read_text(typ, value, MAX_TEXT)?)),
            attr::SOFTWARE => Ok(Attribute::Software(read_text(typ, value, MAX_TEXT)?)),
            attr::ERROR_CODE => {
                let [_, _, class_byte, number_byte, reason @ ..] = value else {
                    return Err(bad());
                };
                let class = u16::from(class_byte & 0x07);
                let number = u16::from(*number_byte);
                if !(3..=6).contains(&class) || number > 99 {
                    return Err(Error::ErrorCode {
                        class: class_byte & 0x07,
                        number: *number_byte,
                    });
                }
                let reason = read_text(typ, reason, MAX_TEXT)?;
                Ok(Attribute::ErrorCode {
                    code: class * 100 + number,
                    reason,
                })
            }
            attr::UNKNOWN_ATTRIBUTES => {
                if !value.len().is_multiple_of(2) {
                    return Err(bad());
                }
                Ok(Attribute::UnknownAttributes(
                    value
                        .as_chunks::<2>()
                        .0
                        .iter()
                        .filter_map(|c| be16(c, 0))
                        .collect(),
                ))
            }
            attr::FINGERPRINT => Err(Error::FingerprintNotLast),
            _ if !integrity_length_ok(typ, value.len()) => Err(bad()),
            _ => Ok(Attribute::Other {
                typ,
                value: value.to_vec(),
            }),
        }
    }

    // Each allocation is bounded by MAX_VALUE. Text uses the parser's
    // limit so every parsed message can be written without changing it.
    fn value(&self, transaction: &[u8; 12]) -> Result<Vec<u8>, Error> {
        let bad = Error::Unwritable { typ: self.typ() };
        match self {
            Attribute::MappedAddress(a)
            | Attribute::XorMappedAddress(a)
            | Attribute::AlternateServer(a) => {
                if let SocketAddr::V6(a) = a
                    && (a.flowinfo() != 0 || a.scope_id() != 0)
                {
                    return Err(bad);
                }
            }
            Attribute::Username(s)
            | Attribute::Realm(s)
            | Attribute::Nonce(s)
            | Attribute::Software(s) => {
                return if s.len() <= MAX_TEXT {
                    Ok(s.as_bytes().to_vec())
                } else {
                    Err(bad)
                };
            }
            Attribute::ErrorCode { code, reason } => {
                if !(300..=699).contains(code) || reason.len() > MAX_TEXT {
                    return Err(bad);
                }
                let mut value = vec![0, 0, (code / 100) as u8, (code % 100) as u8];
                value.extend_from_slice(reason.as_bytes());
                return Ok(value);
            }
            Attribute::UnknownAttributes(types) if types.len() > MAX_VALUE / 2 => return Err(bad),
            Attribute::Other { value, .. } if value.len() > MAX_VALUE => return Err(bad),
            _ => {}
        }
        Ok(match self {
            Attribute::MappedAddress(a) | Attribute::AlternateServer(a) => write_address(*a, None),
            Attribute::XorMappedAddress(a) => write_address(*a, Some(transaction)),
            Attribute::UnknownAttributes(types) => {
                types.iter().flat_map(|t| t.to_be_bytes()).collect()
            }
            Attribute::Other { typ, value } => {
                if is_known(*typ) || !integrity_length_ok(*typ, value.len()) {
                    return Err(bad);
                }
                value.clone()
            }
            _ => return Err(bad),
        })
    }
}

/// One STUN message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Message {
    /// The method, 12 bits. Higher bits are refused by the writer.
    pub method: u16,
    /// The class.
    pub class: Class,
    /// The 96-bit transaction ID. A request's ID is copied into its
    /// response, so the client can match them.
    pub transaction: [u8; 12],
    /// The attributes in order, without FINGERPRINT.
    pub attributes: Vec<Attribute>,
    /// Whether the message ends with a FINGERPRINT. A parser sets it only
    /// when the fingerprint was correct. A writer computes the value.
    pub fingerprint: bool,
}

/// Why bytes are not a STUN message, or a message cannot be written
/// without changing its fields.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Fewer bytes than the header, or than the header's length says.
    Truncated,
    /// More bytes than the header's length says. A UDP datagram holds
    /// exactly one message.
    TrailingBytes(usize),
    /// The first byte's top two bits were not zero, so this is not STUN.
    TopBits(u8),
    /// The length field was not a multiple of 4.
    Length(u16),
    /// Bytes 4 to 7 were not the magic cookie.
    MagicCookie(u32),
    /// An attribute's header or value ran past the end of the message.
    AttributeTruncated {
        /// The attribute's type.
        typ: u16,
    },
    /// The message held more than [`MAX_ATTRIBUTES`] attributes. A writer
    /// counts FINGERPRINT too.
    TooManyAttributes,
    /// An attribute's value had a length its type does not allow.
    AttributeValue {
        /// The attribute's type.
        typ: u16,
        /// The value's length.
        len: usize,
    },
    /// An address attribute named a family other than IPv4 (1) or IPv6 (2).
    /// Only [`Attribute::parse`] returns it: [`Message::parse`] skips such
    /// an attribute, since RFC 8489 says to ignore it.
    AddressFamily(u8),
    /// Text that was not UTF-8, or longer than [`MAX_TEXT`] bytes.
    Text {
        /// The attribute's type.
        typ: u16,
    },
    /// An ERROR-CODE whose class was not 3 to 6, or whose number was over
    /// 99.
    ErrorCode {
        /// The class field, the hundreds digit.
        class: u8,
        /// The number field, the last two digits.
        number: u8,
    },
    /// A FINGERPRINT that was not the last attribute.
    FingerprintNotLast,
    /// A FINGERPRINT whose value did not match the message.
    Fingerprint {
        /// The value the message's bytes give.
        expected: u32,
        /// The value the message carried.
        found: u32,
    },
    /// The method has bits outside the 12-bit field.
    Method(u16),
    /// The encoded attributes, including FINGERPRINT, exceed [`MAX_BODY`].
    BodyTooLong,
    /// An attribute cannot be read back as the same value.
    ///
    /// This includes invalid lengths, text over [`MAX_TEXT`], invalid error
    /// codes, and nonzero IPv6 flow labels or scope IDs. It also includes
    /// known types stored in [`Attribute::Other`] and attributes the parser
    /// would ignore after an integrity attribute.
    Unwritable {
        /// The attribute's type.
        typ: u16,
    },
}

impl Error {
    /// Whether the error is in the header, so a byte stream holding it
    /// cannot be split into messages any further. Other errors are in one
    /// message's attributes, and the messages after it can still be read.
    pub fn is_framing(&self) -> bool {
        matches!(
            self,
            Error::TopBits(_) | Error::Length(_) | Error::MagicCookie(_)
        )
    }
}

fictionet::error_display!(Error, f, {
    Error::Truncated => f.write_str("message cut short"),
    Error::TrailingBytes(n) => write!(f, "{n} bytes after the message"),
    Error::TopBits(b) => {
        write!(f, "first byte {b:#04x} has its top bits set, not STUN")
    }
    Error::Length(n) => write!(f, "message length {n} is not a multiple of 4"),
    Error::MagicCookie(c) => write!(f, "magic cookie {c:#010x}, not 0x2112a442"),
    Error::AttributeTruncated { typ } => {
        write!(f, "attribute {typ:#06x} runs past the message")
    }
    Error::TooManyAttributes => write!(f, "more than {MAX_ATTRIBUTES} attributes"),
    Error::AttributeValue { typ, len } => {
        write!(f, "attribute {typ:#06x} has a bad length {len}")
    }
    Error::AddressFamily(fam) => write!(f, "address family {fam}, not 1 or 2"),
    Error::Text { typ } => {
        write!(f, "attribute {typ:#06x} is not UTF-8 or is too long")
    }
    Error::ErrorCode { class, number } => {
        write!(f, "error code class {class} number {number}")
    }
    Error::FingerprintNotLast => f.write_str("FINGERPRINT is not the last attribute"),
    Error::Fingerprint { expected, found } => {
        write!(
            f,
            "FINGERPRINT {found:#010x}, the message gives {expected:#010x}"
        )
    }
    Error::Method(method) => write!(f, "method {method:#06x} exceeds 12 bits"),
    Error::BodyTooLong => write!(f, "message body exceeds {MAX_BODY} bytes"),
    Error::Unwritable { typ } => {
        write!(
            f,
            "value cannot be written without changing it: attribute {typ:#06x}"
        )
    }
});

impl Message {
    /// A message with no attributes and no FINGERPRINT.
    pub fn new(method: u16, class: Class, transaction: [u8; 12]) -> Message {
        Message {
            method: method & 0x0fff,
            class,
            transaction,
            attributes: Vec::new(),
            fingerprint: false,
        }
    }

    /// A Binding request with no attributes.
    pub fn binding_request(transaction: [u8; 12]) -> Message {
        Message::new(method::BINDING, Class::Request, transaction)
    }

    /// Reads one whole message, such as a UDP datagram. `b` must hold
    /// exactly the message.
    ///
    /// Some attributes are skipped, as RFC 8489 says a receiver ignores
    /// them, and do not appear in [`Message::attributes`]: an address
    /// attribute with a family other than IPv4 or IPv6, and everything
    /// after MESSAGE-INTEGRITY except MESSAGE-INTEGRITY-SHA256 and
    /// FINGERPRINT, and everything but FINGERPRINT after a
    /// MESSAGE-INTEGRITY-SHA256.
    pub fn parse(b: &[u8]) -> Result<Message, Error> {
        let total = match header(b)? {
            Some(n) => n,
            None => return Err(Error::Truncated),
        };
        if b.len() > total {
            return Err(Error::TrailingBytes(b.len() - total));
        }
        let (method, class) = split_type(be16(b, 0).ok_or(Error::Truncated)?);
        let mut transaction = [0u8; 12];
        transaction.copy_from_slice(b.get(8..HEADER_LEN).ok_or(Error::Truncated)?);
        let mut attributes = Vec::new();
        let mut fingerprint = false;
        let mut integrity = Integrity::None;
        let mut at = HEADER_LEN;
        let mut count = 0usize;
        while at < total {
            let tail = b
                .get(at..total)
                .ok_or(Error::AttributeTruncated { typ: 0 })?;
            let [hi, lo, len_hi, len_lo, rest @ ..] = tail else {
                return Err(Error::AttributeTruncated { typ: 0 });
            };
            let typ = u16::from_be_bytes([*hi, *lo]);
            let len = usize::from(u16::from_be_bytes([*len_hi, *len_lo]));
            let value = rest.get(..len).ok_or(Error::AttributeTruncated { typ })?;
            count += 1;
            if count > MAX_ATTRIBUTES {
                return Err(Error::TooManyAttributes);
            }
            // Offsets stay multiples of 4 and the body is one, so the
            // padding always fits once the value does.
            let next = at
                .checked_add(4)
                .and_then(|n| n.checked_add(padded(len)))
                .filter(|&n| n <= total)
                .ok_or(Error::AttributeTruncated { typ })?;
            if typ == attr::FINGERPRINT {
                if next != total {
                    return Err(Error::FingerprintNotLast);
                }
                if len != 4 {
                    return Err(Error::AttributeValue { typ, len });
                }
                let expected = crc32(b.get(..at).ok_or(Error::Truncated)?) ^ FINGERPRINT_XOR;
                let found = be32(value, 0).ok_or(Error::AttributeValue { typ, len })?;
                if expected != found {
                    return Err(Error::Fingerprint { expected, found });
                }
                fingerprint = true;
            } else if integrity_keeps(&mut integrity, typ) {
                match Attribute::parse(typ, value, &transaction) {
                    Ok(a) => attributes.push(a),
                    // An address family this module does not know is
                    // ignored (RFC 8489, section 6.3.3).
                    Err(Error::AddressFamily(_)) => {}
                    Err(e) => return Err(e),
                }
            }
            at = next;
        }
        Ok(Message {
            method,
            class,
            transaction,
            attributes,
            fingerprint,
        })
    }

    /// The first attribute of type `typ`. RFC 8489 says a receiver reads
    /// only the first of each type.
    pub fn get(&self, typ: u16) -> Option<&Attribute> {
        self.attributes.iter().find(|a| a.typ() == typ)
    }

    /// The first XOR-MAPPED-ADDRESS.
    pub fn xor_mapped_address(&self) -> Option<SocketAddr> {
        match self.get(attr::XOR_MAPPED_ADDRESS) {
            Some(Attribute::XorMappedAddress(a)) => Some(*a),
            _ => None,
        }
    }

    /// The first MAPPED-ADDRESS.
    pub fn mapped_address(&self) -> Option<SocketAddr> {
        match self.get(attr::MAPPED_ADDRESS) {
            Some(Attribute::MappedAddress(a)) => Some(*a),
            _ => None,
        }
    }

    /// The first ERROR-CODE: the code and its reason phrase.
    pub fn error_code(&self) -> Option<(u16, &str)> {
        match self.get(attr::ERROR_CODE) {
            Some(Attribute::ErrorCode { code, reason }) => Some((*code, reason)),
            _ => None,
        }
    }

    /// The first SOFTWARE.
    pub fn software(&self) -> Option<&str> {
        match self.get(attr::SOFTWARE) {
            Some(Attribute::Software(s)) => Some(s),
            _ => None,
        }
    }

    /// The first USERNAME.
    pub fn username(&self) -> Option<&str> {
        match self.get(attr::USERNAME) {
            Some(Attribute::Username(s)) => Some(s),
            _ => None,
        }
    }

    /// The first REALM.
    pub fn realm(&self) -> Option<&str> {
        match self.get(attr::REALM) {
            Some(Attribute::Realm(s)) => Some(s),
            _ => None,
        }
    }

    /// The first NONCE.
    pub fn nonce(&self) -> Option<&str> {
        match self.get(attr::NONCE) {
            Some(Attribute::Nonce(s)) => Some(s),
            _ => None,
        }
    }

    /// The first ALTERNATE-SERVER.
    pub fn alternate_server(&self) -> Option<SocketAddr> {
        match self.get(attr::ALTERNATE_SERVER) {
            Some(Attribute::AlternateServer(a)) => Some(*a),
            _ => None,
        }
    }

    /// The types in the first UNKNOWN-ATTRIBUTES, as a server listed them
    /// in a 420 error response.
    pub fn unknown_attributes(&self) -> Option<&[u16]> {
        match self.get(attr::UNKNOWN_ATTRIBUTES) {
            Some(Attribute::UnknownAttributes(t)) => Some(t),
            _ => None,
        }
    }

    /// The comprehension-required types (below `0x8000`) this module does
    /// not read, in the order they first appear, each once. These are the
    /// [`Attribute::Other`] types below `0x8000`, and they include
    /// MESSAGE-INTEGRITY and MESSAGE-INTEGRITY-SHA256: world code that
    /// checks them should drop those types from the list.
    pub fn unknown_comprehension_required(&self) -> Vec<u16> {
        let mut out: Vec<u16> = Vec::new();
        for a in &self.attributes {
            if let Attribute::Other { typ, .. } = a
                && *typ < attr::OPTIONAL_START
                && !out.contains(typ)
            {
                out.push(*typ);
            }
        }
        out
    }

    /// A success response to this message, with the same method and
    /// transaction ID, holding `source` in an XOR-MAPPED-ADDRESS. It has a
    /// FINGERPRINT if this message had one.
    /// The source address is kept as given. IPv6 scope IDs and flow labels
    /// have no wire form. Clear them before calling this method, including
    /// the scope ID of a link-local address, or the writer returns
    /// [`Error::Unwritable`].
    pub fn success_response(&self, source: SocketAddr) -> Message {
        let mut m = Message::new(self.method, Class::SuccessResponse, self.transaction);
        m.attributes.push(Attribute::XorMappedAddress(source));
        m.fingerprint = self.fingerprint;
        m
    }

    /// Whether text attributes meet RFC 8489's sending length limits.
    /// USERNAME must be shorter than 509 bytes. REALM, NONCE, SOFTWARE,
    /// and the ERROR-CODE reason must be shorter than 128 characters.
    /// See RFC 8489 sections 14.3, 14.8, 14.9, 14.10, and 14.14.
    /// This checks only text lengths. It does not check text preparation,
    /// grammar, or whether [`Wire::write`] will succeed.
    /// The writer preserves the parser's larger [`MAX_TEXT`] limit.
    pub fn within_sending_limits(&self) -> bool {
        self.attributes.iter().all(|attribute| match attribute {
            Attribute::Username(text) => text.len() < 509,
            Attribute::Realm(text)
            | Attribute::Nonce(text)
            | Attribute::Software(text)
            | Attribute::ErrorCode { reason: text, .. } => text.chars().take(128).count() < 128,
            _ => true,
        })
    }

    /// An error response to this message, with the same method and
    /// transaction ID, holding an ERROR-CODE with `code` and its
    /// [`reason_phrase`]. It has a FINGERPRINT if this message had one.
    pub fn error_response(&self, code: u16) -> Message {
        let mut m = Message::new(self.method, Class::ErrorResponse, self.transaction);
        m.attributes.push(Attribute::ErrorCode {
            code,
            reason: reason_phrase(code).to_string(),
        });
        m.fingerprint = self.fingerprint;
        m
    }
}

impl codec::Wire for Message {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one complete datagram. Short input returns [`Error::Truncated`];
    /// extra bytes return [`Error::TrailingBytes`]. Invalid header bits,
    /// body alignment, or cookie return [`Error::TopBits`], [`Error::Length`],
    /// or [`Error::MagicCookie`]. Attribute bounds and values return
    /// [`Error::AttributeTruncated`], [`Error::TooManyAttributes`],
    /// [`Error::AttributeValue`], [`Error::Text`], or [`Error::ErrorCode`].
    /// A misplaced or incorrect fingerprint returns [`Error::FingerprintNotLast`]
    /// or [`Error::Fingerprint`].
    ///
    /// Unknown address families are skipped. After MESSAGE-INTEGRITY only
    /// MESSAGE-INTEGRITY-SHA256 and FINGERPRINT remain; after SHA256 only
    /// FINGERPRINT remains. Skipped attributes do not appear in the value.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        Message::parse(bytes)
    }

    /// Appends a message with zero padding and a recomputed fingerprint.
    /// A method over 12 bits returns [`Error::Method`]. Attribute count
    /// and body size limits return [`Error::TooManyAttributes`] and
    /// [`Error::BodyTooLong`]. Attributes that exceed their field limits,
    /// alias another variant, lose IPv6 scope or flow information, or would
    /// be ignored after integrity return [`Error::Unwritable`].
    /// Errors leave `out` unchanged. Temporary buffers are bounded by
    /// [`MAX_MESSAGE`] and [`MAX_VALUE`]. Integrity values remain raw bytes;
    /// callers must compute them for the bytes they send. The caller bounds
    /// `out` across repeated writes.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.method > 0x0fff {
            return Err(Error::Method(self.method));
        }
        let reserve = if self.fingerprint { 8 } else { 0 };
        if self.attributes.len() > MAX_ATTRIBUTES - usize::from(self.fingerprint) {
            return Err(Error::TooManyAttributes);
        }
        let mut body = Vec::new();
        let mut integrity = Integrity::None;
        for attribute in &self.attributes {
            let typ = attribute.typ();
            if !integrity_keeps(&mut integrity, typ) {
                return Err(Error::Unwritable { typ });
            }
            let value = attribute.value(&self.transaction)?;
            let end = body
                .len()
                .checked_add(4)
                .and_then(|n| n.checked_add(padded(value.len())))
                .filter(|&n| n <= MAX_BODY - reserve)
                .ok_or(Error::BodyTooLong)?;
            let len = u16::try_from(value.len()).map_err(|_| Error::Unwritable { typ })?;
            body.extend_from_slice(&typ.to_be_bytes());
            body.extend_from_slice(&len.to_be_bytes());
            body.extend_from_slice(&value);
            body.resize(end, 0);
        }
        let body_len = body.len().checked_add(reserve).ok_or(Error::BodyTooLong)?;
        let total = HEADER_LEN
            .checked_add(body_len)
            .filter(|&n| n <= MAX_MESSAGE)
            .ok_or(Error::BodyTooLong)?;
        let length = u16::try_from(body_len).map_err(|_| Error::BodyTooLong)?;
        let mut frame = Vec::with_capacity(total);
        frame.extend_from_slice(&message_type(self.method, self.class).to_be_bytes());
        frame.extend_from_slice(&length.to_be_bytes());
        frame.extend_from_slice(&MAGIC_COOKIE.to_be_bytes());
        frame.extend_from_slice(&self.transaction);
        frame.extend_from_slice(&body);
        if self.fingerprint {
            let crc = crc32(&frame) ^ FINGERPRINT_XOR;
            frame.extend_from_slice(&attr::FINGERPRINT.to_be_bytes());
            frame.extend_from_slice(&4u16.to_be_bytes());
            frame.extend_from_slice(&crc.to_be_bytes());
        }
        out.extend_from_slice(&frame);
        Ok(())
    }
}

/// Answers a request the way a plain STUN server does. `source` is the
/// address the request came from, as the world's socket saw it.
///
/// It returns `None` for indications and responses, which get no answer,
/// and for a request for any method but Binding, which RFC 8489 (section
/// 6.3) says a server silently discards. A Binding request with
/// comprehension-required attributes this module does not read gets error
/// 420 with UNKNOWN-ATTRIBUTES. Any other Binding request gets a success
/// response with `source` in an XOR-MAPPED-ADDRESS.
/// Clear IPv6 scope IDs and flow labels as described on [`Message::success_response`].
pub fn answer_binding(request: &Message, source: SocketAddr) -> Option<Message> {
    if request.class != Class::Request || request.method != method::BINDING {
        return None;
    }
    let unknown = request.unknown_comprehension_required();
    if !unknown.is_empty() {
        let mut m = request.error_response(code::UNKNOWN_ATTRIBUTE);
        m.attributes.push(Attribute::UnknownAttributes(unknown));
        return Some(m);
    }
    Some(request.success_response(source))
}

/// One bounded message's bytes, with only its framing checked.
///
/// [`codec::Frames<Frame>`] yields this type. The bytes include the header,
/// attributes and original padding. [`Wire::write`] copies them unchanged
/// after checking the framing. Use [`Message::parse`] on `.0` to check and
/// interpret attributes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame(pub Vec<u8>);

impl Wire for Frame {
    type ParseError = Error;
    type WriteError = Error;
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        match Self::parse_prefix(bytes, &Self::default_limit())? {
            Some((frame, used)) if used == bytes.len() => Ok(frame),
            Some((_, used)) => Err(Error::TrailingBytes(bytes.len() - used)),
            None => Err(Error::Truncated),
        }
    }
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        Self::parse(&self.0)?;
        out.extend_from_slice(&self.0);
        Ok(())
    }
}

fictionet::prefixed! {
    /// Frames one STUN message and yields a byte-preserving [`Frame`].
    /// Partial input needs more bytes, including at EOF. The stream reports truncation.
    Frame => (Frame, Error, ());
    name = "STUN";
    default {}
    capacity(_) { MAX_MESSAGE }
    fn parse_prefix(input: &[u8], _: &Self::Limit) -> Result<Option<(Self::Item, usize)>, Error> {
        Ok(header(input)?.map(|total| (Frame(input[..total].to_vec()), total)))
    }
}

/// Checks as much of a header as `b` holds, in byte order: the top bits,
/// the length, then the cookie. It returns the whole message's length once
/// the header is there, and `None` while it is not.
fn header(b: &[u8]) -> Result<Option<usize>, Error> {
    if let Some(&first) = b.first()
        && first & 0xc0 != 0
    {
        return Err(Error::TopBits(first));
    }
    let Some(length) = be16(b, 2) else {
        return Ok(None);
    };
    if !length.is_multiple_of(4) {
        return Err(Error::Length(length));
    }
    let Some(cookie) = be32(b, 4) else {
        return Ok(None);
    };
    if cookie != MAGIC_COOKIE {
        return Err(Error::MagicCookie(cookie));
    }
    let total = HEADER_LEN
        .checked_add(usize::from(length))
        .ok_or(Error::Length(length))?;
    if b.len() < total {
        return Ok(None);
    }
    Ok(Some(total))
}

/// Whether the parser gives `typ` its own variant or handles it itself.
fn is_known(typ: u16) -> bool {
    matches!(
        typ,
        attr::MAPPED_ADDRESS
            | attr::XOR_MAPPED_ADDRESS
            | attr::ALTERNATE_SERVER
            | attr::USERNAME
            | attr::REALM
            | attr::NONCE
            | attr::SOFTWARE
            | attr::ERROR_CODE
            | attr::UNKNOWN_ATTRIBUTES
            | attr::FINGERPRINT
    )
}

/// The XOR key for an address: the cookie, then the transaction ID.
fn xor_key(transaction: &[u8; 12]) -> [u8; 16] {
    let mut key = [0u8; 16];
    for (out, byte) in key
        .iter_mut()
        .zip(MAGIC_COOKIE.to_be_bytes().iter().chain(transaction))
    {
        *out = *byte;
    }
    key
}

fn read_address(typ: u16, v: &[u8], xor: Option<&[u8; 12]>) -> Result<SocketAddr, Error> {
    let bad = || Error::AttributeValue { typ, len: v.len() };
    let [_, family, hi, lo, address @ ..] = v else {
        return Err(bad());
    };
    let key = xor.map(xor_key).unwrap_or([0; 16]);
    let port = u16::from_be_bytes([*hi, *lo]) ^ be16(&key, 0).ok_or_else(bad)?;
    match *family {
        1 => {
            if v.len() != 8 {
                return Err(Error::AttributeValue { typ, len: v.len() });
            }
            let mut ip = [0u8; 4];
            for ((out, byte), mask) in ip.iter_mut().zip(address).zip(key) {
                *out = byte ^ mask;
            }
            Ok(SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::from(ip), port)))
        }
        2 => {
            if v.len() != 20 {
                return Err(Error::AttributeValue { typ, len: v.len() });
            }
            let mut ip = [0u8; 16];
            for ((out, byte), mask) in ip.iter_mut().zip(address).zip(key) {
                *out = byte ^ mask;
            }
            Ok(SocketAddr::V6(SocketAddrV6::new(
                Ipv6Addr::from(ip),
                port,
                0,
                0,
            )))
        }
        f => Err(Error::AddressFamily(f)),
    }
}

/// An address value. The IPv6 flow label and scope are not sent.
fn write_address(a: SocketAddr, xor: Option<&[u8; 12]>) -> Vec<u8> {
    let key = xor.map(xor_key).unwrap_or([0; 16]);
    let port = a.port() ^ be16(&key, 0).unwrap_or_default();
    let (family, ip): (u8, Vec<u8>) = match a.ip() {
        IpAddr::V4(ip) => (1, ip.octets().to_vec()),
        IpAddr::V6(ip) => (2, ip.octets().to_vec()),
    };
    let mut v = vec![0, family];
    v.extend_from_slice(&port.to_be_bytes());
    v.extend(ip.iter().zip(key.iter()).map(|(b, k)| b ^ k));
    v
}

fn read_text(typ: u16, v: &[u8], max: usize) -> Result<String, Error> {
    if v.len() > max {
        return Err(Error::Text { typ });
    }
    match core::str::from_utf8(v) {
        Ok(s) => Ok(s.to_string()),
        Err(_) => Err(Error::Text { typ }),
    }
}

/// Whether a value of `len` bytes is allowed for `typ`, as far as the
/// integrity attributes go: MESSAGE-INTEGRITY is an HMAC-SHA1, 20 bytes,
/// and MESSAGE-INTEGRITY-SHA256 is 16 to 32 bytes, a multiple of 4.
fn integrity_length_ok(typ: u16, len: usize) -> bool {
    match typ {
        attr::MESSAGE_INTEGRITY => len == 20,
        attr::MESSAGE_INTEGRITY_SHA256 => (16..=32).contains(&len) && len.is_multiple_of(4),
        _ => true,
    }
}

/// Whether an attribute of type `typ` is read, given what came before it.
/// RFC 8489, sections 14.5 and 14.6: after MESSAGE-INTEGRITY only
/// MESSAGE-INTEGRITY-SHA256 (and FINGERPRINT) are read, and after any
/// MESSAGE-INTEGRITY-SHA256 only FINGERPRINT is. `state` tracks the last
/// of the two that was read.
fn integrity_keeps(state: &mut Integrity, typ: u16) -> bool {
    let keep = match *state {
        Integrity::None => true,
        Integrity::Sha1 => typ == attr::MESSAGE_INTEGRITY_SHA256,
        Integrity::Sha256 => false,
    };
    if keep {
        match typ {
            attr::MESSAGE_INTEGRITY => *state = Integrity::Sha1,
            attr::MESSAGE_INTEGRITY_SHA256 => *state = Integrity::Sha256,
            _ => {}
        }
    }
    keep
}

/// Which integrity attribute a message has shown so far.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Integrity {
    None,
    Sha1,
    Sha256,
}

