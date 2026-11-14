//! RADIUS: reading and writing packets and attributes, with no I/O.
//!
//! `Packet` implements `Wire` and supports `codec::Frames<Packet>` for TCP
//! framing. There is no authentication session, server layer, or cryptography.
//! Authenticators and hidden passwords remain the caller's responsibility.
//!
//! RADIUS is how network equipment asks a central server whether a user
//! may connect. A Wi-Fi access point, VPN gateway or switch (the NAS, for
//! network access server) sends an Access-Request over UDP to port 1812,
//! and the server answers Access-Accept, Access-Reject or
//! Access-Challenge. The NAS then reports each session's start, progress
//! and end in Accounting-Requests to port 1813. A server can also reach
//! back to the NAS on port 3799, to change a session's settings
//! (CoA-Request) or end it (Disconnect-Request). Every packet is a
//! 20-byte header (code, identifier, length and a 16-byte authenticator)
//! followed by attributes, each a type, a length and a value.
//!
//! This module follows RFC 2865 for packets and the base attributes,
//! RFC 2866 for accounting, RFC 5176 for CoA and Disconnect messages, and
//! RFC 6929 for the extended and long extended attributes, TLVs and
//! extended vendor-specific attributes. Its dictionary holds every
//! standard attribute from 1 to 101, and it reads the data types of RFC
//! 6572 and RFC 8044. RFC 6613 and RFC 6614 carry the same packets
//! over TCP and TLS. [`Stream<codec::Frames<Packet>>`](fictionet::stdlib::codec::Stream) reads those streams.
//!
//! Nothing here reads a socket, and nothing here does cryptography. A
//! world that plays a RADIUS server gives each datagram's bytes to
//! [`Packet::parse_datagram`], reads the attributes it cares about, builds the
//! answer with [`Packet::reply`], and sends back the bytes of
//! [`Packet::to_bytes`]. The authenticators, the Message-Authenticator
//! attribute and the hiding of User-Password and Tunnel-Password all use
//! MD5 and the shared secret, so they are left to the caller. Hidden
//! values stay as the bytes on the wire. The docs of [`Packet::reply`]
//! say which bytes each authenticator is taken over.
//!
//! A packet whose attributes do not fit its length is refused
//! whole, as RFC 2865 asks. A single attribute whose value does not fit
//! its type is only an error when that value is read, so a world can
//! skip attributes it does not use, as RFC 6929 asks. Every writer
//! refuses what its reader would refuse: it returns `None` or
//! [`Error::Unwritable`] rather than cut a value or leave an attribute out.
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::protocols::radius::{attr, enum_name, Code, Packet, Value};
//!
//! // An Accounting-Request: a session for "bob" has started.
//! let mut bytes = vec![4, 7, 0, 36];
//! bytes.extend_from_slice(&[0; 16]); // the authenticator
//! bytes.extend_from_slice(&[40, 6, 0, 0, 0, 1]); // Acct-Status-Type = Start
//! bytes.extend_from_slice(&[44, 5, b'a', b'b', b'c']); // Acct-Session-Id = "abc"
//! bytes.extend_from_slice(&[1, 5, b'b', b'o', b'b']); // User-Name = "bob"
//!
//! let request = Packet::parse_datagram(&bytes).unwrap();
//! assert_eq!(request.code, Code::AccountingRequest);
//! let status = request.get(attr::ACCT_STATUS_TYPE).unwrap().decode();
//! assert_eq!(status, Ok(Value::Enum(1)));
//! assert_eq!(enum_name(attr::ACCT_STATUS_TYPE, 1), Some("Start"));
//! let user = request.get(attr::USER_NAME).unwrap().decode();
//! assert_eq!(user, Ok(Value::Text("bob".to_string())));
//!
//! // The answer has the same identifier and no attributes. Its
//! // authenticator is still the request's, which is what the Response
//! // Authenticator's MD5 is taken over.
//! let reply = request.reply(Code::AccountingResponse);
//! let out = reply.to_bytes().unwrap();
//! assert_eq!(out[..4], [5, 7, 0, 20]);
//! assert_eq!(out[4..], [0; 16]);
//! ```

use std::net::{Ipv4Addr, Ipv6Addr};

use fictionet::stdlib::codec::Wire;

/// The UDP port RADIUS servers take Access-Requests on.
pub const AUTH_PORT: u16 = 1812;
/// The UDP port RADIUS servers take Accounting-Requests on.
pub const ACCT_PORT: u16 = 1813;
/// The UDP port a NAS takes CoA-Requests and Disconnect-Requests on
/// (RFC 5176).
pub const DYNAMIC_AUTH_PORT: u16 = 3799;
/// The TCP port RADIUS over TLS listens on (RFC 6614).
pub const RADSEC_PORT: u16 = 2083;
/// The length of the header: code, identifier, length and authenticator.
pub const HEADER_LEN: usize = 20;
/// The length of the authenticator.
pub const AUTHENTICATOR_LEN: usize = 16;
/// The longest packet, header included (RFC 2865, section 3).
pub const MAX_PACKET: usize = 4096;
/// The longest value one attribute can carry: 255 less the type and
/// length bytes.
pub const MAX_VALUE: usize = 253;
/// The longest value an extended attribute (types 241 to 244) can carry
/// after its Extended-Type byte.
pub const MAX_EXTENDED_VALUE: usize = MAX_VALUE - 1;
/// The longest piece of a value one long extended attribute (types 245
/// and 246) can carry after its Extended-Type and flags bytes.
pub const MAX_LONG_FRAGMENT: usize = MAX_VALUE - 2;
/// The longest value a long extended attribute can carry once its
/// fragments are joined. Every fragment must fit in one packet, so this
/// is the room a packet has after its header, less the 4 bytes each of
/// the 16 fragments spends on its own header.
pub const MAX_LONG_EXTENDED_VALUE: usize =
    MAX_PACKET - HEADER_LEN - 4 * (MAX_PACKET - HEADER_LEN).div_ceil(255);
/// The longest value [`Attribute::split`] spreads over attributes that
/// all fit in one packet: the room after the header, less the 2 bytes
/// each of the 16 attributes spends on its type and length.
pub const MAX_CONCAT_VALUE: usize =
    MAX_PACKET - HEADER_LEN - 2 * (MAX_PACKET - HEADER_LEN).div_ceil(255);
/// The most attributes a packet can hold: each takes at least 2 bytes.
pub const MAX_ATTRIBUTES: usize = (MAX_PACKET - HEADER_LEN) / 2;

/// The More flag in a long extended attribute's flags byte: more of the
/// value follows in another attribute.
pub const MORE_FLAG: u8 = 0x80;

/// A packet's code: what kind of message it is. Codes compare and hash
/// by number, so `Code::Other(1)` equals [`Code::AccessRequest`], which is
/// how a packet built with it reads back.
#[derive(Clone, Copy, Debug)]
pub enum Code {
    /// 1: a NAS asks whether a user may connect.
    AccessRequest,
    /// 2: the user may connect, with the settings in the attributes.
    AccessAccept,
    /// 3: the user may not connect.
    AccessReject,
    /// 4: a NAS reports a session's start, progress or end (RFC 2866).
    AccountingRequest,
    /// 5: the server has stored an Accounting-Request (RFC 2866).
    AccountingResponse,
    /// 11: the server needs more from the user, such as a one-time code.
    AccessChallenge,
    /// 12: a client asks whether the server is up (experimental, RFC 5997).
    StatusServer,
    /// 13: reserved for Status-Client (experimental).
    StatusClient,
    /// 40: a server asks a NAS to end a session (RFC 5176).
    DisconnectRequest,
    /// 41: the NAS ended the session.
    DisconnectAck,
    /// 42: the NAS did not end the session.
    DisconnectNak,
    /// 43: a server asks a NAS to change a session (RFC 5176).
    CoaRequest,
    /// 44: the NAS changed the session.
    CoaAck,
    /// 45: the NAS did not change the session.
    CoaNak,
    /// Any other code.
    Other(u8),
}

impl PartialEq for Code {
    fn eq(&self, other: &Code) -> bool {
        self.to_u8() == other.to_u8()
    }
}

impl Eq for Code {}

impl std::hash::Hash for Code {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.to_u8().hash(state);
    }
}

impl Code {
    /// The code's number.
    pub fn to_u8(self) -> u8 {
        match self {
            Code::AccessRequest => 1,
            Code::AccessAccept => 2,
            Code::AccessReject => 3,
            Code::AccountingRequest => 4,
            Code::AccountingResponse => 5,
            Code::AccessChallenge => 11,
            Code::StatusServer => 12,
            Code::StatusClient => 13,
            Code::DisconnectRequest => 40,
            Code::DisconnectAck => 41,
            Code::DisconnectNak => 42,
            Code::CoaRequest => 43,
            Code::CoaAck => 44,
            Code::CoaNak => 45,
            Code::Other(c) => c,
        }
    }

    /// The code for number `c`.
    pub fn from_u8(c: u8) -> Code {
        match c {
            1 => Code::AccessRequest,
            2 => Code::AccessAccept,
            3 => Code::AccessReject,
            4 => Code::AccountingRequest,
            5 => Code::AccountingResponse,
            11 => Code::AccessChallenge,
            12 => Code::StatusServer,
            13 => Code::StatusClient,
            40 => Code::DisconnectRequest,
            41 => Code::DisconnectAck,
            42 => Code::DisconnectNak,
            43 => Code::CoaRequest,
            44 => Code::CoaAck,
            45 => Code::CoaNak,
            c => Code::Other(c),
        }
    }

    /// The code's name as the RFCs write it, or `None` for a number
    /// with no name here.
    pub fn name(self) -> Option<&'static str> {
        Some(match Code::from_u8(self.to_u8()) {
            Code::AccessRequest => "Access-Request",
            Code::AccessAccept => "Access-Accept",
            Code::AccessReject => "Access-Reject",
            Code::AccountingRequest => "Accounting-Request",
            Code::AccountingResponse => "Accounting-Response",
            Code::AccessChallenge => "Access-Challenge",
            Code::StatusServer => "Status-Server",
            Code::StatusClient => "Status-Client",
            Code::DisconnectRequest => "Disconnect-Request",
            Code::DisconnectAck => "Disconnect-ACK",
            Code::DisconnectNak => "Disconnect-NAK",
            Code::CoaRequest => "CoA-Request",
            Code::CoaAck => "CoA-ACK",
            Code::CoaNak => "CoA-NAK",
            Code::Other(_) => return None,
        })
    }
}

/// One attribute as it sits in a packet: its type and its value's bytes.
/// Vendor-specific sub-attributes and TLVs inside a value use the same
/// shape.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Attribute {
    /// The attribute's type number, such as [`attr::USER_NAME`].
    pub kind: u8,
    /// The value's bytes. A value read from a packet is at most
    /// [`MAX_VALUE`] bytes long, and [`Packet::to_bytes`] refuses a
    /// packet holding a longer one.
    pub value: Vec<u8>,
}

impl Attribute {
    /// A standard attribute of type `kind` holding `value`'s bytes. It
    /// returns `None` unless [`Attribute::decode`] reads the result back
    /// as the same value: the value must be of the dictionary's data type
    /// for `kind` ([`DataType::String`] for a type it does not know), fit
    /// in [`MAX_VALUE`] bytes, and meet the attribute's own rules, such
    /// as CHAP-Password's 17 bytes. So an empty TLV list, an IPv4 prefix
    /// 0.0.0.0/0 (which would read back as 0.0.0.0/32) and a prefix with
    /// bits set past its length are all refused. A TLV or vendor
    /// sub-attribute is not in the standard space; make one with
    /// [`Attribute::from_value_as`].
    pub fn from_value(kind: u8, value: &Value) -> Option<Attribute> {
        let a = Attribute {
            kind,
            value: value.encode()?,
        };
        (a.decode().as_ref() == Ok(value)).then_some(a)
    }

    /// An attribute of type `kind` holding `value`'s bytes, for a TLV, a
    /// vendor sub-attribute or any other attribute whose type the caller
    /// knows. It returns `None` unless the bytes read back as the same
    /// value of `data_type`, as for [`Attribute::from_value`].
    pub fn from_value_as(kind: u8, data_type: DataType, value: &Value) -> Option<Attribute> {
        if data_type != value.data_type()
            && !(data_type == DataType::Concat && matches!(value, Value::String(_)))
        {
            return None;
        }
        Some(Attribute {
            kind,
            value: value.encode()?,
        })
    }

    /// Attributes of type `kind` that carry `data` between them, at most
    /// [`MAX_VALUE`] bytes each, as EAP-Message does for a long EAP
    /// packet. Empty data gives one empty attribute. It returns `None` if
    /// `data` is longer than [`MAX_CONCAT_VALUE`], since the attributes
    /// would not fit in one packet. Join them back with
    /// [`Packet::concat_consecutive`].
    pub fn split(kind: u8, data: &[u8]) -> Option<Vec<Attribute>> {
        if data.len() > MAX_CONCAT_VALUE {
            return None;
        }
        if data.is_empty() {
            return Some(vec![Attribute {
                kind,
                value: Vec::new(),
            }]);
        }
        Some(
            data.chunks(MAX_VALUE)
                .map(|c| Attribute {
                    kind,
                    value: c.to_vec(),
                })
                .collect(),
        )
    }

    /// What the dictionary knows about this attribute's type, if
    /// anything.
    pub fn info(&self) -> Option<&'static AttributeInfo> {
        lookup(self.kind)
    }

    /// The value, read as the dictionary's data type for this attribute.
    /// A type the dictionary does not know is read as
    /// [`DataType::String`]. The dictionary is the standard attribute
    /// space, so this is for attributes of a packet. A TLV or vendor
    /// sub-attribute has types of its own: read its value with
    /// [`Value::decode`] and the type its specification gives.
    ///
    /// Besides the data type, it checks the lengths and ranges RFC 2865
    /// and RFC 3579 set for single attributes. Text and strings in the
    /// dictionary may not be empty (EAP-Message may, for EAP-Start).
    /// User-Password is 16 to 128 bytes in steps of 16, CHAP-Password 17
    /// bytes, CHAP-Challenge 5 bytes or more, Message-Authenticator 16
    /// bytes, and Login-TCP-Port at most 65535.
    pub fn decode(&self) -> Result<Value, Error> {
        let data_type = self.info().map_or(DataType::String, |i| i.data_type);
        let value = Value::decode(data_type, &self.value)?;
        let n = self.value.len();
        let length_ok = match self.kind {
            attr::USER_PASSWORD => (16..=128).contains(&n) && n.is_multiple_of(16),
            attr::CHAP_PASSWORD => n == 17,
            attr::CHAP_CHALLENGE => n >= 5,
            attr::MESSAGE_AUTHENTICATOR => n == 16,
            // Only a type the dictionary knows is known to be text or a
            // string.
            _ => {
                n > 0
                    || self.info().is_none()
                    || !matches!(data_type, DataType::Text | DataType::String)
            }
        };
        if !length_ok {
            return Err(Error::ValueLength(n));
        }
        if self.kind == attr::LOGIN_TCP_PORT && matches!(value, Value::Integer(p) if p > 65535) {
            return Err(Error::Range);
        }
        Ok(value)
    }
}

/// One RADIUS packet. The length field is worked out from the attributes,
/// so it is not kept.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Packet {
    /// What kind of message this is.
    pub code: Code,
    /// Chosen by the client and copied into the answer, so it can match
    /// answers to requests.
    pub identifier: u8,
    /// The Request Authenticator or Response Authenticator. This module
    /// neither makes nor checks it.
    pub authenticator: [u8; AUTHENTICATOR_LEN],
    /// The attributes, in the order they came. Order matters for
    /// attributes of the same type, such as Proxy-State and EAP-Message.
    pub attributes: Vec<Attribute>,
}

/// Why bytes are not a RADIUS packet, or an attribute's value cannot be
/// read as its data type. RFC 2865 asks a server to drop a packet that
/// cannot be read, without an answer. RFC 6929 calls an attribute whose
/// value cannot be read invalid: a server treats it as unknown, and does
/// not drop the packet for it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Fewer bytes than the 20-byte header. The value is how many came.
    Short(usize),
    /// The length field was below 20 or above the accepted `limit`.
    Length {
        /// The declared packet length.
        length: usize,
        /// The largest accepted packet length.
        limit: usize,
    },
    /// The datagram was shorter than its length field says.
    Truncated {
        /// The length field.
        length: u16,
        /// How many bytes came.
        got: usize,
    },
    /// The attribute at this offset in the packet has a length below 2,
    /// or runs past the packet's length.
    Attribute(usize),
    /// Bytes follow the declared packet length, including datagram padding.
    Trailing {
        /// Number of trailing bytes.
        remaining: usize,
    },
    /// The value cannot be written without changing it.
    Unwritable,
    /// An attribute value had this many bytes, which its type does not
    /// allow.
    ValueLength(usize),
    /// An attribute value of type text that is not UTF-8.
    Text,
    /// A prefix length past the address's bits, too few prefix bytes for
    /// the length, bits set past the length, or an IPv4 prefix of
    /// 0.0.0.0 whose length is not 32.
    Prefix,
    /// A TLV whose length is below 3, a vendor sub-attribute whose length
    /// is below 2, or either running past the value.
    Nested,
    /// A long extended attribute's fragments do not join: a fragment with
    /// the More flag is not full length, or the next attribute does not
    /// continue the value, or none does. Also attributes of a concat
    /// value that are not consecutive.
    Fragment,
    /// A number outside the range its attribute allows, such as a
    /// Login-TCP-Port above 65535.
    Range,
}

fictionet::error_display!(Error, f, {
    Error::Short(n) => write!(f, "{n} bytes, fewer than the 20-byte RADIUS header"),
    Error::Length { length, limit } => {
        write!(f, "length field {length}, outside {HEADER_LEN}..={limit}")
    }
    Error::Trailing { remaining } => write!(f, "{remaining} bytes after RADIUS packet"),
    Error::Unwritable => f.write_str("RADIUS value cannot be written without changing it"),
    Error::Truncated { length, got } => {
        write!(f, "length field {length}, but only {got} bytes came")
    }
    Error::Attribute(at) => {
        write!(f, "the attribute at offset {at} does not fit the packet")
    }
    Error::ValueLength(n) => {
        write!(f, "a value of {n} bytes, a length its type does not allow")
    }
    Error::Text => f.write_str("text that is not UTF-8"),
    Error::Prefix => f.write_str("a malformed address prefix"),
    Error::Nested => {
        f.write_str("a TLV or vendor sub-attribute that does not fit its value")
    }
    Error::Fragment => f.write_str("long extended attribute fragments that do not join"),
    Error::Range => f.write_str("a number outside the range its attribute allows"),
});

impl Wire for Attribute {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one type-length-value attribute. Refuses lengths below two,
    /// incomplete attributes, and trailing bytes. Values remain opaque.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let (kind, value) = attribute_body(bytes, 2).ok_or(Error::Attribute(0))?;
        if value.len() + 2 != bytes.len() {
            return Err(Error::Attribute(0));
        }
        Ok(Self {
            kind,
            value: value.to_vec(),
        })
    }

    /// Appends one attribute. Refuses values over [`MAX_VALUE`].
    /// Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.value.len() > MAX_VALUE {
            return Err(Error::Unwritable);
        }
        append_attribute(out, self);
        Ok(())
    }
}

impl Packet {
    /// Reads one RADIUS datagram. Octets past the Length field are padding
    /// and are ignored on reception, as RFC 2865, section 3 requires.
    /// Refuses headers shorter than [`HEADER_LEN`], lengths outside
    /// `20..=4096`, truncated packets, and malformed attributes.
    /// Use [`Wire::parse`] when trailing bytes must be refused.
    pub fn parse_datagram(b: &[u8]) -> Result<Packet, Error> {
        let end = packet_end(b)?;
        parse_packet_body(&b[..end])
    }

    /// A packet with no attributes.
    pub fn new(code: Code, identifier: u8, authenticator: [u8; AUTHENTICATOR_LEN]) -> Packet {
        Packet {
            code,
            identifier,
            authenticator,
            attributes: Vec::new(),
        }
    }

    /// How many bytes the packet takes, header included. When this is
    /// more than [`MAX_PACKET`], [`Packet::to_bytes`] refuses it.
    pub fn encoded_len(&self) -> usize {
        HEADER_LEN.saturating_add(attributes_len(&self.attributes))
    }

    /// The first attribute of type `kind`.
    pub fn get(&self, kind: u8) -> Option<&Attribute> {
        self.attributes.iter().find(|a| a.kind == kind)
    }

    /// Every attribute of type `kind`, in order.
    pub fn all(&self, kind: u8) -> impl Iterator<Item = &Attribute> {
        self.attributes.iter().filter(move |a| a.kind == kind)
    }

    /// The values of every attribute of type `kind`, joined in order,
    /// wherever they sit in the packet. For a packet [`Packet::parse`]
    /// read, the result is never longer than a packet. To read an
    /// EAP-Message or another value of [`DataType::Concat`], use
    /// [`Packet::concat_consecutive`], which checks the attributes sit
    /// together.
    pub fn concat(&self, kind: u8) -> Vec<u8> {
        let mut out = Vec::new();
        for a in self.all(kind) {
            out.extend_from_slice(&a.value);
        }
        out
    }

    /// The values of the attributes of type `kind`, joined in order, as
    /// EAP-Message carries an EAP packet longer than one attribute holds.
    /// RFC 3579 (section 3.1) and RFC 8044 (section 3.6) ask for such
    /// attributes to be consecutive, so it gives [`Error::Fragment`]
    /// if another attribute sits between two of them. It returns `None`
    /// if the packet has no attribute of type `kind`.
    pub fn concat_consecutive(&self, kind: u8) -> Option<Result<Vec<u8>, Error>> {
        let first = self.attributes.iter().position(|a| a.kind == kind)?;
        let run = self.attributes[first..]
            .iter()
            .take_while(|a| a.kind == kind)
            .count();
        if self.attributes[first + run..]
            .iter()
            .any(|a| a.kind == kind)
        {
            return Some(Err(Error::Fragment));
        }
        Some(Ok(self.attributes[first..first + run]
            .iter()
            .flat_map(|a| a.value.iter().copied())
            .collect()))
    }

    /// Adds an attribute, unless the packet would then be longer than
    /// [`MAX_PACKET`] or the value longer than [`MAX_VALUE`]. It refuses
    /// any attribute while the packet is already too long, as it can be
    /// after changes to [`Packet::attributes`].
    pub fn push(&mut self, attribute: Attribute) -> Result<(), Error> {
        if attribute.value.len() > MAX_VALUE
            || self.encoded_len().saturating_add(2 + attribute.value.len()) > MAX_PACKET
        {
            return Err(Error::Unwritable);
        }
        self.attributes.push(attribute);
        Ok(())
    }

    /// The answer to this packet, with `code`, the same identifier and no
    /// attributes but copies of the Proxy-State attributes, in order, as
    /// RFC 2865 and RFC 5176 ask.
    ///
    /// Its authenticator is this packet's. That is what the Response
    /// Authenticator is taken over: once the answer's attributes are in,
    /// the caller appends the shared secret to its bytes, takes the MD5,
    /// and puts that in the authenticator. An Accounting-Request,
    /// CoA-Request or Disconnect-Request is signed the same way, but over
    /// its bytes with an authenticator of 16 zero bytes. In an
    /// Access-Request the authenticator is 16 random bytes.
    pub fn reply(&self, code: Code) -> Packet {
        let proxy = self.all(attr::PROXY_STATE).cloned().collect();
        Packet {
            code,
            identifier: self.identifier,
            authenticator: self.authenticator,
            attributes: proxy,
        }
    }

    /// The extended attributes (types 241 to 246) in packet order, with
    /// each long extended attribute's fragments joined. Each is read on
    /// its own, so an invalid one does not hide the others, as RFC 6929
    /// asks.
    ///
    /// RFC 6929 (section 2.2) asks for the attribute right after a
    /// fragment with the More flag to continue the value: the same Type
    /// and the same Extended-Type. An extended attribute is an error if
    /// it has no Extended-Type byte or no bytes after it. A long one is
    /// an error if it has no flags byte or no bytes after that. A long
    /// value is [`Error::Fragment`] if a fragment with the More flag
    /// is not full length, the next attribute does not continue it, or
    /// no attribute follows. That error sits where the value's first
    /// fragment was, and the attribute that broke the value is read on
    /// its own.
    pub fn extended(&self) -> Vec<Result<Extended, Error>> {
        let mut out: Vec<Result<Extended, Error>> = Vec::new();
        // The index in `out` of a long value whose last fragment had the
        // More flag, and that value's attribute type.
        let mut open: Option<(usize, u8)> = None;
        for a in &self.attributes {
            if let Some((i, kind)) = open.take()
                && let Ok(e) = &mut out[i]
            {
                match long_fragment(&a.value) {
                    Ok((t, more, data)) if a.kind == kind && t == e.ext_type => {
                        e.data.extend_from_slice(data);
                        if more {
                            open = Some((i, kind));
                        }
                        continue;
                    }
                    // The value was cut short; this attribute is read on
                    // its own below.
                    _ => out[i] = Err(Error::Fragment),
                }
            }
            match a.kind {
                attr::EXTENDED_TYPE_1..=attr::EXTENDED_TYPE_4 => {
                    out.push(match a.value.as_slice() {
                        [ext_type, data @ ..] if !data.is_empty() => Ok(Extended {
                            kind: a.kind,
                            ext_type: *ext_type,
                            data: data.to_vec(),
                        }),
                        v => Err(Error::ValueLength(v.len())),
                    })
                }
                attr::LONG_EXTENDED_TYPE_1 | attr::LONG_EXTENDED_TYPE_2 => {
                    match long_fragment(&a.value) {
                        Ok((ext_type, more, data)) => {
                            out.push(Ok(Extended {
                                kind: a.kind,
                                ext_type,
                                data: data.to_vec(),
                            }));
                            if more {
                                open = Some((out.len() - 1, a.kind));
                            }
                        }
                        Err(e) => out.push(Err(e)),
                    }
                }
                _ => {}
            }
        }
        if let Some((i, _)) = open {
            out[i] = Err(Error::Fragment);
        }
        out
    }

    /// Adds the attributes that carry `extended`, splitting a long value
    /// into fragments. Nothing is added if they would not fit in the
    /// packet, or if [`Extended::to_attributes`] cannot write them.
    pub fn push_extended(&mut self, extended: &Extended) -> Result<(), Error> {
        let attributes = extended.to_attributes().ok_or(Error::Unwritable)?;
        let need: usize = attributes.iter().map(|a| 2 + a.value.len()).sum();
        if self.encoded_len().saturating_add(need) > MAX_PACKET {
            return Err(Error::Unwritable);
        }
        self.attributes.extend(attributes);
        Ok(())
    }
}

impl Wire for Packet {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one packet. Refuses lengths outside 20..=4096, truncated
    /// headers or attributes, and trailing bytes, including datagram padding.
    fn parse(b: &[u8]) -> Result<Packet, Error> {
        let end = packet_end(b)?;
        if b.len() != end {
            return Err(Error::Trailing {
                remaining: b.len() - end,
            });
        }
        parse_packet_body(b)
    }

    /// Appends one packet. Refuses values over [`MAX_VALUE`] or packets over
    /// [`MAX_PACKET`]. Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let length = self.encoded_len();
        if length > MAX_PACKET || self.attributes.iter().any(|a| a.value.len() > MAX_VALUE) {
            return Err(Error::Unwritable);
        }
        out.push(self.code.to_u8());
        out.push(self.identifier);
        // length is at most MAX_PACKET, so it fits in 16 bits.
        out.extend_from_slice(&(length as u16).to_be_bytes());
        out.extend_from_slice(&self.authenticator);
        for a in &self.attributes {
            append_attribute(out, a);
        }
        Ok(())
    }
}

fictionet::prefixed! {
    /// Reads RADIUS over TCP or TLS packets without retaining input.
    ///
    /// Use with [`fictionet::stdlib::codec::Stream`] for a buffer bounded by [`limit`](fictionet::stdlib::codec::Frames::limit).
    /// The first four bytes suffice to refuse an invalid or excessive length. Partial packets
    /// return [`fictionet::stdlib::codec::Step::Need`], including at EOF, so the driver reports truncation.
    /// An invalid length or malformed attributes ends the stream.
    /// [RFC 6613 §2.6.4] requires closing the connection on malformed attributes.
    ///
    /// [RFC 6613 §2.6.4]: https://www.rfc-editor.org/rfc/rfc6613.html#section-2.6.4
    ///
    /// ```
    /// use fictionet::stdlib::codec::{Frames, Stream, Wire, finish, pump};
    /// use fictionet::stdlib::protocols::radius::{Code, Packet};
    /// let packet = Packet::new(Code::AccessRequest, 7, [0; 16]);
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
    name = "RADIUS";
    default { MAX_PACKET }
    normalize(limit) { limit.clamp(HEADER_LEN, MAX_PACKET) }
    capacity(limit) { *limit }

    #[inline]
    fn parse_prefix(
        input: &[u8],
        limit: &Self::Limit,
    ) -> Result<Option<(Self::Item, usize)>, Self::Error> {
        if input.len() < 4 {
            return Ok(None);
        }
        let used = packet_length(input, *limit)?;
        let Some(bytes) = input.get(..used) else {
            return Ok(None);
        };
        // Direct Prefixed callers can supply a limit without normalizing it.
        if *limit > MAX_PACKET {
            packet_length(bytes, MAX_PACKET)?;
        }
        Ok(Some((parse_packet_body(bytes)?, used)))
    }
}

// The caller has at least the four-byte prefix. Streams inspect it before
// waiting for the authenticator or attributes.
fn packet_length(b: &[u8], limit: usize) -> Result<usize, Error> {
    let length = usize::from(u16::from_be_bytes([b[2], b[3]]));
    if !(HEADER_LEN..=limit).contains(&length) {
        return Err(Error::Length { length, limit });
    }
    Ok(length)
}

// Complete-packet readers require the fixed header before checking its length.
fn packet_end(b: &[u8]) -> Result<usize, Error> {
    if b.len() < HEADER_LEN {
        return Err(Error::Short(b.len()));
    }
    let end = packet_length(b, MAX_PACKET)?;
    if b.len() < end {
        return Err(Error::Truncated {
            length: end as u16,
            got: b.len(),
        });
    }
    Ok(end)
}

// The caller has validated the header and sliced to the declared length.
fn parse_packet_body(b: &[u8]) -> Result<Packet, Error> {
    let mut authenticator = [0u8; AUTHENTICATOR_LEN];
    authenticator.copy_from_slice(&b[4..HEADER_LEN]);
    let attributes =
        parse_attributes(&b[HEADER_LEN..], 2).map_err(|at| Error::Attribute(HEADER_LEN + at))?;
    Ok(Packet {
        code: Code::from_u8(b[0]),
        identifier: b[1],
        authenticator,
        attributes,
    })
}

// Reads one envelope, leaving minimum length and trailing-byte policy to callers.
fn attribute_body(b: &[u8], min: usize) -> Option<(u8, &[u8])> {
    let &[kind, length, ..] = b else {
        return None;
    };
    let length = usize::from(length);
    if length < min {
        return None;
    }
    Some((kind, b.get(2..length)?))
}

// The caller has checked that the value fits in one attribute.
fn append_attribute(out: &mut Vec<u8>, attribute: &Attribute) {
    out.extend_from_slice(&[attribute.kind, (attribute.value.len() + 2) as u8]);
    out.extend_from_slice(&attribute.value);
}

/// Reads attributes (type, length, value) filling all of `b`. Each
/// length must be at least `min`. On failure it gives the offset of the
/// attribute that broke.
fn parse_attributes(b: &[u8], min: usize) -> Result<Vec<Attribute>, usize> {
    let mut out = Vec::new();
    let mut at = 0;
    while at < b.len() {
        let (kind, value) = attribute_body(&b[at..], min).ok_or(at)?;
        out.push(Attribute {
            kind,
            value: value.to_vec(),
        });
        at += value.len() + 2;
    }
    Ok(out)
}

/// Reads one long extended attribute's value: the Extended-Type, whether
/// the More flag is set, and this fragment's bytes. RFC 6929 asks for at
/// least one byte after the flags, and a full-length attribute when the
/// More flag is set. The reserved flag bits are ignored.
fn long_fragment(b: &[u8]) -> Result<(u8, bool, &[u8]), Error> {
    let [ext_type, flags, data @ ..] = b else {
        return Err(Error::ValueLength(b.len()));
    };
    if data.is_empty() {
        return Err(Error::ValueLength(b.len()));
    }
    let more = flags & MORE_FLAG != 0;
    if more && b.len() != MAX_VALUE {
        return Err(Error::Fragment);
    }
    Ok((*ext_type, more, data))
}

/// How many bytes [`write_attributes`] writes for `attributes`.
fn attributes_len(attributes: &[Attribute]) -> usize {
    attributes.iter().fold(0, |n: usize, a| {
        n.saturating_add(2).saturating_add(a.value.len())
    })
}

/// Appends attributes and may stop partway on refusal. Both callers use a
/// fresh local Vec, so no partial result escapes.
fn write_attributes(out: &mut Vec<u8>, attributes: &[Attribute]) -> Option<()> {
    for a in attributes {
        a.write(out).ok()?;
    }
    Some(())
}

/// The data types attribute values come in (RFC 8044 names most of
/// them).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DataType {
    /// UTF-8 text, such as User-Name.
    Text,
    /// Any bytes, such as State, Class or a hidden password.
    String,
    /// Bytes that may be spread over several attributes of the same type
    /// and joined, such as EAP-Message. One attribute reads as a string.
    Concat,
    /// An IPv4 address, 4 bytes.
    Address,
    /// A 32-bit unsigned integer.
    Integer,
    /// A 32-bit unsigned integer whose values have names, such as
    /// Service-Type. See [`enum_name`].
    Enum,
    /// Seconds since 1970-01-01 00:00 UTC, as a 32-bit unsigned integer.
    Time,
    /// A 64-bit unsigned integer (RFC 6929).
    Integer64,
    /// An IPv6 address, 16 bytes (RFC 3162).
    Ipv6Address,
    /// An IPv6 prefix: a reserved byte, a prefix length up to 128, and up
    /// to 16 bytes of prefix (RFC 3162).
    Ipv6Prefix,
    /// An IPv4 prefix: a reserved byte, a prefix length up to 32, and 4
    /// bytes of prefix (RFC 6572).
    Ipv4Prefix,
    /// An IPv6 interface identifier, 8 bytes (RFC 3162).
    InterfaceId,
    /// Vendor-Specific (type 26): a 4-byte vendor number and the vendor's
    /// bytes.
    Vsa,
    /// An extended vendor-specific value: a 4-byte vendor number, a
    /// 1-byte vendor type and the vendor's bytes (RFC 6929).
    Evs,
    /// An extended attribute's value: an Extended-Type byte and the rest
    /// (RFC 6929, types 241 to 244).
    Extended,
    /// A long extended attribute's value: an Extended-Type byte, a flags
    /// byte and one fragment of the rest (RFC 6929, types 245 and 246).
    LongExtended,
    /// A list of TLVs, each a type, a length and a value (RFC 6929).
    Tlv,
}

/// A value read as its data type. [`Value::decode`] reads one, and
/// [`Value::to_attribute`] constructs an attribute that holds it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Value {
    /// [`DataType::Text`].
    Text(String),
    /// [`DataType::String`] and [`DataType::Concat`].
    String(Vec<u8>),
    /// [`DataType::Address`].
    Address(Ipv4Addr),
    /// [`DataType::Integer`].
    Integer(u32),
    /// [`DataType::Enum`].
    Enum(u32),
    /// [`DataType::Time`], in seconds since 1970.
    Time(u32),
    /// [`DataType::Integer64`].
    Integer64(u64),
    /// [`DataType::Ipv6Address`].
    Ipv6Address(Ipv6Addr),
    /// [`DataType::Ipv6Prefix`]: `length` bits of `prefix`, with the bits
    /// past them zero.
    Ipv6Prefix {
        /// Number of significant prefix bits.
        length: u8,
        /// Address with all remaining bits zero.
        prefix: Ipv6Addr,
    },
    /// [`DataType::Ipv4Prefix`]: `length` bits of `prefix`, with the bits
    /// past them zero.
    Ipv4Prefix {
        /// Number of significant prefix bits.
        length: u8,
        /// Address with all remaining bits zero.
        prefix: Ipv4Addr,
    },
    /// [`DataType::InterfaceId`].
    InterfaceId([u8; 8]),
    /// [`DataType::Vsa`].
    Vsa(Vsa),
    /// [`DataType::Evs`].
    Evs(Evs),
    /// [`DataType::Extended`]: the Extended-Type and the bytes after it.
    Extended {
        /// Extended-Type number.
        ext_type: u8,
        /// Opaque value bytes.
        data: Vec<u8>,
    },
    /// [`DataType::LongExtended`]: the Extended-Type, whether the More
    /// flag is set, and this fragment's bytes.
    LongExtended {
        /// Extended-Type number.
        ext_type: u8,
        /// Whether another fragment follows.
        more: bool,
        /// Opaque value bytes.
        data: Vec<u8>,
    },
    /// [`DataType::Tlv`]: the TLVs, each as an [`Attribute`]. Their
    /// values are left as bytes; read a nested TLV list with
    /// [`Value::decode`] again.
    Tlv(Vec<Attribute>),
}

impl Value {
    /// Reads `b` as `data_type`. As RFC 6929 asks, an extended, long
    /// extended, extended vendor-specific or TLV value needs at least one
    /// byte after its header, each TLV in a list is at least 3 bytes
    /// long, and a long extended fragment with the More flag is full
    /// length. A Vendor-Specific value needs at least one byte after the
    /// vendor number (RFC 2865). An IPv4 prefix of 0.0.0.0 must have
    /// length 32 (RFC 8044).
    pub fn decode(data_type: DataType, b: &[u8]) -> Result<Value, Error> {
        let fixed = |n: usize| {
            if b.len() == n {
                Ok(())
            } else {
                Err(Error::ValueLength(b.len()))
            }
        };
        Ok(match data_type {
            DataType::Text => {
                Value::Text(std::str::from_utf8(b).map_err(|_| Error::Text)?.to_string())
            }
            DataType::String | DataType::Concat => Value::String(b.to_vec()),
            DataType::Address => {
                fixed(4)?;
                Value::Address(Ipv4Addr::new(b[0], b[1], b[2], b[3]))
            }
            DataType::Integer | DataType::Enum | DataType::Time => {
                fixed(4)?;
                let n = u32::from_be_bytes([b[0], b[1], b[2], b[3]]);
                match data_type {
                    DataType::Integer => Value::Integer(n),
                    DataType::Enum => Value::Enum(n),
                    _ => Value::Time(n),
                }
            }
            DataType::Integer64 => {
                fixed(8)?;
                let mut a = [0u8; 8];
                a.copy_from_slice(b);
                Value::Integer64(u64::from_be_bytes(a))
            }
            DataType::Ipv6Address => {
                fixed(16)?;
                let mut a = [0u8; 16];
                a.copy_from_slice(b);
                Value::Ipv6Address(Ipv6Addr::from(a))
            }
            DataType::Ipv6Prefix => {
                // Reserved, length, then up to 16 bytes of prefix. The
                // reserved byte is ignored on receipt.
                if b.len() < 2 || b.len() > 18 {
                    return Err(Error::ValueLength(b.len()));
                }
                let length = b[1];
                let bytes = &b[2..];
                if length > 128 || bytes.len() < usize::from(length).div_ceil(8) {
                    return Err(Error::Prefix);
                }
                let mut a = [0u8; 16];
                a[..bytes.len()].copy_from_slice(bytes);
                if mask(&a, length) != a {
                    return Err(Error::Prefix);
                }
                Value::Ipv6Prefix {
                    length,
                    prefix: Ipv6Addr::from(a),
                }
            }
            DataType::Ipv4Prefix => {
                fixed(6)?;
                let length = b[1];
                let a = [b[2], b[3], b[4], b[5]];
                if length > 32 || mask(&a, length) != a || (a == [0; 4] && length != 32) {
                    return Err(Error::Prefix);
                }
                Value::Ipv4Prefix {
                    length,
                    prefix: Ipv4Addr::from(a),
                }
            }
            DataType::InterfaceId => {
                fixed(8)?;
                let mut a = [0u8; 8];
                a.copy_from_slice(b);
                Value::InterfaceId(a)
            }
            DataType::Vsa => Value::Vsa(Vsa::parse(b)?),
            DataType::Evs => Value::Evs(Evs::parse(b)?),
            DataType::Extended => match b {
                [ext_type, data @ ..] if !data.is_empty() => Value::Extended {
                    ext_type: *ext_type,
                    data: data.to_vec(),
                },
                _ => return Err(Error::ValueLength(b.len())),
            },
            DataType::LongExtended => {
                let (ext_type, more, data) = long_fragment(b)?;
                Value::LongExtended {
                    ext_type,
                    more,
                    data: data.to_vec(),
                }
            }
            DataType::Tlv => {
                if b.is_empty() {
                    return Err(Error::ValueLength(0));
                }
                Value::Tlv(parse_attributes(b, 3).map_err(|_| Error::Nested)?)
            }
        })
    }

    /// The data type this value reads back as. [`Value::String`] gives
    /// [`DataType::String`], which reads the same bytes as
    /// [`DataType::Concat`].
    pub fn data_type(&self) -> DataType {
        match self {
            Value::Text(_) => DataType::Text,
            Value::String(_) => DataType::String,
            Value::Address(_) => DataType::Address,
            Value::Integer(_) => DataType::Integer,
            Value::Enum(_) => DataType::Enum,
            Value::Time(_) => DataType::Time,
            Value::Integer64(_) => DataType::Integer64,
            Value::Ipv6Address(_) => DataType::Ipv6Address,
            Value::Ipv6Prefix { .. } => DataType::Ipv6Prefix,
            Value::Ipv4Prefix { .. } => DataType::Ipv4Prefix,
            Value::InterfaceId(_) => DataType::InterfaceId,
            Value::Vsa(_) => DataType::Vsa,
            Value::Evs(_) => DataType::Evs,
            Value::Extended { .. } => DataType::Extended,
            Value::LongExtended { .. } => DataType::LongExtended,
            Value::Tlv(_) => DataType::Tlv,
        }
    }

    /// Makes a TLV or vendor attribute using this value's data type.
    /// Refuses values that exceed [`MAX_VALUE`] or would read back changed.
    /// Use [`Attribute::from_value`] for the standard attribute dictionary.
    pub fn to_attribute(&self, kind: u8) -> Option<Attribute> {
        Attribute::from_value_as(kind, self.data_type(), self)
    }

    fn encode(&self) -> Option<Vec<u8>> {
        if self.encoded_len() > MAX_VALUE {
            return None;
        }
        let out = self.raw_bytes()?;
        (Value::decode(self.data_type(), &out).as_ref() == Ok(self)).then_some(out)
    }

    /// How many bytes [`Value::raw_bytes`] writes, worked out without
    /// writing them.
    fn encoded_len(&self) -> usize {
        match self {
            Value::Text(s) => s.len(),
            Value::String(b) => b.len(),
            Value::Address(_) | Value::Integer(_) | Value::Enum(_) | Value::Time(_) => 4,
            Value::Integer64(_) | Value::InterfaceId(_) => 8,
            Value::Ipv6Address(_) => 16,
            Value::Ipv6Prefix { length, .. } => 2 + usize::from(*length).div_ceil(8),
            Value::Ipv4Prefix { .. } => 6,
            Value::Vsa(v) => v.data.len().saturating_add(4),
            Value::Evs(e) => e.data.len().saturating_add(5),
            Value::Extended { data, .. } => data.len().saturating_add(1),
            Value::LongExtended { data, .. } => data.len().saturating_add(2),
            Value::Tlv(tlvs) => attributes_len(tlvs),
        }
    }

    /// The value's bytes, unchecked. Call it only once
    /// [`Value::encoded_len`] is at most [`MAX_VALUE`].
    fn raw_bytes(&self) -> Option<Vec<u8>> {
        Some(match self {
            Value::Text(s) => s.as_bytes().to_vec(),
            Value::String(b) => b.clone(),
            Value::Address(a) => a.octets().to_vec(),
            Value::Integer(n) | Value::Enum(n) | Value::Time(n) => n.to_be_bytes().to_vec(),
            Value::Integer64(n) => n.to_be_bytes().to_vec(),
            Value::Ipv6Address(a) => a.octets().to_vec(),
            Value::Ipv6Prefix { length, prefix } => {
                if *length > 128 || mask(&prefix.octets(), *length) != prefix.octets() {
                    return None;
                }
                let length = *length;
                let a = prefix.octets();
                let mut out = vec![0, length];
                out.extend_from_slice(&a[..usize::from(length).div_ceil(8)]);
                out
            }
            Value::Ipv4Prefix { length, prefix } => {
                if *length > 32
                    || mask(&prefix.octets(), *length) != prefix.octets()
                    || (prefix.is_unspecified() && *length != 32)
                {
                    return None;
                }
                let a = prefix.octets();
                let length = *length;
                let mut out = vec![0, length];
                out.extend_from_slice(&a);
                out
            }
            Value::InterfaceId(a) => a.to_vec(),
            Value::Vsa(v) => v.to_bytes().ok()?,
            Value::Evs(e) => e.to_bytes().ok()?,
            Value::Extended { ext_type, data } => {
                let mut out = vec![*ext_type];
                out.extend_from_slice(data);
                out
            }
            Value::LongExtended {
                ext_type,
                more,
                data,
            } => {
                let mut out = vec![*ext_type, if *more { MORE_FLAG } else { 0 }];
                out.extend_from_slice(data);
                out
            }
            Value::Tlv(tlvs) => {
                let mut out = Vec::new();
                write_attributes(&mut out, tlvs)?;
                out
            }
        })
    }
}

/// `a` with the bits past the first `length` cleared.
fn mask<const N: usize>(a: &[u8; N], length: u8) -> [u8; N] {
    let mut out = *a;
    let length = usize::from(length);
    for (i, byte) in out.iter_mut().enumerate() {
        let keep = length.saturating_sub(i * 8).min(8);
        // keep is 0..=8; shifting 0xff00 keeps that many high bits.
        *byte &= (0xff00u16 >> keep) as u8;
    }
    out
}

/// A Vendor-Specific attribute's value (type 26): the vendor's number,
/// from the IANA list of private enterprise numbers, and its bytes. RFC
/// 2865 suggests vendors lay their bytes out as sub-attributes, and most
/// do; [`Vsa::sub_attributes`] reads them.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Vsa {
    /// The vendor's private enterprise number. RFC 2865 says its high
    /// byte is 0; this module keeps whatever came.
    pub vendor: u32,
    /// The vendor's bytes.
    pub data: Vec<u8>,
}

impl Wire for Vsa {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a vendor value. Refuses fewer than 5 bytes or more than
    /// [`MAX_VALUE`] bytes. Keeps the vendor number and opaque data.
    fn parse(b: &[u8]) -> Result<Vsa, Error> {
        if !(5..=MAX_VALUE).contains(&b.len()) {
            return Err(Error::ValueLength(b.len()));
        }
        Ok(Vsa {
            vendor: u32::from_be_bytes([b[0], b[1], b[2], b[3]]),
            data: b[4..].to_vec(),
        })
    }

    /// Appends the vendor fields and data. Refuses empty data or values
    /// over [`MAX_VALUE`]. Leaves the destination unchanged on error.
    fn write(&self, destination: &mut Vec<u8>) -> Result<(), Error> {
        if self.data.is_empty() || self.data.len() > MAX_VALUE - 4 {
            return Err(Error::Unwritable);
        }
        let mut out = self.vendor.to_be_bytes().to_vec();
        out.extend_from_slice(&self.data);
        destination.extend_from_slice(&out);
        Ok(())
    }
}

impl Vsa {
    /// The vendor's bytes read as sub-attributes, each a 1-byte type, a
    /// 1-byte length (2 or more, counting both) and a value, as RFC 2865
    /// suggests. Vendors that lay their bytes out another way give
    /// [`Error::Nested`] or a wrong reading.
    pub fn sub_attributes(&self) -> Result<Vec<Attribute>, Error> {
        parse_attributes(&self.data, 2).map_err(|_| Error::Nested)
    }

    /// A Vendor-Specific value for `vendor` holding these sub-attributes.
    /// It returns `None` if there are none, since a Vendor-Specific value
    /// needs at least one byte after the vendor number, or if they would
    /// not fit in one attribute with the vendor number.
    pub fn from_sub_attributes(vendor: u32, attributes: &[Attribute]) -> Option<Vsa> {
        let n = attributes_len(attributes);
        if n == 0 || n > MAX_VALUE - 4 {
            return None;
        }
        let mut data = Vec::with_capacity(n);
        write_attributes(&mut data, attributes)?;
        Some(Vsa { vendor, data })
    }
}

/// An extended vendor-specific value (RFC 6929, section 2.4): what
/// Extended-Type 26 carries in any of the extended attribute spaces.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Evs {
    /// The vendor's private enterprise number.
    pub vendor: u32,
    /// The vendor's attribute type.
    pub evs_type: u8,
    /// The vendor's bytes.
    pub data: Vec<u8>,
}

impl Wire for Evs {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a vendor value. Refuses fewer than 6 bytes or more than
    /// [`MAX_LONG_EXTENDED_VALUE`] bytes. Keeps the vendor number and opaque data.
    fn parse(b: &[u8]) -> Result<Evs, Error> {
        if !(6..=MAX_LONG_EXTENDED_VALUE).contains(&b.len()) {
            return Err(Error::ValueLength(b.len()));
        }
        Ok(Evs {
            vendor: u32::from_be_bytes([b[0], b[1], b[2], b[3]]),
            evs_type: b[4],
            data: b[5..].to_vec(),
        })
    }

    /// Appends the vendor fields and data. Refuses empty data or values
    /// over [`MAX_LONG_EXTENDED_VALUE`]. Leaves the destination unchanged on error.
    fn write(&self, destination: &mut Vec<u8>) -> Result<(), Error> {
        if self.data.is_empty() || self.data.len() > MAX_LONG_EXTENDED_VALUE - 5 {
            return Err(Error::Unwritable);
        }
        let mut out = self.vendor.to_be_bytes().to_vec();
        out.push(self.evs_type);
        out.extend_from_slice(&self.data);
        destination.extend_from_slice(&out);
        Ok(())
    }
}

/// The Extended-Type that carries extended vendor-specific values
/// ([`Evs`]) in each extended attribute space.
pub const EXTENDED_VENDOR_SPECIFIC: u8 = 26;

/// The first reserved Extended-Type: RFC 6929 (section 2.1) reserves 241
/// to 255, and says they must not be used.
pub const RESERVED_EXTENDED_TYPES: u8 = 241;

/// One extended attribute (RFC 6929), with a long one's fragments joined:
/// which space it is in, its Extended-Type, and its value's bytes.
/// [`Packet::extended`] reads them.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Extended {
    /// The attribute type: 241 to 244 for extended attributes, 245 and 246
    /// for long extended ones.
    pub kind: u8,
    /// The Extended-Type, such as [`EXTENDED_VENDOR_SPECIFIC`]. RFC 6929
    /// reserves 241 to 255.
    pub ext_type: u8,
    /// The value's bytes.
    pub data: Vec<u8>,
}

impl Extended {
    /// Whether this is a long extended attribute, whose value may span
    /// several attributes.
    pub fn is_long(&self) -> bool {
        matches!(
            self.kind,
            attr::LONG_EXTENDED_TYPE_1 | attr::LONG_EXTENDED_TYPE_2
        )
    }

    /// The value read as an extended vendor-specific value, if the
    /// Extended-Type is [`EXTENDED_VENDOR_SPECIFIC`].
    pub fn evs(&self) -> Option<Result<Evs, Error>> {
        (self.ext_type == EXTENDED_VENDOR_SPECIFIC).then(|| Evs::parse(&self.data))
    }

    /// The attributes that carry this value. A long value is split into
    /// fragments of [`MAX_LONG_FRAGMENT`] bytes, all but the last with the
    /// More flag. It returns `None` if `kind` is not 241 to 246, the
    /// Extended-Type is 241 to 255 (RFC 6929, section 2.1, reserves
    /// them), the value is empty (RFC 6929 asks for at least one byte),
    /// or the value is longer than [`MAX_EXTENDED_VALUE`] (for 241 to
    /// 244) or [`MAX_LONG_EXTENDED_VALUE`] (for 245 and 246).
    /// [`Packet::extended`] still reads a reserved Extended-Type, so a
    /// world can see what came.
    pub fn to_attributes(&self) -> Option<Vec<Attribute>> {
        if self.data.is_empty() || self.ext_type >= RESERVED_EXTENDED_TYPES {
            return None;
        }
        match self.kind {
            attr::EXTENDED_TYPE_1..=attr::EXTENDED_TYPE_4 => {
                if self.data.len() > MAX_EXTENDED_VALUE {
                    return None;
                }
                let mut value = vec![self.ext_type];
                value.extend_from_slice(&self.data);
                Some(vec![Attribute {
                    kind: self.kind,
                    value,
                }])
            }
            attr::LONG_EXTENDED_TYPE_1 | attr::LONG_EXTENDED_TYPE_2 => {
                if self.data.len() > MAX_LONG_EXTENDED_VALUE {
                    return None;
                }
                let chunks: Vec<&[u8]> = self.data.chunks(MAX_LONG_FRAGMENT).collect();
                let last = chunks.len() - 1;
                let out = chunks
                    .iter()
                    .enumerate()
                    .map(|(i, c)| {
                        let mut value = vec![self.ext_type, if i < last { MORE_FLAG } else { 0 }];
                        value.extend_from_slice(c);
                        Attribute {
                            kind: self.kind,
                            value,
                        }
                    })
                    .collect();
                Some(out)
            }
            _ => None,
        }
    }
}

macro_rules! attributes {
    ($($id:ident = $number:literal, $name:literal, $kind:ident;)*) => {
        /// Attribute type numbers: every standard type from 1 to 101 in the IANA
        /// registry, and the extended types of RFC 6929. Each is in the
        /// [`DICTIONARY`] under its RFC name, such as User-Name for
        /// [`attr::USER_NAME`].
        pub mod attr {
            $(#[doc = concat!("The `", $name, "` attribute type.")]
            pub const $id: u8 = $number;)*
        }
        /// The standard attributes, by type number, with the data types the IANA
        /// registry gives them. They come from RFC 2865, RFC 2866, RFC 2867, RFC
        /// 2868, RFC 2869, RFC 3162, RFC 4372, RFC 4675, RFC 4849, RFC 5176, RFC
        /// 6929 and RFC 7155. User-Password, CHAP-Password, ARAP-Password and
        /// Tunnel-Password are strings, since their values are hidden or hashed
        /// with the shared secret. The RFC 2868 tunnel attributes are strings
        /// too: their values start with a tag byte, which the caller reads.
        pub const DICTIONARY: &[AttributeInfo] = &[
            $(AttributeInfo { kind: attr::$id, name: $name, data_type: DataType::$kind },)*
        ];
    };
}

attributes! {
    USER_NAME = 1, "User-Name", Text;
    USER_PASSWORD = 2, "User-Password", String;
    CHAP_PASSWORD = 3, "CHAP-Password", String;
    NAS_IP_ADDRESS = 4, "NAS-IP-Address", Address;
    NAS_PORT = 5, "NAS-Port", Integer;
    SERVICE_TYPE = 6, "Service-Type", Enum;
    FRAMED_PROTOCOL = 7, "Framed-Protocol", Enum;
    FRAMED_IP_ADDRESS = 8, "Framed-IP-Address", Address;
    FRAMED_IP_NETMASK = 9, "Framed-IP-Netmask", Address;
    FRAMED_ROUTING = 10, "Framed-Routing", Enum;
    FILTER_ID = 11, "Filter-Id", Text;
    FRAMED_MTU = 12, "Framed-MTU", Integer;
    FRAMED_COMPRESSION = 13, "Framed-Compression", Enum;
    LOGIN_IP_HOST = 14, "Login-IP-Host", Address;
    LOGIN_SERVICE = 15, "Login-Service", Enum;
    LOGIN_TCP_PORT = 16, "Login-TCP-Port", Integer;
    REPLY_MESSAGE = 18, "Reply-Message", Text;
    CALLBACK_NUMBER = 19, "Callback-Number", Text;
    CALLBACK_ID = 20, "Callback-Id", Text;
    FRAMED_ROUTE = 22, "Framed-Route", Text;
    FRAMED_IPX_NETWORK = 23, "Framed-IPX-Network", Address;
    STATE = 24, "State", String;
    CLASS = 25, "Class", String;
    VENDOR_SPECIFIC = 26, "Vendor-Specific", Vsa;
    SESSION_TIMEOUT = 27, "Session-Timeout", Integer;
    IDLE_TIMEOUT = 28, "Idle-Timeout", Integer;
    TERMINATION_ACTION = 29, "Termination-Action", Enum;
    CALLED_STATION_ID = 30, "Called-Station-Id", Text;
    CALLING_STATION_ID = 31, "Calling-Station-Id", Text;
    NAS_IDENTIFIER = 32, "NAS-Identifier", Text;
    PROXY_STATE = 33, "Proxy-State", String;
    LOGIN_LAT_SERVICE = 34, "Login-LAT-Service", Text;
    LOGIN_LAT_NODE = 35, "Login-LAT-Node", Text;
    LOGIN_LAT_GROUP = 36, "Login-LAT-Group", String;
    FRAMED_APPLETALK_LINK = 37, "Framed-AppleTalk-Link", Integer;
    FRAMED_APPLETALK_NETWORK = 38, "Framed-AppleTalk-Network", Integer;
    FRAMED_APPLETALK_ZONE = 39, "Framed-AppleTalk-Zone", Text;
    ACCT_STATUS_TYPE = 40, "Acct-Status-Type", Enum;
    ACCT_DELAY_TIME = 41, "Acct-Delay-Time", Integer;
    ACCT_INPUT_OCTETS = 42, "Acct-Input-Octets", Integer;
    ACCT_OUTPUT_OCTETS = 43, "Acct-Output-Octets", Integer;
    ACCT_SESSION_ID = 44, "Acct-Session-Id", Text;
    ACCT_AUTHENTIC = 45, "Acct-Authentic", Enum;
    ACCT_SESSION_TIME = 46, "Acct-Session-Time", Integer;
    ACCT_INPUT_PACKETS = 47, "Acct-Input-Packets", Integer;
    ACCT_OUTPUT_PACKETS = 48, "Acct-Output-Packets", Integer;
    ACCT_TERMINATE_CAUSE = 49, "Acct-Terminate-Cause", Enum;
    ACCT_MULTI_SESSION_ID = 50, "Acct-Multi-Session-Id", Text;
    ACCT_LINK_COUNT = 51, "Acct-Link-Count", Integer;
    ACCT_INPUT_GIGAWORDS = 52, "Acct-Input-Gigawords", Integer;
    ACCT_OUTPUT_GIGAWORDS = 53, "Acct-Output-Gigawords", Integer;
    EVENT_TIMESTAMP = 55, "Event-Timestamp", Time;
    EGRESS_VLANID = 56, "Egress-VLANID", Integer;
    INGRESS_FILTERS = 57, "Ingress-Filters", Enum;
    EGRESS_VLAN_NAME = 58, "Egress-VLAN-Name", Text;
    USER_PRIORITY_TABLE = 59, "User-Priority-Table", String;
    CHAP_CHALLENGE = 60, "CHAP-Challenge", String;
    NAS_PORT_TYPE = 61, "NAS-Port-Type", Enum;
    PORT_LIMIT = 62, "Port-Limit", Integer;
    LOGIN_LAT_PORT = 63, "Login-LAT-Port", Text;
    TUNNEL_TYPE = 64, "Tunnel-Type", String;
    TUNNEL_MEDIUM_TYPE = 65, "Tunnel-Medium-Type", String;
    TUNNEL_CLIENT_ENDPOINT = 66, "Tunnel-Client-Endpoint", String;
    TUNNEL_SERVER_ENDPOINT = 67, "Tunnel-Server-Endpoint", String;
    ACCT_TUNNEL_CONNECTION = 68, "Acct-Tunnel-Connection", Text;
    TUNNEL_PASSWORD = 69, "Tunnel-Password", String;
    ARAP_PASSWORD = 70, "ARAP-Password", String;
    ARAP_FEATURES = 71, "ARAP-Features", String;
    ARAP_ZONE_ACCESS = 72, "ARAP-Zone-Access", Enum;
    ARAP_SECURITY = 73, "ARAP-Security", Integer;
    ARAP_SECURITY_DATA = 74, "ARAP-Security-Data", Text;
    PASSWORD_RETRY = 75, "Password-Retry", Integer;
    PROMPT = 76, "Prompt", Enum;
    CONNECT_INFO = 77, "Connect-Info", Text;
    CONFIGURATION_TOKEN = 78, "Configuration-Token", Text;
    EAP_MESSAGE = 79, "EAP-Message", Concat;
    MESSAGE_AUTHENTICATOR = 80, "Message-Authenticator", String;
    TUNNEL_PRIVATE_GROUP_ID = 81, "Tunnel-Private-Group-ID", String;
    TUNNEL_ASSIGNMENT_ID = 82, "Tunnel-Assignment-ID", String;
    TUNNEL_PREFERENCE = 83, "Tunnel-Preference", String;
    ARAP_CHALLENGE_RESPONSE = 84, "ARAP-Challenge-Response", String;
    ACCT_INTERIM_INTERVAL = 85, "Acct-Interim-Interval", Integer;
    ACCT_TUNNEL_PACKETS_LOST = 86, "Acct-Tunnel-Packets-Lost", Integer;
    NAS_PORT_ID = 87, "NAS-Port-Id", Text;
    FRAMED_POOL = 88, "Framed-Pool", Text;
    CUI = 89, "CUI", String;
    TUNNEL_CLIENT_AUTH_ID = 90, "Tunnel-Client-Auth-ID", String;
    TUNNEL_SERVER_AUTH_ID = 91, "Tunnel-Server-Auth-ID", String;
    NAS_FILTER_RULE = 92, "NAS-Filter-Rule", Text;
    ORIGINATING_LINE_INFO = 94, "Originating-Line-Info", String;
    NAS_IPV6_ADDRESS = 95, "NAS-IPv6-Address", Ipv6Address;
    FRAMED_INTERFACE_ID = 96, "Framed-Interface-Id", InterfaceId;
    FRAMED_IPV6_PREFIX = 97, "Framed-IPv6-Prefix", Ipv6Prefix;
    LOGIN_IPV6_HOST = 98, "Login-IPv6-Host", Ipv6Address;
    FRAMED_IPV6_ROUTE = 99, "Framed-IPv6-Route", Text;
    FRAMED_IPV6_POOL = 100, "Framed-IPv6-Pool", Text;
    ERROR_CAUSE = 101, "Error-Cause", Enum;
    EXTENDED_TYPE_1 = 241, "Extended-Type-1", Extended;
    EXTENDED_TYPE_2 = 242, "Extended-Type-2", Extended;
    EXTENDED_TYPE_3 = 243, "Extended-Type-3", Extended;
    EXTENDED_TYPE_4 = 244, "Extended-Type-4", Extended;
    LONG_EXTENDED_TYPE_1 = 245, "Long-Extended-Type-1", LongExtended;
    LONG_EXTENDED_TYPE_2 = 246, "Long-Extended-Type-2", LongExtended;
}

/// What the dictionary knows about one attribute type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AttributeInfo {
    /// The type number.
    pub kind: u8,
    /// The name, as its RFC writes it.
    pub name: &'static str,
    /// How its value is read.
    pub data_type: DataType,
}

/// The dictionary's entry for type `kind`, if it has one.
pub fn lookup(kind: u8) -> Option<&'static AttributeInfo> {
    DICTIONARY.iter().find(|i| i.kind == kind)
}

/// The dictionary's entry named `name`, ignoring ASCII case.
pub fn lookup_name(name: &str) -> Option<&'static AttributeInfo> {
    DICTIONARY
        .iter()
        .find(|i| i.name.eq_ignore_ascii_case(name))
}

/// The name of value `value` of the enumerated attribute `kind`, as its
/// RFC writes it, such as "Login" for Service-Type 1. It covers
/// Service-Type, Framed-Protocol, Framed-Routing, Framed-Compression,
/// Login-Service, Termination-Action, Acct-Status-Type, Acct-Authentic,
/// Acct-Terminate-Cause, NAS-Port-Type, Prompt, Ingress-Filters and
/// Error-Cause.
pub fn enum_name(kind: u8, value: u32) -> Option<&'static str> {
    let names: &[(u32, &str)] = match kind {
        attr::SERVICE_TYPE => &[
            (1, "Login"),
            (2, "Framed"),
            (3, "Callback Login"),
            (4, "Callback Framed"),
            (5, "Outbound"),
            (6, "Administrative"),
            (7, "NAS Prompt"),
            (8, "Authenticate Only"),
            (9, "Callback NAS Prompt"),
            (10, "Call Check"),
            (11, "Callback Administrative"),
        ],
        attr::FRAMED_PROTOCOL => &[
            (1, "PPP"),
            (2, "SLIP"),
            (3, "AppleTalk Remote Access Protocol (ARAP)"),
            (4, "Gandalf proprietary SingleLink/MultiLink protocol"),
            (5, "Xylogics proprietary IPX/SLIP"),
            (6, "X.75 Synchronous"),
        ],
        attr::FRAMED_ROUTING => &[
            (0, "None"),
            (1, "Send routing packets"),
            (2, "Listen for routing packets"),
            (3, "Send and Listen"),
        ],
        attr::FRAMED_COMPRESSION => &[
            (0, "None"),
            (1, "VJ TCP/IP header compression"),
            (2, "IPX header compression"),
            (3, "Stac-LZS compression"),
        ],
        attr::LOGIN_SERVICE => &[
            (0, "Telnet"),
            (1, "Rlogin"),
            (2, "TCP Clear"),
            (3, "PortMaster"),
            (4, "LAT"),
            (5, "X25-PAD"),
            (6, "X25-T3POS"),
            (8, "TCP Clear Quiet"),
        ],
        attr::TERMINATION_ACTION => &[(0, "Default"), (1, "RADIUS-Request")],
        attr::ACCT_STATUS_TYPE => &[
            (1, "Start"),
            (2, "Stop"),
            (3, "Interim-Update"),
            (7, "Accounting-On"),
            (8, "Accounting-Off"),
        ],
        attr::ACCT_AUTHENTIC => &[(1, "RADIUS"), (2, "Local"), (3, "Remote")],
        attr::ACCT_TERMINATE_CAUSE => &[
            (1, "User Request"),
            (2, "Lost Carrier"),
            (3, "Lost Service"),
            (4, "Idle Timeout"),
            (5, "Session Timeout"),
            (6, "Admin Reset"),
            (7, "Admin Reboot"),
            (8, "Port Error"),
            (9, "NAS Error"),
            (10, "NAS Request"),
            (11, "NAS Reboot"),
            (12, "Port Unneeded"),
            (13, "Port Preempted"),
            (14, "Port Suspended"),
            (15, "Service Unavailable"),
            (16, "Callback"),
            (17, "User Error"),
            (18, "Host Request"),
        ],
        attr::NAS_PORT_TYPE => &[
            (0, "Async"),
            (1, "Sync"),
            (2, "ISDN Sync"),
            (3, "ISDN Async V.120"),
            (4, "ISDN Async V.110"),
            (5, "Virtual"),
            (6, "PIAFS"),
            (7, "HDLC Clear Channel"),
            (8, "X.25"),
            (9, "X.75"),
            (10, "G.3 Fax"),
            (11, "SDSL - Symmetric DSL"),
            (
                12,
                "ADSL-CAP - Asymmetric DSL, Carrierless Amplitude Phase Modulation",
            ),
            (13, "ADSL-DMT - Asymmetric DSL, Discrete Multi-Tone"),
            (14, "IDSL - ISDN Digital Subscriber Line"),
            (15, "Ethernet"),
            (16, "xDSL - Digital Subscriber Line of unknown type"),
            (17, "Cable"),
            (18, "Wireless - Other"),
            (19, "Wireless - IEEE 802.11"),
        ],
        attr::PROMPT => &[(0, "No Echo"), (1, "Echo")],
        attr::INGRESS_FILTERS => &[(1, "Enabled"), (2, "Disabled")],
        attr::ERROR_CAUSE => &[
            (201, "Residual Session Context Removed"),
            (202, "Invalid EAP Packet (Ignored)"),
            (401, "Unsupported Attribute"),
            (402, "Missing Attribute"),
            (403, "NAS Identification Mismatch"),
            (404, "Invalid Request"),
            (405, "Unsupported Service"),
            (406, "Unsupported Extension"),
            (407, "Invalid Attribute Value"),
            (501, "Administratively Prohibited"),
            (502, "Request Not Routable (Proxy)"),
            (503, "Session Context Not Found"),
            (504, "Session Context Not Removable"),
            (505, "Other Proxy Processing Error"),
            (506, "Resources Unavailable"),
            (507, "Request Initiated"),
            (508, "Multiple Session Selection Unsupported"),
        ],
        _ => return None,
    };
    names.iter().find(|(v, _)| *v == value).map(|(_, n)| *n)
}

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::{
        Attribute, DataType, Error, Extended, Packet, RESERVED_EXTENDED_TYPES, Value, Vsa,
    };
    use fictionet::stdlib::codec::Wire;

    /// Checks datagram, attribute, and extended-value round trips.
    pub fn check_datagram(data: &[u8]) {
        if let Ok(p) = Packet::parse_datagram(data) {
            // A packet read can be written, and reads back the same.
            let bytes = p.to_bytes().expect("a packet read can be written");
            assert_eq!(Packet::parse(&bytes).as_ref(), Ok(&p));
            let mut padded = bytes.clone();
            padded.extend_from_slice(&[9, 9, 9]);
            assert_eq!(Packet::parse_datagram(&padded).as_ref(), Ok(&p));
            assert_eq!(
                Packet::parse(&padded),
                Err(Error::Trailing { remaining: 3 })
            );
            for a in &p.attributes {
                // A value read as its type writes back to bytes that read the same.
                if let Ok(v) = a.decode() {
                    let t = a.info().map_or(DataType::String, |i| i.data_type);
                    assert_eq!(
                        Value::decode(t, &v.to_attribute(1).map(|a| a.value).unwrap()),
                        Ok(v.clone())
                    );
                    let written = v
                        .to_attribute(a.kind)
                        .map(|a| a.value)
                        .expect("a value read can be written");
                    assert_eq!(Value::decode(t, &written), Ok(v.clone()));
                    // A value read can be put in an attribute again, with the
                    // same bytes it came in or bytes that read the same.
                    let again =
                        Attribute::from_value(a.kind, &v).expect("a value read can be written");
                    assert_eq!(again.decode().as_ref(), Ok(&v));
                    if let Value::Vsa(vsa) = &v
                        && let Ok(subs) = vsa.sub_attributes()
                    {
                        assert_eq!(
                            Vsa::from_sub_attributes(vsa.vendor, &subs).as_ref(),
                            Some(vsa)
                        );
                    }
                }
                for t in [
                    DataType::Tlv,
                    DataType::Ipv6Prefix,
                    DataType::Ipv4Prefix,
                    DataType::Evs,
                ] {
                    if let Ok(v) = Value::decode(t, &a.value) {
                        assert_eq!(
                            Value::decode(t, &v.to_attribute(1).map(|a| a.value).unwrap()),
                            Ok(v.clone())
                        );
                        assert_eq!(
                            Value::decode(
                                t,
                                &v.to_attribute(a.kind)
                                    .map(|a| a.value)
                                    .expect("a value read can be written")
                            ),
                            Ok(v)
                        );
                    }
                }
            }
            // The valid extended attributes, joined, split again and joined
            // again. Reserved Extended-Types are read but not written.
            let ext: Vec<Extended> = p
                .extended()
                .into_iter()
                .flatten()
                .filter(|e| e.ext_type < RESERVED_EXTENDED_TYPES)
                .collect();
            let mut q = Packet::new(p.code, p.identifier, p.authenticator);
            for e in &ext {
                q.push_extended(e).unwrap();
            }
            let again: Vec<Extended> = q.extended().into_iter().map(Result::unwrap).collect();
            assert_eq!(again, ext);
            let _ = p
                .reply(p.code)
                .to_bytes()
                .expect("a reply to a packet read can be written");
        }
    }
}

