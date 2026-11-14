//! MQTT 3.1.1: reading and writing control packets, with no I/O.
//!
//! `Packet` implements `Wire` and supports `codec::Frames<Packet>` stream
//! decoding. There is no broker session or server layer, QoS delivery state,
//! keepalive scheduler, or live transport, and MQTT 5 is unsupported.
//!
//! MQTT is the publish and subscribe protocol much of the Internet of
//! Things speaks: sensors, gateways and dashboards connect to a broker,
//! publish messages under topic names such as `plant/tank1/level`, and
//! subscribe to topic filters such as `plant/+/level`. Each message is one
//! control packet on a TCP connection, usually on port 1883. A packet is a
//! fixed header (the packet type, four flag bits, and the length of the
//! rest as a variable-length integer), then fields that depend on the
//! type. This module follows the OASIS MQTT Version 3.1.1 standard
//! (Plus Errata 01).
//!
//! A broker is a [layer](fictionet::stdlib::layer) that reads a byte stream
//! with `codec::Frames<Packet>` to receive [`Packet`]s and writes the bytes of
//! its replies, from [`Packet::to_bytes`], back down the stream. Which clients
//! may connect, which topics exist, and who receives what is up to world code.
//! [`topic_matches`] says whether a subscription's filter matches a topic name,
//! as the standard defines it.
//!
//! Every reader checks lengths, flags and strings, because the agent can
//! send any bytes it likes. A packet that breaks the standard is an
//! [`Error`]. The standard says a broker closes the connection then, except
//! for a CONNECT with a protocol level it does not speak
//! ([`Error::UnsupportedVersion`]), which it first answers with a CONNACK
//! that carries [`ConnectReturnCode::UnacceptableProtocolVersion`]. MQTT 5
//! (protocol level 5) is not read here, and is that case.
//!
//! ```
//! use fictionet::stdlib::codec::Frames;
//! use fictionet::stdlib::codec::{Stream, Wire};
//! use fictionet::stdlib::protocols::mqtt::{topic_matches, ConnAck, ConnectReturnCode, Packet, QoS, SubAck, SubAckCode};
//!
//! let mut decoder = Stream::new(Frames::<Packet>::new());
//! // CONNECT: protocol "MQTT" level 4, clean session, keep alive 60 s, client "a".
//! let _ = decoder.push(&[0x10, 0x0d, 0, 4, b'M', b'Q', b'T', b'T', 4, 0x02, 0, 60, 0, 1, b'a']);
//! // SUBSCRIBE, packet 1: the filter "a/#" at QoS 1.
//! let _ = decoder.push(&[0x82, 0x08, 0, 1, 0, 3, b'a', b'/', b'#', 1]);
//!
//! let Some(Ok(Packet::Connect(connect))) = decoder.next() else { panic!("not a CONNECT") };
//! assert_eq!(connect.client_id, "a");
//! assert_eq!(connect.keep_alive, 60);
//! let reply = Packet::ConnAck(ConnAck { session_present: false, code: ConnectReturnCode::Accepted });
//! assert_eq!(reply.to_bytes().unwrap(), [0x20, 0x02, 0, 0]);
//!
//! let Some(Ok(Packet::Subscribe(subscribe))) = decoder.next() else { panic!("not a SUBSCRIBE") };
//! assert_eq!(subscribe.filters, [("a/#".to_string(), QoS::AtLeastOnce)]);
//! let granted = subscribe.filters.iter().map(|(_, qos)| SubAckCode::Granted(*qos)).collect();
//! let reply = Packet::SubAck(SubAck { packet_id: subscribe.packet_id, codes: granted });
//! assert_eq!(reply.to_bytes().unwrap(), [0x90, 0x03, 0, 1, 1]);
//! assert!(decoder.next().is_none());
//!
//! // A message published to "a/b/c" goes to this subscriber.
//! assert!(topic_matches("a/#", "a/b/c"));
//! // Wildcards at the start never match topics that begin with '$'.
//! assert!(!topic_matches("#", "$SYS/broker/uptime"));
//! ```

use fictionet::stdlib::codec::{Reader, Trailing, Truncated, Wire, leb128};

/// The TCP port MQTT brokers listen on, without TLS.
pub const PORT: u16 = 1883;
/// The protocol name a 3.1.1 CONNECT carries.
pub const PROTOCOL_NAME: &str = "MQTT";
/// The protocol name MQTT 3.1 used. A CONNECT with it is answered as an
/// unsupported version.
pub const PROTOCOL_NAME_V31: &str = "MQIsdp";
/// The protocol level of MQTT 3.1.1, the only one this module reads.
pub const PROTOCOL_LEVEL: u8 = 4;
/// The largest remaining length: what four bytes of the variable-length
/// integer can hold.
pub const MAX_REMAINING_LENGTH: usize = 268_435_455;
/// The most bytes the remaining length takes.
pub const MAX_REMAINING_LENGTH_BYTES: usize = 4;
/// The longest packet: the first byte, four length bytes, and the largest
/// remaining length.
pub const MAX_PACKET: usize = 1 + MAX_REMAINING_LENGTH_BYTES + MAX_REMAINING_LENGTH;
/// The longest packet a [`Stream<codec::Frames<Packet>>`](fictionet::stdlib::codec::Stream) takes unless told otherwise: 1 MiB.
pub const DEFAULT_MAX_PACKET: usize = 1 << 20;
/// The longest UTF-8 string or binary field, in bytes: its length is a
/// 16-bit number.
pub const MAX_STRING: usize = 65_535;

/// Packet type numbers: the high four bits of a packet's first byte.
pub mod packet_type {
    /// A client asks to connect.
    pub const CONNECT: u8 = 1;
    /// The broker answers a CONNECT.
    pub const CONNACK: u8 = 2;
    /// A message, in either direction.
    pub const PUBLISH: u8 = 3;
    /// Acknowledges a QoS 1 PUBLISH.
    pub const PUBACK: u8 = 4;
    /// The first answer to a QoS 2 PUBLISH.
    pub const PUBREC: u8 = 5;
    /// Answers a PUBREC.
    pub const PUBREL: u8 = 6;
    /// Answers a PUBREL, which ends a QoS 2 exchange.
    pub const PUBCOMP: u8 = 7;
    /// A client asks for messages on topic filters.
    pub const SUBSCRIBE: u8 = 8;
    /// The broker answers a SUBSCRIBE.
    pub const SUBACK: u8 = 9;
    /// A client stops receiving messages on topic filters.
    pub const UNSUBSCRIBE: u8 = 10;
    /// The broker answers an UNSUBSCRIBE.
    pub const UNSUBACK: u8 = 11;
    /// A client checks the connection is alive.
    pub const PINGREQ: u8 = 12;
    /// The broker answers a PINGREQ.
    pub const PINGRESP: u8 = 13;
    /// A client says it is closing the connection.
    pub const DISCONNECT: u8 = 14;
}

/// A quality of service level: how hard the sender tries to deliver a
/// message.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum QoS {
    /// Level 0: sent once, never acknowledged.
    AtMostOnce,
    /// Level 1: sent until a PUBACK comes, so it may arrive twice.
    AtLeastOnce,
    /// Level 2: delivered once, through PUBREC, PUBREL and PUBCOMP.
    ExactlyOnce,
}

impl QoS {
    /// The level's number, 0 to 2.
    pub fn level(self) -> u8 {
        match self {
            QoS::AtMostOnce => 0,
            QoS::AtLeastOnce => 1,
            QoS::ExactlyOnce => 2,
        }
    }

    /// The level numbered `n`, or `None` for 3 and above.
    pub fn from_level(n: u8) -> Option<QoS> {
        match n {
            0 => Some(QoS::AtMostOnce),
            1 => Some(QoS::AtLeastOnce),
            2 => Some(QoS::ExactlyOnce),
            _ => None,
        }
    }
}

/// The message a broker publishes for a client whose connection ends
/// without a DISCONNECT.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Will {
    /// The topic name it is published to. It has no wildcards.
    pub topic: String,
    /// The message itself, at most [`MAX_STRING`] bytes.
    pub message: Vec<u8>,
    /// The QoS it is published at.
    pub qos: QoS,
    /// Whether the broker keeps it as the topic's retained message.
    pub retain: bool,
}

/// A CONNECT packet: the first packet a client sends.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Connect {
    /// Whether the broker drops any session it holds for this client and
    /// starts a new one, ended when the connection ends.
    pub clean_session: bool,
    /// The longest time, in seconds, the client may stay silent. 0 turns
    /// the check off.
    pub keep_alive: u16,
    /// The client identifier. It may be empty. The standard says a broker
    /// answers an empty identifier without `clean_session` with
    /// [`ConnectReturnCode::IdentifierRejected`]; that choice is left to
    /// the world, so the reader accepts it, and the writer writes it, so
    /// any CONNECT read can be written back. A world playing a client
    /// sets `clean_session` with an empty identifier.
    pub client_id: String,
    /// The will message, if the client set one.
    pub will: Option<Will>,
    /// The user name, if the client sent one.
    pub username: Option<String>,
    /// The password, if the client sent one. A password needs a user name.
    pub password: Option<Vec<u8>>,
}

/// How a broker answers a CONNECT.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ConnectReturnCode {
    /// 0: the connection is accepted.
    Accepted,
    /// 1: the broker does not speak the protocol level the client asked for.
    UnacceptableProtocolVersion,
    /// 2: the client identifier is not allowed.
    IdentifierRejected,
    /// 3: the MQTT service is not available.
    ServerUnavailable,
    /// 4: the user name or password is malformed.
    BadUsernameOrPassword,
    /// 5: the client may not connect.
    NotAuthorized,
}

impl ConnectReturnCode {
    /// The code's number.
    pub fn code(self) -> u8 {
        match self {
            ConnectReturnCode::Accepted => 0,
            ConnectReturnCode::UnacceptableProtocolVersion => 1,
            ConnectReturnCode::IdentifierRejected => 2,
            ConnectReturnCode::ServerUnavailable => 3,
            ConnectReturnCode::BadUsernameOrPassword => 4,
            ConnectReturnCode::NotAuthorized => 5,
        }
    }

    /// The code numbered `c`, or `None` for the reserved numbers, 6 to 255.
    pub fn from_code(c: u8) -> Option<ConnectReturnCode> {
        Some(match c {
            0 => ConnectReturnCode::Accepted,
            1 => ConnectReturnCode::UnacceptableProtocolVersion,
            2 => ConnectReturnCode::IdentifierRejected,
            3 => ConnectReturnCode::ServerUnavailable,
            4 => ConnectReturnCode::BadUsernameOrPassword,
            5 => ConnectReturnCode::NotAuthorized,
            _ => return None,
        })
    }
}

/// A CONNACK packet: the broker's answer to a CONNECT.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConnAck {
    /// Whether the broker still holds a session for this client. The
    /// standard allows it only when the connection is accepted, so the
    /// writer refuses it with any other code.
    pub session_present: bool,
    /// Whether the connection is accepted, and why not.
    pub code: ConnectReturnCode,
}

/// A PUBLISH packet: a message, from a client to the broker or from the
/// broker to a subscriber.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Publish {
    /// Whether this is a resend of a message sent before. Only QoS 1 and 2
    /// messages may set it.
    pub dup: bool,
    /// The QoS it is sent at.
    pub qos: QoS,
    /// Whether the broker keeps it as the topic's retained message.
    pub retain: bool,
    /// The topic name. It is not empty and has no wildcards.
    pub topic: String,
    /// The packet identifier: `Some` and not 0 for QoS 1 and 2, and `None`
    /// for QoS 0.
    pub packet_id: Option<u16>,
    /// The message itself. It may be empty.
    pub payload: Vec<u8>,
}

/// A SUBSCRIBE packet: a client asks for the messages on some topic
/// filters.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Subscribe {
    /// The packet identifier, not 0. The SUBACK carries it back.
    pub packet_id: u16,
    /// Each topic filter, with the highest QoS the client wants messages on
    /// it sent at. There is at least one.
    pub filters: Vec<(String, QoS)>,
}

/// What a broker granted for one topic filter of a SUBSCRIBE.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SubAckCode {
    /// The subscription is made, and messages on it are sent at most at
    /// this QoS.
    Granted(QoS),
    /// The subscription is refused (code 0x80).
    Failure,
}

impl SubAckCode {
    /// The code's byte.
    pub fn code(self) -> u8 {
        match self {
            SubAckCode::Granted(qos) => qos.level(),
            SubAckCode::Failure => 0x80,
        }
    }

    /// The code for byte `c`, or `None` for a reserved byte.
    pub fn from_code(c: u8) -> Option<SubAckCode> {
        match c {
            0x80 => Some(SubAckCode::Failure),
            c => QoS::from_level(c).map(SubAckCode::Granted),
        }
    }
}

/// A SUBACK packet: the broker's answer to a SUBSCRIBE.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubAck {
    /// The packet identifier of the SUBSCRIBE it answers, not 0.
    pub packet_id: u16,
    /// One code for each topic filter, in the SUBSCRIBE's order. As a
    /// SUBSCRIBE has at least one filter, there is at least one code.
    pub codes: Vec<SubAckCode>,
}

/// An UNSUBSCRIBE packet: a client stops receiving messages on some topic
/// filters.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unsubscribe {
    /// The packet identifier, not 0. The UNSUBACK carries it back.
    pub packet_id: u16,
    /// The topic filters, as the client subscribed to them. There is at
    /// least one.
    pub filters: Vec<String>,
}

/// One MQTT control packet. The variants that carry a `u16` carry only a
/// packet identifier, which is never 0.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Packet {
    /// A client asks to connect.
    Connect(Connect),
    /// The broker answers a CONNECT.
    ConnAck(ConnAck),
    /// A message.
    Publish(Publish),
    /// Acknowledges the QoS 1 PUBLISH with this packet identifier.
    PubAck(u16),
    /// Answers the QoS 2 PUBLISH with this packet identifier.
    PubRec(u16),
    /// Answers the PUBREC with this packet identifier.
    PubRel(u16),
    /// Answers the PUBREL with this packet identifier.
    PubComp(u16),
    /// A client asks for messages on topic filters.
    Subscribe(Subscribe),
    /// The broker answers a SUBSCRIBE.
    SubAck(SubAck),
    /// A client stops receiving messages on topic filters.
    Unsubscribe(Unsubscribe),
    /// Answers the UNSUBSCRIBE with this packet identifier.
    UnsubAck(u16),
    /// A client checks the connection is alive.
    PingReq,
    /// The broker answers a PINGREQ.
    PingResp,
    /// A client says it is closing the connection.
    Disconnect,
}

/// Why bytes are not an MQTT 3.1.1 packet, or why a packet cannot be
/// written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The value cannot be written without changing it.
    Unwritable,
    /// The packet type was 0 or 15, which are reserved.
    ReservedType(u8),
    /// The four flag bits were wrong for the packet type: not the fixed
    /// value the type requires, or, for PUBLISH, QoS 3 or DUP at QoS 0.
    Flags {
        /// The packet type.
        packet_type: u8,
        /// The four flag bits.
        flags: u8,
    },
    /// The remaining length ran past four bytes.
    RemainingLength,
    /// The packet is longer than the reader allows.
    TooLarge {
        /// The whole packet's length in bytes.
        size: usize,
        /// The most allowed.
        max: usize,
    },
    /// A field ran past the end of the packet.
    Truncated,
    /// Bytes were left after the packet's last field.
    TrailingBytes,
    /// A string was not well-formed UTF-8.
    Utf8,
    /// A string held the character U+0000, which MQTT forbids.
    NullChar,
    /// A string or binary field was longer than [`MAX_STRING`]
    /// bytes. It holds the length.
    TooLong(usize),
    /// A CONNECT named a protocol other than MQTT.
    ProtocolName,
    /// A CONNECT asked for a protocol level other than 4, such as 3 (MQTT
    /// 3.1) or 5 (MQTT 5), or named MQTT 3.1's protocol, `MQIsdp`, at any
    /// level. It holds the level. A broker answers it with
    /// [`ConnectReturnCode::UnacceptableProtocolVersion`].
    UnsupportedVersion(u8),
    /// A CONNECT's flags byte broke a rule: the reserved bit set, will QoS
    /// or retain without a will, will QoS 3, or a password without a user
    /// name.
    ConnectFlags(u8),
    /// A CONNACK's flags byte had reserved bits set, or said a session is
    /// present on a refused connection.
    ConnAckFlags(u8),
    /// A CONNACK or SUBACK return code was reserved.
    ReturnCode(u8),
    /// A packet identifier was 0.
    PacketIdZero,
    /// A topic name was empty or had a wildcard.
    TopicName,
    /// A topic filter was empty, or used a wildcard in a way the standard
    /// does not allow.
    TopicFilter,
    /// A SUBSCRIBE or UNSUBSCRIBE carried no topic filters, or a SUBACK no
    /// return codes.
    EmptySubscription,
    /// A SUBSCRIBE's requested QoS byte had reserved bits set, or asked for
    /// QoS 3.
    SubscribeOptions(u8),
}

fictionet::error_display!(Error, f, {
    Error::Unwritable => f.write_str("MQTT value cannot be written without changing it"),
    Error::ReservedType(t) => write!(f, "reserved packet type {t}"),
    Error::Flags { packet_type, flags } => {
        write!(
            f,
            "flags {flags:#06b} not allowed on packet type {packet_type}"
        )
    }
    Error::RemainingLength => f.write_str("remaining length longer than four bytes"),
    Error::TooLarge { size, max } => {
        write!(f, "packet of {size} bytes, over the limit of {max}")
    }
    Error::Truncated => f.write_str("a field runs past the end of the packet"),
    Error::TrailingBytes => f.write_str("bytes left after the packet's last field"),
    Error::Utf8 => f.write_str("string is not well-formed UTF-8"),
    Error::NullChar => f.write_str("string holds U+0000"),
    Error::TooLong(n) => write!(f, "field of {n} bytes, over the limit of {MAX_STRING}"),
    Error::ProtocolName => f.write_str("protocol name is not MQTT"),
    Error::UnsupportedVersion(v) => {
        write!(
            f,
            "protocol version not supported (level {v}); only MQTT 3.1.1, level 4 named MQTT, is read"
        )
    }
    Error::ConnectFlags(b) => write!(f, "CONNECT flags {b:#010b} break the rules"),
    Error::ConnAckFlags(b) => write!(f, "CONNACK flags {b:#010b} break the rules"),
    Error::ReturnCode(c) => write!(f, "reserved return code {c:#04x}"),
    Error::PacketIdZero => f.write_str("packet identifier 0"),
    Error::TopicName => f.write_str("topic name is empty or has a wildcard"),
    Error::TopicFilter => f.write_str("topic filter is empty or misuses a wildcard"),
    Error::EmptySubscription => f.write_str("no topic filters or return codes"),
    Error::SubscribeOptions(b) => write!(f, "requested QoS byte {b:#04x} is not 0, 1 or 2"),
});

/// Reads the remaining length at the start of `b`. It returns `Ok(None)` if
/// `b` holds only part of it, and otherwise the length and how many bytes
/// it took. An encoding longer than it needs to be is read, as the 3.1.1
/// standard does not forbid it.
fn read_remaining_length(b: &[u8]) -> Result<Option<(usize, usize)>, Error> {
    let mut bytes = b.iter().copied();
    match leb128::decode_with(
        || bytes.next().ok_or(Error::Truncated),
        MAX_REMAINING_LENGTH_BYTES,
        MAX_REMAINING_LENGTH as u64,
        Error::RemainingLength,
    ) {
        Ok(value) => Ok(Some((value as usize, b.len() - bytes.len()))),
        Err(Error::Truncated) => Ok(None),
        Err(error) => Err(error),
    }
}

/// MQTT's base-128 remaining length, from zero through [`MAX_REMAINING_LENGTH`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RemainingLength(
    /// The number of bytes following the fixed header.
    pub usize,
);

impl Wire for RemainingLength {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one length. Accepts encodings longer than necessary, as MQTT
    /// 3.1.1 permits. Refuses incomplete, excessive, or trailing bytes.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        match read_remaining_length(bytes)? {
            Some((n, used)) if used == bytes.len() => Ok(Self(n)),
            Some(_) => Err(Error::TrailingBytes),
            None => Err(Error::Truncated),
        }
    }

    /// Appends a length. Refuses values above [`MAX_REMAINING_LENGTH`].
    /// Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.0 > MAX_REMAINING_LENGTH {
            return Err(Error::Unwritable);
        }
        leb128::encode_with(self.0 as u64, |byte| out.push(byte));
        Ok(())
    }
}

/// Checks a UTF-8 string field's rules: at most [`MAX_STRING`] bytes, and
/// no U+0000. A Rust string is always well-formed UTF-8.
pub fn check_string(s: &str) -> Result<(), Error> {
    if s.len() > MAX_STRING {
        return Err(Error::TooLong(s.len()));
    }
    if s.contains('\0') {
        return Err(Error::NullChar);
    }
    Ok(())
}

/// Checks a topic name, as PUBLISH and a will carry it: a valid string, at
/// least one character long, with no `+` or `#`.
pub fn check_topic_name(topic: &str) -> Result<(), Error> {
    check_string(topic)?;
    if topic.is_empty() || topic.contains(['+', '#']) {
        return Err(Error::TopicName);
    }
    Ok(())
}

/// Checks a topic filter, as SUBSCRIBE and UNSUBSCRIBE carry it: a valid
/// string, at least one character long, where `+` fills a whole level and
/// `#` fills the last level.
pub fn check_topic_filter(filter: &str) -> Result<(), Error> {
    check_string(filter)?;
    if filter.is_empty() {
        return Err(Error::TopicFilter);
    }
    let mut levels = filter.split('/').peekable();
    while let Some(level) = levels.next() {
        let ok = match level {
            "#" => levels.peek().is_none(),
            "+" => true,
            other => !other.contains(['+', '#']),
        };
        if !ok {
            return Err(Error::TopicFilter);
        }
    }
    Ok(())
}

/// Whether a message published to `topic` goes to a subscription on
/// `filter`, by section 4.7 of the standard. `+` matches exactly one
/// level, which may be empty. `#` matches the level it stands in for and
/// every level below, and also its parent: `a/#` matches `a`. A filter
/// that starts with a wildcard does not match a topic that starts with
/// `$`, such as `$SYS/broker/uptime`. An invalid filter or topic name
/// matches nothing.
pub fn topic_matches(filter: &str, topic: &str) -> bool {
    if check_topic_filter(filter).is_err() || check_topic_name(topic).is_err() {
        return false;
    }
    if topic.starts_with('$') && filter.starts_with(['+', '#']) {
        return false;
    }
    let mut topic_levels = topic.split('/');
    for f in filter.split('/') {
        if f == "#" {
            return true;
        }
        let Some(t) = topic_levels.next() else {
            return false;
        };
        if f != "+" && f != t {
            return false;
        }
    }
    topic_levels.next().is_none()
}

/// The checks on a packet's first byte: a type that is not reserved, and
/// the flags that type allows.
fn check_first_byte(byte: u8) -> Result<(), Error> {
    let (t, flags) = (byte >> 4, byte & 0x0f);
    let ok = match t {
        0 | 15 => return Err(Error::ReservedType(t)),
        packet_type::PUBLISH => {
            let qos = (flags >> 1) & 3;
            qos != 3 && !(qos == 0 && flags & 0x08 != 0)
        }
        packet_type::PUBREL | packet_type::SUBSCRIBE | packet_type::UNSUBSCRIBE => flags == 0x02,
        _ => flags == 0,
    };
    if ok {
        Ok(())
    } else {
        Err(Error::Flags {
            packet_type: t,
            flags,
        })
    }
}

/// Finds the packet at the start of `b`: its first byte and where its body
/// is. It returns `Ok(None)` if `b` holds only part of it, and an error as
/// soon as the bytes so far show one.
fn frame(b: &[u8], max: usize) -> Result<Option<(u8, std::ops::Range<usize>)>, Error> {
    let Some(&first) = b.first() else {
        return Ok(None);
    };
    check_first_byte(first)?;
    let Some((length, used)) = read_remaining_length(&b[1..])? else {
        return Ok(None);
    };
    let start = 1 + used;
    // At most 5 + 268,435,455, so this cannot overflow.
    let end = start + length;
    if end > max {
        return Err(Error::TooLarge { size: end, max });
    }
    if b.len() < end {
        return Ok(None);
    }
    Ok(Some((first, start..end)))
}

trait ReadFields<'a> {
    fn packet_id(&mut self) -> Result<u16, Error>;
    fn binary(&mut self) -> Result<&'a [u8], Error>;
    fn string(&mut self) -> Result<String, Error>;
}

impl<'a> ReadFields<'a> for Reader<'a> {
    fn packet_id(&mut self) -> Result<u16, Error> {
        match self.u16_be()? {
            0 => Err(Error::PacketIdZero),
            id => Ok(id),
        }
    }

    fn binary(&mut self) -> Result<&'a [u8], Error> {
        self.length_prefixed_u16_be().map_err(Error::from)
    }

    fn string(&mut self) -> Result<String, Error> {
        let s = std::str::from_utf8(self.binary()?).map_err(|_| Error::Utf8)?;
        check_string(s)?;
        Ok(s.to_owned())
    }
}

/// Where a writer puts a packet's bytes: a buffer, or a counter that
/// only adds up their length, so a size can be checked before anything is
/// allocated.
trait Sink {
    fn put(&mut self, b: &[u8]);
}

impl Sink for Vec<u8> {
    fn put(&mut self, b: &[u8]) {
        self.extend_from_slice(b);
    }
}

/// Counts bytes. It saturates, so any total past the largest packet is
/// still past it.
struct Count(usize);

impl Sink for Count {
    fn put(&mut self, b: &[u8]) {
        self.0 = self.0.saturating_add(b.len());
    }
}

fn put_u16(out: &mut impl Sink, n: u16) {
    out.put(&n.to_be_bytes());
}

fn put_binary(out: &mut impl Sink, b: &[u8]) -> Result<(), Error> {
    let n = u16::try_from(b.len()).map_err(|_| Error::TooLong(b.len()))?;
    put_u16(out, n);
    out.put(b);
    Ok(())
}

fn put_string(out: &mut impl Sink, s: &str) -> Result<(), Error> {
    check_string(s)?;
    put_binary(out, s.as_bytes())
}

fn put_packet_id(out: &mut impl Sink, id: u16) -> Result<(), Error> {
    if id == 0 {
        return Err(Error::PacketIdZero);
    }
    put_u16(out, id);
    Ok(())
}

/// How many bytes the remaining length `n` takes, written as
/// [`RemainingLength`] writes it.
fn remaining_length_len(n: usize) -> usize {
    match n {
        0..=127 => 1,
        128..=16_383 => 2,
        16_384..=2_097_151 => 3,
        _ => 4,
    }
}

impl Packet {
    /// Reads the packet at the start of `b`. It returns `Ok(None)` if `b`
    /// holds only part of one, and otherwise the packet and how many bytes
    /// of `b` it took. A bad first byte or remaining length is an error as
    /// soon as it arrives, before the rest of the packet.
    fn parse_prefix(b: &[u8]) -> Result<Option<(Packet, usize)>, Error> {
        let Some((first, body)) = frame(b, MAX_PACKET)? else {
            return Ok(None);
        };
        let end = body.end;
        Ok(Some((parse_body(first, &b[body])?, end)))
    }

    /// The packet's type number, from [`packet_type`].
    pub fn packet_type(&self) -> u8 {
        use packet_type::*;
        match self {
            Packet::Connect(_) => CONNECT,
            Packet::ConnAck(_) => CONNACK,
            Packet::Publish(_) => PUBLISH,
            Packet::PubAck(_) => PUBACK,
            Packet::PubRec(_) => PUBREC,
            Packet::PubRel(_) => PUBREL,
            Packet::PubComp(_) => PUBCOMP,
            Packet::Subscribe(_) => SUBSCRIBE,
            Packet::SubAck(_) => SUBACK,
            Packet::Unsubscribe(_) => UNSUBSCRIBE,
            Packet::UnsubAck(_) => UNSUBACK,
            Packet::PingReq => PINGREQ,
            Packet::PingResp => PINGRESP,
            Packet::Disconnect => DISCONNECT,
        }
    }

    /// How many bytes [`Packet::to_bytes`] writes, header included, or the
    /// error it returns. It allocates nothing, so a world can check a
    /// packet against a peer's limit before writing it.
    pub fn encoded_len(&self) -> Result<usize, Error> {
        let (_, body) = self.measure().map_err(|_| Error::Unwritable)?;
        Ok(1 + remaining_length_len(body) + body)
    }

    /// Checks the packet without writing it: its flag bits, and the length
    /// of its body, which is at most [`MAX_REMAINING_LENGTH`].
    fn measure(&self) -> Result<(u8, usize), Error> {
        let mut count = Count(0);
        let flags = self.write_body(&mut count)?;
        if count.0 > MAX_REMAINING_LENGTH {
            return Err(Error::TooLarge {
                size: count.0,
                max: MAX_REMAINING_LENGTH,
            });
        }
        Ok((flags, count.0))
    }

    /// Checks the packet and puts its body, everything after the remaining
    /// length, into `body`. It returns the four flag bits of the first
    /// byte.
    fn write_body(&self, body: &mut impl Sink) -> Result<u8, Error> {
        let mut flags = 0u8;
        match self {
            Packet::Connect(c) => {
                let mut connect_flags = 0u8;
                if c.clean_session {
                    connect_flags |= 0x02;
                }
                if let Some(w) = &c.will {
                    connect_flags |= 0x04 | (w.qos.level() << 3);
                    if w.retain {
                        connect_flags |= 0x20;
                    }
                }
                if c.username.is_some() {
                    connect_flags |= 0x80;
                }
                if c.password.is_some() {
                    connect_flags |= 0x40;
                    if c.username.is_none() {
                        return Err(Error::ConnectFlags(connect_flags));
                    }
                }
                put_string(body, PROTOCOL_NAME)?;
                body.put(&[PROTOCOL_LEVEL, connect_flags]);
                put_u16(body, c.keep_alive);
                put_string(body, &c.client_id)?;
                if let Some(w) = &c.will {
                    check_topic_name(&w.topic)?;
                    put_string(body, &w.topic)?;
                    put_binary(body, &w.message)?;
                }
                if let Some(u) = &c.username {
                    put_string(body, u)?;
                }
                if let Some(p) = &c.password {
                    put_binary(body, p)?;
                }
            }
            Packet::ConnAck(a) => {
                if a.session_present && a.code != ConnectReturnCode::Accepted {
                    return Err(Error::ConnAckFlags(1));
                }
                body.put(&[u8::from(a.session_present), a.code.code()]);
            }
            Packet::Publish(p) => {
                flags = (u8::from(p.dup) << 3) | (p.qos.level() << 1) | u8::from(p.retain);
                if p.dup && p.qos == QoS::AtMostOnce {
                    return Err(Error::Flags {
                        packet_type: packet_type::PUBLISH,
                        flags,
                    });
                }
                check_topic_name(&p.topic)?;
                put_string(body, &p.topic)?;
                match (p.qos, p.packet_id) {
                    (QoS::AtMostOnce, None) => {}
                    (QoS::AtLeastOnce | QoS::ExactlyOnce, Some(id)) => put_packet_id(body, id)?,
                    _ => return Err(Error::Unwritable),
                }
                body.put(&p.payload);
            }
            Packet::PubAck(id)
            | Packet::PubRec(id)
            | Packet::PubComp(id)
            | Packet::UnsubAck(id) => {
                put_packet_id(body, *id)?;
            }
            Packet::PubRel(id) => {
                flags = 0x02;
                put_packet_id(body, *id)?;
            }
            Packet::Subscribe(s) => {
                flags = 0x02;
                put_packet_id(body, s.packet_id)?;
                if s.filters.is_empty() {
                    return Err(Error::EmptySubscription);
                }
                for (filter, qos) in &s.filters {
                    check_topic_filter(filter)?;
                    put_string(body, filter)?;
                    body.put(&[qos.level()]);
                }
            }
            Packet::SubAck(s) => {
                put_packet_id(body, s.packet_id)?;
                if s.codes.is_empty() {
                    return Err(Error::EmptySubscription);
                }
                for c in &s.codes {
                    body.put(&[c.code()]);
                }
            }
            Packet::Unsubscribe(u) => {
                flags = 0x02;
                put_packet_id(body, u.packet_id)?;
                if u.filters.is_empty() {
                    return Err(Error::EmptySubscription);
                }
                for filter in &u.filters {
                    check_topic_filter(filter)?;
                    put_string(body, filter)?;
                }
            }
            Packet::PingReq | Packet::PingResp | Packet::Disconnect => {}
        }
        Ok(flags)
    }
}

/// Reads a packet's body, given its first byte, which [`frame`] checked.
fn parse_body(first: u8, body: &[u8]) -> Result<Packet, Error> {
    let mut r = Reader::new(body);
    let flags = first & 0x0f;
    let packet = match first >> 4 {
        packet_type::CONNECT => Packet::Connect(parse_connect(&mut r)?),
        packet_type::CONNACK => {
            let ack_flags = r.u8()?;
            let raw = r.u8()?;
            let code = ConnectReturnCode::from_code(raw).ok_or(Error::ReturnCode(raw))?;
            if ack_flags & 0xfe != 0 || (ack_flags & 1 != 0 && code != ConnectReturnCode::Accepted)
            {
                return Err(Error::ConnAckFlags(ack_flags));
            }
            Packet::ConnAck(ConnAck {
                session_present: ack_flags & 1 != 0,
                code,
            })
        }
        packet_type::PUBLISH => {
            // The first byte's check has ruled out QoS 3.
            let qos = QoS::from_level((flags >> 1) & 3).ok_or(Error::Flags {
                packet_type: packet_type::PUBLISH,
                flags,
            })?;
            let topic = r.string()?;
            check_topic_name(&topic)?;
            let packet_id = if qos == QoS::AtMostOnce {
                None
            } else {
                Some(r.packet_id()?)
            };
            Packet::Publish(Publish {
                dup: flags & 0x08 != 0,
                qos,
                retain: flags & 0x01 != 0,
                topic,
                packet_id,
                payload: r.rest().to_vec(),
            })
        }
        packet_type::PUBACK => Packet::PubAck(r.packet_id()?),
        packet_type::PUBREC => Packet::PubRec(r.packet_id()?),
        packet_type::PUBREL => Packet::PubRel(r.packet_id()?),
        packet_type::PUBCOMP => Packet::PubComp(r.packet_id()?),
        packet_type::UNSUBACK => Packet::UnsubAck(r.packet_id()?),
        packet_type::SUBSCRIBE => {
            let packet_id = r.packet_id()?;
            let mut filters = Vec::new();
            while !r.is_empty() {
                let filter = r.string()?;
                check_topic_filter(&filter)?;
                let options = r.u8()?;
                let qos = match QoS::from_level(options) {
                    Some(q) => q,
                    None => return Err(Error::SubscribeOptions(options)),
                };
                filters.push((filter, qos));
            }
            if filters.is_empty() {
                return Err(Error::EmptySubscription);
            }
            Packet::Subscribe(Subscribe { packet_id, filters })
        }
        packet_type::SUBACK => {
            let packet_id = r.packet_id()?;
            let codes = r
                .rest()
                .iter()
                .map(|&c| SubAckCode::from_code(c).ok_or(Error::ReturnCode(c)))
                .collect::<Result<Vec<_>, _>>()?;
            if codes.is_empty() {
                return Err(Error::EmptySubscription);
            }
            Packet::SubAck(SubAck { packet_id, codes })
        }
        packet_type::UNSUBSCRIBE => {
            let packet_id = r.packet_id()?;
            let mut filters = Vec::new();
            while !r.is_empty() {
                let filter = r.string()?;
                check_topic_filter(&filter)?;
                filters.push(filter);
            }
            if filters.is_empty() {
                return Err(Error::EmptySubscription);
            }
            Packet::Unsubscribe(Unsubscribe { packet_id, filters })
        }
        packet_type::PINGREQ => Packet::PingReq,
        packet_type::PINGRESP => Packet::PingResp,
        packet_type::DISCONNECT => Packet::Disconnect,
        t => return Err(Error::ReservedType(t)),
    };
    r.finish()?;
    Ok(packet)
}

fn parse_connect(r: &mut Reader<'_>) -> Result<Connect, Error> {
    let name = r.string()?;
    if name != PROTOCOL_NAME && name != PROTOCOL_NAME_V31 {
        return Err(Error::ProtocolName);
    }
    let level = r.u8()?;
    if name != PROTOCOL_NAME || level != PROTOCOL_LEVEL {
        return Err(Error::UnsupportedVersion(level));
    }
    let flags = r.u8()?;
    let (has_will, will_qos, will_retain) =
        (flags & 0x04 != 0, (flags >> 3) & 3, flags & 0x20 != 0);
    let (has_user, has_password) = (flags & 0x80 != 0, flags & 0x40 != 0);
    let bad = flags & 0x01 != 0
        || will_qos == 3
        || (!has_will && (will_qos != 0 || will_retain))
        || (has_password && !has_user);
    if bad {
        return Err(Error::ConnectFlags(flags));
    }
    let keep_alive = r.u16_be()?;
    let client_id = r.string()?;
    let will = if has_will {
        let topic = r.string()?;
        check_topic_name(&topic)?;
        let message = r.binary()?.to_vec();
        let qos = QoS::from_level(will_qos).ok_or(Error::ConnectFlags(flags))?;
        Some(Will {
            topic,
            message,
            qos,
            retain: will_retain,
        })
    } else {
        None
    };
    let username = if has_user { Some(r.string()?) } else { None };
    let password = if has_password {
        Some(r.binary()?.to_vec())
    } else {
        None
    };
    Ok(Connect {
        clean_session: flags & 0x02 != 0,
        keep_alive,
        client_id,
        will,
        username,
        password,
    })
}

impl Wire for Packet {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one packet, bounded by [`MAX_PACKET`].
    /// Refuses invalid headers or fields, incomplete packets, and trailing bytes.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        match Self::parse_prefix(bytes)? {
            Some((packet, used)) if used == bytes.len() => Ok(packet),
            Some(_) => Err(Error::TrailingBytes),
            None => Err(Error::Truncated),
        }
    }

    /// Appends a packet. Refuses invalid topics, flags, identifiers, strings,
    /// and size limits. Leaves `out` unchanged on error.
    /// A [`Stream<codec::Frames<Packet>>`](fictionet::stdlib::codec::Stream) with a smaller limit may
    /// still refuse a large packet. The size is checked before anything is allocated.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let (flags, body) = self.measure().map_err(|_| Error::Unwritable)?;
        let mut bytes = Vec::with_capacity(1 + remaining_length_len(body) + body);
        bytes.push((self.packet_type() << 4) | flags);
        RemainingLength(body).write(&mut bytes)?;
        self.write_body(&mut bytes).map_err(|_| Error::Unwritable)?;
        out.extend_from_slice(&bytes);
        Ok(())
    }
}

fictionet::prefixed! {
    /// Reads MQTT packets without retaining input bytes.
    ///
    /// Use with [`fictionet::stdlib::codec::Stream`] for bounded input and one-time errors.
    /// Header and body errors end the stream.
    /// Partial packets return [`fictionet::stdlib::codec::Step::Need`], including at EOF. The driver
    /// reports truncation.
    ///
    /// ```
    /// use fictionet::stdlib::codec::Frames;
    /// use fictionet::stdlib::protocols::mqtt::Packet;
    /// use fictionet::stdlib::codec::{Stream, Wire};
    ///
    /// let bytes = Wire::to_bytes(&Packet::PingReq)?;
    /// let mut stream = Stream::new(Frames::<Packet>::new());
    /// assert_eq!(stream.push(&bytes), bytes.len());
    /// assert_eq!(stream.next(), Some(Ok(Packet::PingReq)));
    /// stream.end();
    /// assert_eq!(stream.next(), None);
    /// # Ok::<(), fictionet::stdlib::protocols::mqtt::Error>(())
    /// ```
    Packet => (Packet, Error, usize);
    name = "MQTT 3.1.1";
    default { DEFAULT_MAX_PACKET }
    normalize(limit) { limit.clamp(2, MAX_PACKET) }
    capacity(limit) { let limit = *limit;
        limit.max(1 + MAX_REMAINING_LENGTH_BYTES) }

    #[inline]
    fn parse_prefix(
        input: &[u8],
        limit: &Self::Limit,
    ) -> Result<Option<(Self::Item, usize)>, Self::Error> {
        let limit = *limit;
        let Some((first, body)) = frame(input, limit)? else {
            return Ok(None);
        };
        let used = body.end;
        let body = input.get(body).ok_or(Error::Truncated)?;
        Ok(Some((parse_body(first, body)?, used)))
    }
}

fictionet::codec_from!(Error, Truncated, |_| Error::Truncated);

fictionet::codec_from!(Error, Trailing, |_| Error::TrailingBytes);

