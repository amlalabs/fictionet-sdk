//! BGP-4: reading and writing messages, from OPEN to ROUTE-REFRESH, with
//! no I/O.
//!
//! `Frame` implements `Wire` and supports `codec::Frames<Frame>` stream
//! decoding. `Context` holds negotiated parsing options. There is no peer
//! session or routing server layer. Timers, message ordering, route selection, and
//! TCP belong to the caller.
//!
//! BGP is how networks on the Internet tell each other which addresses
//! they can reach. Two routers (speakers) hold a TCP connection, usually
//! on port 179, and send each other messages: an OPEN to start, then
//! UPDATEs that announce and withdraw routes, KEEPALIVEs to show they are
//! still there, and a NOTIFICATION just before one of them closes the
//! connection because something went wrong. Every message starts with a
//! 19-byte header: 16 bytes of 0xFF, a length and a type. This module
//! follows RFC 4271 (BGP-4), RFC 4760 (multiprotocol routes), RFC 6793
//! (four-octet AS numbers), RFC 5492 (capabilities), RFC 2918 (route
//! refresh), RFC 4724 (the graceful restart capability), RFC 7606 (revised
//! UPDATE error handling), RFC 7607 (AS 0), RFC 7313 (enhanced route
//! refresh errors) and RFC 9072 (long OPEN optional parameters).
//!
//! Nothing here reads a socket. A world that plays a router passes the
//! bytes it reads from a TCP connection to [`Stream<codec::Frames<Frame>>`](fictionet::stdlib::codec::Stream),
//! gets [`Frame`]s back, and reads each one with [`Message::decode`].
//! It builds a reply with [`Message::to_frame`] and writes its bytes
//! back to the connection. Which routes exist,
//! which peers are welcome and when timers fire is up to world code.
//!
//! How an UPDATE reads depends on the session: once both speakers have
//! sent the four-octet AS capability, AS numbers in AS_PATH and
//! AGGREGATOR take four bytes instead of two. A [`Context`] says which,
//! and [`Context::negotiated`] works it out from the two OPEN messages.
//!
//! A message that breaks the specification gives an [`Error`]
//! whose [`Error::notification`] is the NOTIFICATION RFC 4271 sends before
//! it closes the connection. RFC 7606 closes the connection for fewer
//! UPDATE errors: most of them withdraw the UPDATE's routes or drop one
//! attribute instead. [`Update::receive`] reads an UPDATE that way.
//! Writers check the same rules and return an [`Error`] instead of
//! bytes a reader would refuse.
//!
//! ```
//! use fictionet::stdlib::codec::Frames;
//! use fictionet::stdlib::codec::{Stream, Wire, finish, pump};
//! use core::net::Ipv4Addr;
//! use fictionet::stdlib::protocols::bgp::{
//!     afi, safi, Attribute, Capability, Context, Message, Open, Origin, Prefix, Segment, SegmentKind,
//!     Update, AS_TRANS,
//! };
//!
//! // The agent's router opens a session as AS 65001.
//! let theirs = Open::new(65001, 90, Ipv4Addr::new(192, 0, 2, 1), vec![Capability::Multiprotocol {
//!     afi: afi::IPV4,
//!     safi: safi::UNICAST,
//! }]);
//! let mut stream = Stream::new(Frames::<fictionet::stdlib::protocols::bgp::Frame>::new());
//! let mut frames = Vec::new();
//! let bytes = Message::Open(theirs).to_frame(&Context::default()).and_then(|frame| frame.to_bytes()).unwrap();
//! pump(&mut stream, &bytes, |frame| frames.push(frame)).unwrap();
//! let frame = frames.pop().unwrap();
//! let Message::Open(open) = Message::decode(&frame, &Context::default()).unwrap() else {
//!     panic!("not an OPEN");
//! };
//! assert_eq!(open.asn(), 65001);
//!
//! // The world answers as AS 4200000000, which needs four octets.
//! let ours = Open::new(4_200_000_000, 90, Ipv4Addr::new(198, 51, 100, 1), vec![]);
//! assert_eq!(ours.my_as, AS_TRANS);
//! let negotiated = Context::negotiated(&ours, &open);
//! assert!(negotiated.four_octet_as);
//! let keepalive = Message::Keepalive.to_frame(&negotiated).and_then(|frame| frame.to_bytes()).unwrap();
//! assert_eq!(keepalive[16..], [0, 19, 4]);
//!
//! // Announce 203.0.113.0/24 with the world's AS as the whole path.
//! let update = Update {
//!     withdrawn: vec![],
//!     attributes: vec![
//!         Attribute::Origin(Origin::Igp),
//!         Attribute::AsPath(vec![Segment { kind: SegmentKind::Sequence, asns: vec![4_200_000_000] }]),
//!         Attribute::NextHop(Ipv4Addr::new(198, 51, 100, 1)),
//!     ],
//!     nlri: vec![Prefix::new(Ipv4Addr::new(203, 0, 113, 0).into(), 24).unwrap()],
//! };
//! let bytes = Message::Update(update.clone()).to_frame(&negotiated).and_then(|frame| frame.to_bytes()).unwrap();
//! // No withdrawn routes, then 20 bytes of attributes.
//! assert_eq!(bytes[19..23], [0, 0, 0, 20]);
//! // The prefix comes last: its length in bits, then 3 bytes.
//! assert_eq!(bytes[43..], [24, 203, 0, 113]);
//!
//! pump(&mut stream, &bytes, |frame| frames.push(frame)).unwrap();
//! let frame = frames.pop().unwrap();
//! assert_eq!(Message::decode(&frame, &negotiated), Ok(Message::Update(update)));
//! finish(&mut stream, |_| unreachable!()).unwrap();
//! ```

extern crate alloc;

use alloc::{vec, vec::Vec};
use core::net::{IpAddr, Ipv4Addr, Ipv6Addr};
use fictionet::stdlib::codec::{Reader, Truncated, Wire, be16, be32};

/// The TCP port BGP speakers listen on.
pub const PORT: u16 = 179;
/// The BGP version this module reads and writes.
pub const VERSION: u8 = 4;
/// The length of the marker that starts every message: 16 bytes of 0xFF.
pub const MARKER_LEN: usize = 16;
/// The length of the message header: the marker, a 2-byte length and a
/// 1-byte type.
pub const HEADER_LEN: usize = 19;
/// The longest message RFC 4271 allows, header included.
pub const MAX_MESSAGE_LEN: usize = 4096;
/// The longest body a message may carry after its header.
pub const MAX_BODY_LEN: usize = MAX_MESSAGE_LEN - HEADER_LEN;
/// The most bytes of optional parameters an OPEN carries in the format of
/// RFC 4271, and the most bytes one capability may hold: each length is
/// one byte. Longer parameters are written in the extended format of RFC
/// 9072, with two-byte lengths.
pub const MAX_PARAMETERS_LEN: usize = 255;
/// The most AS numbers one AS_PATH segment may hold: its count is one
/// byte.
pub const MAX_SEGMENT_ASNS: usize = 255;
/// The longest restart time the graceful restart capability can carry, in
/// seconds: the field is 12 bits.
pub const MAX_RESTART_TIME: u16 = 0x0fff;
/// The AS number a four-octet speaker puts in two-octet fields when its
/// real number does not fit (RFC 6793).
pub const AS_TRANS: u16 = 23456;

/// Message type codes.
pub mod kind {
    /// The first message each side sends.
    pub const OPEN: u8 = 1;
    /// Announces and withdraws routes.
    pub const UPDATE: u8 = 2;
    /// Reports an error just before the connection closes.
    pub const NOTIFICATION: u8 = 3;
    /// Shows the sender is still there.
    pub const KEEPALIVE: u8 = 4;
    /// Asks the peer to send its routes again (RFC 2918).
    pub const ROUTE_REFRESH: u8 = 5;
}

/// Address family identifiers this module reads prefixes for.
pub mod afi {
    /// IPv4.
    pub const IPV4: u16 = 1;
    /// IPv6.
    pub const IPV6: u16 = 2;
}

/// Subsequent address family identifiers this module reads prefixes for.
pub mod safi {
    /// Routes for unicast forwarding.
    pub const UNICAST: u8 = 1;
    /// Routes for multicast forwarding.
    pub const MULTICAST: u8 = 2;
}

/// Path attribute type codes.
pub mod attr {
    /// Where the route came from: IGP, EGP or incomplete.
    pub const ORIGIN: u8 = 1;
    /// The AS numbers the route passed through.
    pub const AS_PATH: u8 = 2;
    /// The IPv4 address to forward to.
    pub const NEXT_HOP: u8 = 3;
    /// The MULTI_EXIT_DISC: which of several links into an AS to prefer.
    pub const MED: u8 = 4;
    /// How much the sender's own AS prefers the route.
    pub const LOCAL_PREF: u8 = 5;
    /// Says a less specific route was chosen over more specific ones.
    pub const ATOMIC_AGGREGATE: u8 = 6;
    /// The AS and router that aggregated the route.
    pub const AGGREGATOR: u8 = 7;
    /// Community tags (RFC 1997).
    pub const COMMUNITIES: u8 = 8;
    /// Routes of other address families, with their next hop (RFC 4760).
    pub const MP_REACH_NLRI: u8 = 14;
    /// Withdrawn routes of other address families (RFC 4760).
    pub const MP_UNREACH_NLRI: u8 = 15;
    /// The four-octet AS path a two-octet session carries (RFC 6793).
    /// This module keeps it as an `Attribute::Unknown`, and checks it: it
    /// is dropped in a four-octet session or when it is malformed, as RFC
    /// 6793 section 6 says.
    pub const AS4_PATH: u8 = 17;
    /// The four-octet aggregator a two-octet session carries (RFC 6793).
    /// It is kept and checked like `AS4_PATH`.
    pub const AS4_AGGREGATOR: u8 = 18;
}

/// Path attribute flag bits.
pub mod flag {
    /// The attribute is optional, not well known.
    pub const OPTIONAL: u8 = 0x80;
    /// The attribute is passed on to other peers.
    pub const TRANSITIVE: u8 = 0x40;
    /// A router on the way did not recognize the optional transitive
    /// attribute.
    pub const PARTIAL: u8 = 0x20;
    /// The length field takes two bytes instead of one.
    pub const EXTENDED_LENGTH: u8 = 0x10;
}

/// Capability codes this module reads (RFC 5492 and the RFCs it names).
pub mod capability {
    /// Multiprotocol extensions (RFC 4760).
    pub const MULTIPROTOCOL: u8 = 1;
    /// Route refresh (RFC 2918).
    pub const ROUTE_REFRESH: u8 = 2;
    /// Graceful restart (RFC 4724).
    pub const GRACEFUL_RESTART: u8 = 64;
    /// Four-octet AS numbers (RFC 6793).
    pub const FOUR_OCTET_AS: u8 = 65;
    /// Enhanced route refresh (RFC 7313). This module keeps it as a
    /// `Capability::Other` with no value.
    pub const ENHANCED_ROUTE_REFRESH: u8 = 70;
}

/// The optional parameter type that holds capabilities (RFC 5492).
pub const PARAMETER_CAPABILITIES: u8 = 2;
/// The optional parameter type RFC 9072 reserves to mark the extended
/// format. No parameter has it.
pub const PARAMETER_EXTENDED: u8 = 255;

/// NOTIFICATION error codes.
pub mod code {
    /// Something is wrong with a message header.
    pub const MESSAGE_HEADER: u8 = 1;
    /// Something is wrong with an OPEN.
    pub const OPEN_MESSAGE: u8 = 2;
    /// Something is wrong with an UPDATE.
    pub const UPDATE_MESSAGE: u8 = 3;
    /// No message came before the hold timer ran out.
    pub const HOLD_TIMER_EXPIRED: u8 = 4;
    /// A message came that the session's state does not allow.
    pub const FSM: u8 = 5;
    /// The speaker is closing the session for another reason.
    pub const CEASE: u8 = 6;
    /// Something is wrong with a ROUTE-REFRESH (RFC 7313).
    pub const ROUTE_REFRESH_MESSAGE: u8 = 7;
}

/// NOTIFICATION error subcodes, grouped by error code.
pub mod subcode {
    /// The subcode that names no particular error.
    pub const UNSPECIFIC: u8 = 0;

    /// Subcodes for `code::MESSAGE_HEADER`.
    pub mod header {
        /// The marker was not all ones.
        pub const CONNECTION_NOT_SYNCHRONIZED: u8 = 1;
        /// The length field was out of range for the message.
        pub const BAD_MESSAGE_LENGTH: u8 = 2;
        /// The type was not one the receiver knows.
        pub const BAD_MESSAGE_TYPE: u8 = 3;
    }

    /// Subcodes for `code::OPEN_MESSAGE`.
    pub mod open {
        /// The version is not one the receiver speaks.
        pub const UNSUPPORTED_VERSION_NUMBER: u8 = 1;
        /// The peer's AS is not the one expected.
        pub const BAD_PEER_AS: u8 = 2;
        /// The BGP identifier is not valid.
        pub const BAD_BGP_IDENTIFIER: u8 = 3;
        /// An optional parameter is not one the receiver knows.
        pub const UNSUPPORTED_OPTIONAL_PARAMETER: u8 = 4;
        /// The hold time is 1 or 2 seconds, or not one the receiver
        /// accepts.
        pub const UNACCEPTABLE_HOLD_TIME: u8 = 6;
        /// A capability the receiver needs is missing (RFC 5492).
        pub const UNSUPPORTED_CAPABILITY: u8 = 7;
    }

    /// Subcodes for `code::UPDATE_MESSAGE`.
    pub mod update {
        /// The lengths of the parts do not add up, or an attribute appears
        /// twice.
        pub const MALFORMED_ATTRIBUTE_LIST: u8 = 1;
        /// A well-known attribute the receiver does not know.
        pub const UNRECOGNIZED_WELL_KNOWN_ATTRIBUTE: u8 = 2;
        /// A well-known attribute the routes need is missing.
        pub const MISSING_WELL_KNOWN_ATTRIBUTE: u8 = 3;
        /// An attribute's flags do not match its type.
        pub const ATTRIBUTE_FLAGS_ERROR: u8 = 4;
        /// An attribute's length does not match its type.
        pub const ATTRIBUTE_LENGTH_ERROR: u8 = 5;
        /// The ORIGIN value is not 0, 1 or 2.
        pub const INVALID_ORIGIN_ATTRIBUTE: u8 = 6;
        /// The NEXT_HOP is not a usable address.
        pub const INVALID_NEXT_HOP_ATTRIBUTE: u8 = 8;
        /// An optional attribute's value cannot be read.
        pub const OPTIONAL_ATTRIBUTE_ERROR: u8 = 9;
        /// A prefix cannot be read.
        pub const INVALID_NETWORK_FIELD: u8 = 10;
        /// The AS_PATH cannot be read.
        pub const MALFORMED_AS_PATH: u8 = 11;
    }

    /// Subcodes for `code::ROUTE_REFRESH_MESSAGE` (RFC 7313).
    pub mod route_refresh {
        /// A ROUTE-REFRESH that starts or ends a refresh is not 4 bytes
        /// after its header.
        pub const INVALID_MESSAGE_LENGTH: u8 = 1;
    }
}

/// What the two speakers agreed in their OPEN messages that changes how an
/// UPDATE reads.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Context {
    /// Both sent the four-octet AS capability, so AS numbers in AS_PATH and
    /// AGGREGATOR take four bytes.
    pub four_octet_as: bool,
    /// The peer sent the enhanced route refresh capability (RFC 7313), so
    /// a ROUTE-REFRESH that starts or ends a refresh with the wrong length
    /// is a ROUTE-REFRESH Message Error, not a header error.
    pub enhanced_route_refresh: bool,
}

impl Context {
    /// The context once `local` and `remote` have been exchanged.
    pub fn negotiated(local: &Open, remote: &Open) -> Context {
        let enhanced = |o: &Open| {
            o.capabilities().any(|c| {
                matches!(
                    c,
                    Capability::Other {
                        code: capability::ENHANCED_ROUTE_REFRESH,
                        ..
                    }
                )
            })
        };
        Context {
            four_octet_as: local.four_octet_as().is_some() && remote.four_octet_as().is_some(),
            enhanced_route_refresh: enhanced(local) && enhanced(remote),
        }
    }
}

/// Why bytes are not a BGP message this module can read, or a message
/// cannot be written. Each fault in what the peer sent maps to the
/// NOTIFICATION a real speaker sends before it closes the connection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// The marker was not 16 bytes of 0xFF.
    ConnectionNotSynchronized,
    /// The length field, given here, was below 19, above 4096, or wrong for
    /// the message type.
    BadMessageLength(u16),
    /// The message type, given here, is not one this module knows.
    BadMessageType(u8),
    /// An OPEN's optional parameters or capabilities do not fit together.
    MalformedOpen,
    /// The OPEN's version, given here, is not 4.
    UnsupportedVersion(u8),
    /// The OPEN's AS number, or its four-octet AS capability, is 0, which
    /// RFC 7607 forbids.
    BadPeerAs,
    /// The OPEN's BGP identifier is 0. RFC 6286 allows any other value.
    BadBgpIdentifier,
    /// The OPEN's hold time is 1 or 2 seconds.
    UnacceptableHoldTime,
    /// An UPDATE's lengths do not add up, an attribute is cut short, or an
    /// attribute appears twice.
    MalformedAttributeList,
    /// An attribute this module does not know arrived without the optional
    /// bit. It holds the whole attribute.
    UnrecognizedWellKnownAttribute(Vec<u8>),
    /// The UPDATE carries routes without this well-known attribute.
    MissingWellKnownAttribute(u8),
    /// An attribute's flags do not match its type. It holds the whole
    /// attribute.
    AttributeFlags(Vec<u8>),
    /// An attribute's length does not match its type. It holds the whole
    /// attribute.
    AttributeLength(Vec<u8>),
    /// The ORIGIN value is not 0, 1 or 2. It holds the whole attribute.
    InvalidOrigin(Vec<u8>),
    /// The NEXT_HOP is not an IPv4 host address: it is in 0.0.0.0/8,
    /// 127.0.0.0/8, 224.0.0.0/4 or 240.0.0.0/4. It holds the whole
    /// attribute.
    InvalidNextHop(Vec<u8>),
    /// An optional attribute's value is wrong: an MP_REACH_NLRI or
    /// MP_UNREACH_NLRI cannot be read or has a next hop of the wrong
    /// length, an AGGREGATOR names AS 0, or an AS4_PATH or AS4_AGGREGATOR
    /// is malformed. It holds the whole attribute.
    OptionalAttribute(Vec<u8>),
    /// A withdrawn route or NLRI prefix cannot be read.
    InvalidNetworkField,
    /// The AS_PATH cannot be read, or holds AS 0.
    MalformedAsPath,
    /// With enhanced route refresh, a ROUTE-REFRESH of subtype 1 or 2 is
    /// not 4 bytes after its header (RFC 7313 section 5). It holds the
    /// whole message, header included, cut to what a NOTIFICATION holds.
    RouteRefreshLength(Vec<u8>),
    /// An exact [`Wire`] parse of a [`Frame`] ended before a complete
    /// frame, including empty input.
    Truncated,
    /// Bytes follow the first complete frame in an exact [`Wire`] parse.
    Trailing,
    /// A value cannot be written without changing it: its fields break a
    /// rule the reader checks, or it does not fit in [`MAX_MESSAGE_LEN`]
    /// bytes.
    Unwritable,
}

impl Error {
    /// The NOTIFICATION a speaker sends for this error, with the data RFC
    /// 4271 asks for. Preserves the stored data. Caller-built errors with
    /// excess data produce a notification that writing refuses. It is
    /// `None` for [`Error::Truncated`], [`Error::Trailing`] and
    /// [`Error::Unwritable`], which are not faults a peer sent.
    pub fn notification(&self) -> Option<Notification> {
        use subcode::{header as h, open as o, update as u};
        let (code, subcode, data) = match self {
            Error::ConnectionNotSynchronized => {
                (code::MESSAGE_HEADER, h::CONNECTION_NOT_SYNCHRONIZED, vec![])
            }
            Error::BadMessageLength(n) => (
                code::MESSAGE_HEADER,
                h::BAD_MESSAGE_LENGTH,
                n.to_be_bytes().to_vec(),
            ),
            Error::BadMessageType(t) => (code::MESSAGE_HEADER, h::BAD_MESSAGE_TYPE, vec![*t]),
            Error::MalformedOpen => (code::OPEN_MESSAGE, subcode::UNSPECIFIC, vec![]),
            // The data is the largest version the speaker supports.
            Error::UnsupportedVersion(_) => (
                code::OPEN_MESSAGE,
                o::UNSUPPORTED_VERSION_NUMBER,
                vec![0, VERSION],
            ),
            Error::BadPeerAs => (code::OPEN_MESSAGE, o::BAD_PEER_AS, vec![]),
            Error::BadBgpIdentifier => (code::OPEN_MESSAGE, o::BAD_BGP_IDENTIFIER, vec![]),
            Error::UnacceptableHoldTime => (code::OPEN_MESSAGE, o::UNACCEPTABLE_HOLD_TIME, vec![]),
            Error::MalformedAttributeList => {
                (code::UPDATE_MESSAGE, u::MALFORMED_ATTRIBUTE_LIST, vec![])
            }
            Error::UnrecognizedWellKnownAttribute(a) => (
                code::UPDATE_MESSAGE,
                u::UNRECOGNIZED_WELL_KNOWN_ATTRIBUTE,
                a.clone(),
            ),
            Error::MissingWellKnownAttribute(t) => (
                code::UPDATE_MESSAGE,
                u::MISSING_WELL_KNOWN_ATTRIBUTE,
                vec![*t],
            ),
            Error::AttributeFlags(a) => (code::UPDATE_MESSAGE, u::ATTRIBUTE_FLAGS_ERROR, a.clone()),
            Error::AttributeLength(a) => {
                (code::UPDATE_MESSAGE, u::ATTRIBUTE_LENGTH_ERROR, a.clone())
            }
            Error::InvalidOrigin(a) => {
                (code::UPDATE_MESSAGE, u::INVALID_ORIGIN_ATTRIBUTE, a.clone())
            }
            Error::InvalidNextHop(a) => (
                code::UPDATE_MESSAGE,
                u::INVALID_NEXT_HOP_ATTRIBUTE,
                a.clone(),
            ),
            Error::OptionalAttribute(a) => {
                (code::UPDATE_MESSAGE, u::OPTIONAL_ATTRIBUTE_ERROR, a.clone())
            }
            Error::InvalidNetworkField => (code::UPDATE_MESSAGE, u::INVALID_NETWORK_FIELD, vec![]),
            Error::MalformedAsPath => (code::UPDATE_MESSAGE, u::MALFORMED_AS_PATH, vec![]),
            Error::RouteRefreshLength(m) => (
                code::ROUTE_REFRESH_MESSAGE,
                subcode::route_refresh::INVALID_MESSAGE_LENGTH,
                m.clone(),
            ),
            Error::Truncated | Error::Trailing | Error::Unwritable => return None,
        };
        Some(Notification {
            code,
            subcode,
            data,
        })
    }
}

fictionet::error_display!(Error, f, {
    Error::ConnectionNotSynchronized => f.write_str("marker is not all ones"),
    Error::BadMessageLength(n) => write!(f, "bad message length {n}"),
    Error::BadMessageType(t) => write!(f, "bad message type {t}"),
    Error::MalformedOpen => f.write_str("malformed OPEN optional parameters"),
    Error::UnsupportedVersion(v) => write!(f, "unsupported BGP version {v}"),
    Error::BadPeerAs => f.write_str("peer AS is 0"),
    Error::BadBgpIdentifier => f.write_str("BGP identifier is 0"),
    Error::UnacceptableHoldTime => f.write_str("hold time of 1 or 2 seconds"),
    Error::MalformedAttributeList => f.write_str("malformed attribute list"),
    Error::UnrecognizedWellKnownAttribute(a) => {
        write!(
            f,
            "unrecognized well-known attribute {}",
            a.get(1).copied().unwrap_or(0)
        )
    }
    Error::MissingWellKnownAttribute(t) => write!(f, "missing well-known attribute {t}"),
    Error::AttributeFlags(a) => write!(
        f,
        "bad flags on attribute {}",
        a.get(1).copied().unwrap_or(0)
    ),
    Error::AttributeLength(a) => write!(
        f,
        "bad length of attribute {}",
        a.get(1).copied().unwrap_or(0)
    ),
    Error::InvalidOrigin(_) => f.write_str("invalid ORIGIN"),
    Error::InvalidNextHop(_) => f.write_str("NEXT_HOP is not a host address"),
    Error::OptionalAttribute(a) => write!(
        f,
        "cannot read attribute {}",
        a.get(1).copied().unwrap_or(0)
    ),
    Error::InvalidNetworkField => f.write_str("invalid prefix"),
    Error::MalformedAsPath => f.write_str("malformed AS_PATH"),
    Error::RouteRefreshLength(_) => f.write_str("ROUTE-REFRESH of the wrong length"),
    Error::Truncated => f.write_str("input ended before a complete BGP frame"),
    Error::Trailing => f.write_str("bytes follow the BGP frame"),
    Error::Unwritable => f.write_str("value cannot be written without changing it"),
});

/// One BGP message as the header splits it: its type and the bytes after
/// the header. The marker is always all ones and the length is worked out
/// from the body, so neither is kept.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame {
    /// The message type, one of [`kind`]'s codes for messages this module
    /// reads.
    pub kind: u8,
    /// The bytes after the header.
    pub body: Vec<u8>,
}

impl Frame {
    /// Reads the frame at the start of `b`. It returns `Ok(None)` if `b`
    /// holds only part of one, and otherwise the frame and how many bytes
    /// of `b` it took. A marker byte that is not 0xFF is reported as soon
    /// as it arrives.
    fn parse_prefix(b: &[u8]) -> Result<Option<(Frame, usize)>, Error> {
        if b.iter().take(MARKER_LEN).any(|&x| x != 0xff) {
            return Err(Error::ConnectionNotSynchronized);
        }
        if b.len() < MARKER_LEN + 2 {
            return Ok(None);
        }
        let Some(length) = be16(b, MARKER_LEN) else {
            return Ok(None);
        };
        let end = usize::from(length);
        if !(HEADER_LEN..=MAX_MESSAGE_LEN).contains(&end) {
            return Err(Error::BadMessageLength(length));
        }
        if b.len() < end {
            return Ok(None);
        }
        Ok(Some((
            Frame {
                kind: b[MARKER_LEN + 2],
                body: b[HEADER_LEN..end].to_vec(),
            },
            end,
        )))
    }
}

impl Wire for Frame {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one frame. Refuses a marker byte other than 0xFF,
    /// a length outside [`HEADER_LEN`] through [`MAX_MESSAGE_LEN`],
    /// incomplete input, and trailing bytes.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        match Self::parse_prefix(b)? {
            Some((frame, used)) if used == b.len() => Ok(frame),
            Some(_) => Err(Error::Trailing),
            None => Err(Error::Truncated),
        }
    }

    /// Appends the header and body. Refuses a body longer than
    /// [`MAX_BODY_LEN`] without changing `out`.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.body.len() > MAX_BODY_LEN {
            return Err(Error::Unwritable);
        }
        out.extend_from_slice(&[0xff; MARKER_LEN]);
        out.extend_from_slice(&((HEADER_LEN + self.body.len()) as u16).to_be_bytes());
        out.push(self.kind);
        out.extend_from_slice(&self.body);
        Ok(())
    }
}

fictionet::prefixed! {
    /// Reads BGP frames without holding input bytes.
    ///
    /// Use with [`fictionet::stdlib::codec::Stream`] for input bounded by [`MAX_MESSAGE_LEN`].
    /// Partial frames return [`fictionet::stdlib::codec::Step::Need`], including at EOF. The stream reports
    /// truncation at EOF and framing errors once. Map frames through
    /// [`Message::decode`] with the session's [`Context`] to read their bodies.
    ///
    /// ```
    /// use fictionet::stdlib::codec::Frames;
    /// use fictionet::stdlib::codec::{Decode, Stream, Wire, finish, pump};
    /// use fictionet::stdlib::protocols::bgp::{Context, Message};
    ///
    /// let context = Context::default();
    /// let bytes = Message::Keepalive.to_frame(&context).and_then(|frame| frame.to_bytes())?;
    /// let mut stream = Stream::new(Frames::<fictionet::stdlib::protocols::bgp::Frame>::new().map(|frame| Message::decode(&frame, &context)));
    /// let mut messages = Vec::new();
    /// pump(&mut stream, &bytes, |message| messages.push(message))?;
    /// finish(&mut stream, |message| messages.push(message))?;
    /// assert_eq!(messages, [Ok(Message::Keepalive)]);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    Frame => (Frame, Error, ());
    name = "BGP";
    default {}
    capacity(_limit) { MAX_MESSAGE_LEN }

    #[inline]
    fn parse_prefix(
        input: &[u8],
        _limit: &Self::Limit,
    ) -> Result<Option<(Self::Item, usize)>, Self::Error> {
        Frame::parse_prefix(input)
    }
}

/// A BGP message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Message {
    /// The first message each side sends.
    Open(Open),
    /// Routes announced and withdrawn.
    Update(Update),
    /// An error, sent just before the connection closes.
    Notification(Notification),
    /// The sender is still there.
    Keepalive,
    /// A request to send the routes of one address family again.
    RouteRefresh(RouteRefresh),
}

impl Message {
    /// Reads the message in `frame`. `negotiated` says how AS numbers in an
    /// UPDATE read and how a ROUTE-REFRESH of the wrong length is
    /// reported. An UPDATE is read as [`Update::parse`] reads it: every
    /// error is one that closes the connection. Pass the body of an UPDATE
    /// frame to [`Update::receive`] for the error handling of RFC 7606.
    pub fn decode(frame: &Frame, negotiated: &Context) -> Result<Message, Error> {
        let len = frame.body.len().saturating_add(HEADER_LEN);
        let field = length_field(&frame.body);
        // RFC 7313 section 5: with enhanced route refresh, a refresh start
        // or end of the wrong length has its own error, with the message.
        if frame.kind == kind::ROUTE_REFRESH
            && negotiated.enhanced_route_refresh
            && len <= MAX_MESSAGE_LEN
            && frame.body.len() != 4
            && matches!(frame.body.get(2), Some(1 | 2))
        {
            let mut whole = vec![0xff; MARKER_LEN];
            whole.extend_from_slice(&field.to_be_bytes());
            whole.push(frame.kind);
            whole.extend_from_slice(
                &frame.body[..frame.body.len().min(MAX_BODY_LEN - 2 - HEADER_LEN)],
            );
            return Err(Error::RouteRefreshLength(whole));
        }
        let (min, exact) = match frame.kind {
            kind::OPEN => (29, false),
            kind::UPDATE => (23, false),
            kind::NOTIFICATION => (21, false),
            kind::KEEPALIVE => (19, true),
            kind::ROUTE_REFRESH => (23, true),
            other => return Err(Error::BadMessageType(other)),
        };
        if len > MAX_MESSAGE_LEN || len < min || (exact && len != min) {
            return Err(Error::BadMessageLength(field));
        }
        let b = &frame.body[..];
        Ok(match frame.kind {
            kind::OPEN => Message::Open(Open::parse(b)?),
            kind::UPDATE => Message::Update(Update::parse(b, negotiated)?),
            kind::NOTIFICATION => {
                Message::Notification(Notification::parse(b).ok_or(Error::BadMessageLength(field))?)
            }
            kind::KEEPALIVE => Message::Keepalive,
            _ => {
                Message::RouteRefresh(RouteRefresh::parse(b).ok_or(Error::BadMessageLength(field))?)
            }
        })
    }

    /// The message's type code.
    pub fn kind(&self) -> u8 {
        match self {
            Message::Open(_) => kind::OPEN,
            Message::Update(_) => kind::UPDATE,
            Message::Notification(_) => kind::NOTIFICATION,
            Message::Keepalive => kind::KEEPALIVE,
            Message::RouteRefresh(_) => kind::ROUTE_REFRESH,
        }
    }

    /// The message as a frame, checked so that [`Message::decode`] reads
    /// it back with the same `negotiated`.
    pub fn to_frame(&self, negotiated: &Context) -> Result<Frame, Error> {
        let body = match self {
            Message::Open(o) => o.to_body()?,
            Message::Update(u) => u.to_body(negotiated)?,
            Message::Notification(n) => n.to_body()?,
            Message::Keepalive => Vec::new(),
            Message::RouteRefresh(r) => r.to_body(),
        };
        bound(&body)?;
        Ok(Frame {
            kind: self.kind(),
            body,
        })
    }
}

/// An OPEN message. The version is always 4, so it is not kept.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Open {
    /// The sender's AS number, or [`AS_TRANS`] if it needs four octets.
    pub my_as: u16,
    /// The most seconds the sender waits between messages before it gives
    /// up: 0, or at least 3.
    pub hold_time: u16,
    /// The sender's BGP identifier, usually one of its IPv4 addresses. It
    /// is never 0.
    pub bgp_id: Ipv4Addr,
    /// The optional parameters, in order.
    pub parameters: Vec<Parameter>,
}

/// An OPEN optional parameter.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Parameter {
    /// Type 2: capabilities the sender supports (RFC 5492).
    Capabilities(Vec<Capability>),
    /// Any other type, with its value unread. Its kind is never 2 or
    /// [`PARAMETER_EXTENDED`].
    Other {
        /// The parameter type.
        kind: u8,
        /// The parameter value. More than 255 bytes needs the extended
        /// format, which the writer picks when it must.
        value: Vec<u8>,
    },
}

/// A capability advertised in an OPEN.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Capability {
    /// Code 1: the sender takes routes of this address family (RFC 4760).
    Multiprotocol {
        /// The address family, such as [`afi::IPV6`].
        afi: u16,
        /// The subsequent address family, such as [`safi::UNICAST`].
        safi: u8,
    },
    /// Code 2: the sender answers ROUTE-REFRESH messages (RFC 2918).
    RouteRefresh,
    /// Code 64: the sender keeps forwarding through a restart (RFC 4724).
    GracefulRestart(GracefulRestart),
    /// Code 65: the sender's four-octet AS number (RFC 6793).
    FourOctetAs(u32),
    /// Any other capability, with its value unread. Its code is never one
    /// of the four above.
    Other {
        /// The capability code.
        code: u8,
        /// The capability value, at most 255 bytes.
        value: Vec<u8>,
    },
}

/// The graceful restart capability's value (RFC 4724).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GracefulRestart {
    /// The 4 restart flag bits, 0 to 15. The top one (8) says the sender
    /// has restarted.
    pub flags: u8,
    /// How many seconds the sender expects a restart to take, at most
    /// [`MAX_RESTART_TIME`].
    pub time: u16,
    /// The address families whose forwarding state the sender keeps.
    pub families: Vec<RestartFamily>,
}

/// One address family in a graceful restart capability.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RestartFamily {
    /// The address family.
    pub afi: u16,
    /// The subsequent address family.
    pub safi: u8,
    /// The family's flags. The top bit (0x80) says forwarding state was
    /// kept.
    pub flags: u8,
}

impl Open {
    /// An OPEN for AS `asn` that advertises `capabilities` and then the
    /// four-octet AS capability for `asn`. A four-octet AS capability in
    /// `capabilities` is left out, so the OPEN names one AS. If `asn` does
    /// not fit in two octets, `my_as` is [`AS_TRANS`].
    pub fn new(
        asn: u32,
        hold_time: u16,
        bgp_id: Ipv4Addr,
        mut capabilities: Vec<Capability>,
    ) -> Open {
        capabilities.retain(|c| !matches!(c, Capability::FourOctetAs(_)));
        capabilities.push(Capability::FourOctetAs(asn));
        Open {
            my_as: u16::try_from(asn).unwrap_or(AS_TRANS),
            hold_time,
            bgp_id,
            parameters: vec![Parameter::Capabilities(capabilities)],
        }
    }

    /// Every capability, from every capabilities parameter, in order.
    pub fn capabilities(&self) -> impl Iterator<Item = &Capability> {
        self.parameters.iter().flat_map(|p| match p {
            Parameter::Capabilities(c) => c.as_slice(),
            Parameter::Other { .. } => &[],
        })
    }

    /// The AS number from the four-octet AS capability, if there is one.
    pub fn four_octet_as(&self) -> Option<u32> {
        self.capabilities().find_map(|c| match c {
            Capability::FourOctetAs(a) => Some(*a),
            _ => None,
        })
    }

    /// The sender's AS number: the four-octet one if it sent one, and
    /// `my_as` otherwise.
    pub fn asn(&self) -> u32 {
        self.four_octet_as().unwrap_or(u32::from(self.my_as))
    }

    fn to_body(&self) -> Result<Vec<u8>, Error> {
        if self.my_as == 0
            || self
                .capabilities()
                .any(|c| *c == Capability::FourOctetAs(0))
        {
            return Err(Error::Unwritable);
        }
        if self.hold_time == 1 || self.hold_time == 2 {
            return Err(Error::Unwritable);
        }
        if self.bgp_id.is_unspecified() {
            return Err(Error::Unwritable);
        }
        let mut params = Vec::new();
        let mut size = 0;
        for p in &self.parameters {
            let (kind, value) = match p {
                Parameter::Capabilities(caps) => {
                    (PARAMETER_CAPABILITIES, capabilities_bytes(caps)?)
                }
                Parameter::Other { kind, value } => {
                    if *kind == PARAMETER_CAPABILITIES {
                        return Err(Error::Unwritable);
                    }
                    if *kind == PARAMETER_EXTENDED {
                        return Err(Error::Unwritable);
                    }
                    bound(value)?;
                    (*kind, value.clone())
                }
            };
            size += 3 + value.len();
            if size > MAX_BODY_LEN {
                return Err(Error::Unwritable);
            }
            params.push((kind, value));
        }
        let mut out = vec![VERSION];
        out.extend_from_slice(&self.my_as.to_be_bytes());
        out.extend_from_slice(&self.hold_time.to_be_bytes());
        out.extend_from_slice(&self.bgp_id.octets());
        let short: usize = params.iter().map(|(_, v)| 2 + v.len()).sum();
        if short <= MAX_PARAMETERS_LEN && params.iter().all(|(_, v)| v.len() <= 255) {
            out.push(short as u8);
            for (kind, value) in &params {
                out.push(*kind);
                out.push(value.len() as u8);
                out.extend_from_slice(value);
            }
        } else {
            // RFC 9072: the extended format, needed when the parameters do
            // not fit in 255 bytes or one of them is longer than 255.
            out.extend_from_slice(&[0xff, PARAMETER_EXTENDED]);
            out.extend_from_slice(&(size as u16).to_be_bytes());
            for (kind, value) in &params {
                out.push(*kind);
                out.extend_from_slice(&(value.len() as u16).to_be_bytes());
                out.extend_from_slice(value);
            }
        }
        bound(&out)?;
        Ok(out)
    }
}

impl Wire for Open {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads an OPEN's body, the bytes after the header. A body shorter
    /// than 10 bytes or longer than [`MAX_BODY_LEN`] is a bad length.
    /// Refuses malformed fields, invalid AS numbers or timers, and excess lengths.
    fn parse(b: &[u8]) -> Result<Open, Error> {
        if b.len() > MAX_BODY_LEN {
            return Err(Error::BadMessageLength(length_field(b)));
        }
        let mut r = Reader::new(b);
        let (Ok(version), Ok(my_as), Ok(hold_time), Ok(id), Ok(params_len)) =
            (r.u8(), r.u16_be(), r.u16_be(), r.u32_be(), r.u8())
        else {
            return Err(Error::BadMessageLength(length_field(b)));
        };
        if version != VERSION {
            return Err(Error::UnsupportedVersion(version));
        }
        if my_as == 0 {
            return Err(Error::BadPeerAs);
        }
        if hold_time == 1 || hold_time == 2 {
            return Err(Error::UnacceptableHoldTime);
        }
        if id == 0 {
            return Err(Error::BadBgpIdentifier);
        }
        // RFC 9072: a nonzero length followed by type 255 marks the
        // extended format, with two-byte lengths.
        let extended = params_len != 0 && r.peek_u8() == Some(PARAMETER_EXTENDED);
        let total = if extended {
            r.skip(1).map_err(|_| Error::MalformedOpen)?;
            usize::from(r.u16_be().map_err(|_| Error::MalformedOpen)?)
        } else {
            usize::from(params_len)
        };
        if r.remaining() != total {
            return Err(Error::MalformedOpen);
        }
        let mut parameters = Vec::new();
        while !r.is_empty() {
            let kind = r.u8().map_err(|_| Error::MalformedOpen)?;
            let n = if extended {
                r.u16_be().map(usize::from)
            } else {
                r.u8().map(usize::from)
            };
            let value = r
                .take(n.map_err(|_| Error::MalformedOpen)?)
                .map_err(|_| Error::MalformedOpen)?;
            parameters.push(match kind {
                PARAMETER_CAPABILITIES => Parameter::Capabilities(parse_capabilities(value)?),
                PARAMETER_EXTENDED => return Err(Error::MalformedOpen),
                _ => Parameter::Other {
                    kind,
                    value: value.to_vec(),
                },
            });
        }
        let open = Open {
            my_as,
            hold_time,
            bgp_id: Ipv4Addr::from(id),
            parameters,
        };
        if open
            .capabilities()
            .any(|c| *c == Capability::FourOctetAs(0))
        {
            return Err(Error::BadPeerAs);
        }
        Ok(open)
    }

    /// Appends an OPEN body. Refuses invalid fields, capabilities, or
    /// lengths without changing `out`. Uses RFC 9072 for long parameters.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        out.extend_from_slice(&self.to_body()?);
        Ok(())
    }
}

fn parse_capabilities(b: &[u8]) -> Result<Vec<Capability>, Error> {
    let mut r = Reader::new(b);
    let mut out = Vec::new();
    while !r.is_empty() {
        let (Ok(code), Ok(n)) = (r.u8(), r.u8()) else {
            return Err(Error::MalformedOpen);
        };
        let v = r.take(usize::from(n)).map_err(|_| Error::MalformedOpen)?;
        out.push(match code {
            capability::MULTIPROTOCOL => {
                let [a0, a1, _reserved, safi] = v else {
                    return Err(Error::MalformedOpen);
                };
                Capability::Multiprotocol {
                    afi: u16::from_be_bytes([*a0, *a1]),
                    safi: *safi,
                }
            }
            capability::ROUTE_REFRESH if v.is_empty() => Capability::RouteRefresh,
            capability::FOUR_OCTET_AS => {
                let [a, b, c, d] = v else {
                    return Err(Error::MalformedOpen);
                };
                Capability::FourOctetAs(u32::from_be_bytes([*a, *b, *c, *d]))
            }
            capability::GRACEFUL_RESTART if v.len() >= 2 && (v.len() - 2).is_multiple_of(4) => {
                let families = v[2..]
                    .as_chunks::<4>()
                    .0
                    .iter()
                    .map(|c| RestartFamily {
                        afi: u16::from_be_bytes([c[0], c[1]]),
                        safi: c[2],
                        flags: c[3],
                    })
                    .collect();
                Capability::GracefulRestart(GracefulRestart {
                    flags: v[0] >> 4,
                    time: u16::from_be_bytes([v[0], v[1]]) & MAX_RESTART_TIME,
                    families,
                })
            }
            capability::ROUTE_REFRESH | capability::GRACEFUL_RESTART => {
                return Err(Error::MalformedOpen);
            }
            code => Capability::Other {
                code,
                value: v.to_vec(),
            },
        });
    }
    Ok(out)
}

fn capabilities_bytes(caps: &[Capability]) -> Result<Vec<u8>, Error> {
    let mut out = Vec::new();
    for c in caps {
        let (code, value) = match c {
            Capability::Multiprotocol { afi, safi } => {
                let [a0, a1] = afi.to_be_bytes();
                (capability::MULTIPROTOCOL, vec![a0, a1, 0, *safi])
            }
            Capability::RouteRefresh => (capability::ROUTE_REFRESH, vec![]),
            Capability::FourOctetAs(a) => (capability::FOUR_OCTET_AS, a.to_be_bytes().to_vec()),
            Capability::GracefulRestart(g) => {
                if g.flags > 0x0f {
                    return Err(Error::Unwritable);
                }
                if g.time > MAX_RESTART_TIME {
                    return Err(Error::Unwritable);
                }
                if g.families.len() > (MAX_PARAMETERS_LEN - 2) / 4 {
                    return Err(Error::Unwritable);
                }
                let mut v = vec![(g.flags << 4) | (g.time >> 8) as u8, g.time as u8];
                for f in &g.families {
                    v.extend_from_slice(&f.afi.to_be_bytes());
                    v.push(f.safi);
                    v.push(f.flags);
                }
                (capability::GRACEFUL_RESTART, v)
            }
            Capability::Other { code, value } => {
                if matches!(
                    *code,
                    capability::MULTIPROTOCOL
                        | capability::ROUTE_REFRESH
                        | capability::GRACEFUL_RESTART
                        | capability::FOUR_OCTET_AS
                ) {
                    return Err(Error::Unwritable);
                }
                if value.len() > MAX_PARAMETERS_LEN {
                    return Err(Error::Unwritable);
                }
                (*code, value.clone())
            }
        };
        out.push(code);
        out.push(value.len() as u8);
        out.extend_from_slice(&value);
        bound(&out)?;
    }
    Ok(out)
}

/// An IP prefix: an address and how many of its leading bits count.
/// The bits past the length are always 0: readers clear them, since they
/// mean nothing on the wire, and writers refuse a prefix that has any set.
/// [`Prefix::new`] clears them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Prefix {
    /// The address.
    pub addr: IpAddr,
    /// The prefix length in bits: at most 32 for IPv4 and 128 for IPv6.
    pub length: u8,
}

impl Prefix {
    /// The prefix of `length` bits of `addr`, with the bits after them
    /// cleared. It returns `None` if `length` is too long for the address.
    pub fn new(addr: IpAddr, length: u8) -> Option<Prefix> {
        match addr {
            IpAddr::V4(a) if length <= 32 => {
                let mask = u32::MAX.checked_shl(32 - u32::from(length)).unwrap_or(0);
                Some(Prefix {
                    addr: IpAddr::V4(Ipv4Addr::from(u32::from(a) & mask)),
                    length,
                })
            }
            IpAddr::V6(a) if length <= 128 => {
                let mask = u128::MAX.checked_shl(128 - u32::from(length)).unwrap_or(0);
                Some(Prefix {
                    addr: IpAddr::V6(Ipv6Addr::from(u128::from(a) & mask)),
                    length,
                })
            }
            _ => None,
        }
    }
}

impl core::fmt::Display for Prefix {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{}/{}", self.addr, self.length)
    }
}

/// Reads a run of prefixes of one family, each a length in bits and just
/// enough bytes to hold them.
fn read_prefixes(b: &[u8], v6: bool) -> Option<Vec<Prefix>> {
    let mut r = Reader::new(b);
    let max = if v6 { 128 } else { 32 };
    let mut out = Vec::new();
    while !r.is_empty() {
        let Ok(length) = r.u8() else {
            return None;
        };
        if length > max {
            return None;
        }
        let Ok(bytes) = r.take(usize::from(length).div_ceil(8)) else {
            return None;
        };
        let mut octets = [0u8; 16];
        octets[..bytes.len()].copy_from_slice(bytes);
        let addr = if v6 {
            IpAddr::V6(Ipv6Addr::from(octets))
        } else {
            IpAddr::V4(Ipv4Addr::new(octets[0], octets[1], octets[2], octets[3]))
        };
        out.push(Prefix::new(addr, length)?);
    }
    Some(out)
}

fn write_prefixes(out: &mut Vec<u8>, prefixes: &[Prefix], v6: bool) -> Result<(), Error> {
    for p in prefixes {
        let octets = match (p.addr, v6) {
            (IpAddr::V4(a), false) if p.length <= 32 => a.octets().to_vec(),
            (IpAddr::V6(a), true) if p.length <= 128 => a.octets().to_vec(),
            _ => return Err(Error::Unwritable),
        };
        if Prefix::new(p.addr, p.length) != Some(*p) {
            return Err(Error::Unwritable);
        }
        out.push(p.length);
        out.extend_from_slice(&octets[..usize::from(p.length).div_ceil(8)]);
        bound(out)?;
    }
    Ok(())
}

/// An UPDATE message.
///
/// Readers take any layout, but writers follow RFC 7606 section 5.1: an
/// UPDATE carries only one of withdrawn routes, NLRI, an MP_REACH_NLRI and
/// an MP_UNREACH_NLRI, and an MP attribute comes first. An UPDATE read
/// from an older speaker that mixes them is refused by the writer; send
/// its parts as separate UPDATEs.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Update {
    /// IPv4 prefixes the sender no longer reaches.
    pub withdrawn: Vec<Prefix>,
    /// The path attributes, in order. Each type appears at most once.
    pub attributes: Vec<Attribute>,
    /// IPv4 prefixes the sender reaches by the path the attributes give.
    pub nlri: Vec<Prefix>,
}

/// The value of an ORIGIN attribute.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Origin {
    /// 0: learned from an interior protocol in the origin AS.
    Igp,
    /// 1: learned from the older EGP protocol.
    Egp,
    /// 2: learned some other way.
    Incomplete,
}

impl Origin {
    /// The value's code.
    pub fn code(self) -> u8 {
        match self {
            Origin::Igp => 0,
            Origin::Egp => 1,
            Origin::Incomplete => 2,
        }
    }

    /// The value with code `c`, if there is one.
    pub fn from_code(c: u8) -> Option<Origin> {
        match c {
            0 => Some(Origin::Igp),
            1 => Some(Origin::Egp),
            2 => Some(Origin::Incomplete),
            _ => None,
        }
    }
}

/// The kind of an AS_PATH segment.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SegmentKind {
    /// 1: AS_SET, ASes in no particular order, left by aggregation.
    Set,
    /// 2: AS_SEQUENCE, ASes in the order the route passed them, newest
    /// first.
    Sequence,
    /// 3: AS_CONFED_SEQUENCE, inside a confederation (RFC 5065).
    ConfedSequence,
    /// 4: AS_CONFED_SET, inside a confederation (RFC 5065).
    ConfedSet,
}

impl SegmentKind {
    /// The segment type's code.
    pub fn code(self) -> u8 {
        match self {
            SegmentKind::Set => 1,
            SegmentKind::Sequence => 2,
            SegmentKind::ConfedSequence => 3,
            SegmentKind::ConfedSet => 4,
        }
    }

    /// The segment kind with code `c`, if there is one.
    pub fn from_code(c: u8) -> Option<SegmentKind> {
        match c {
            1 => Some(SegmentKind::Set),
            2 => Some(SegmentKind::Sequence),
            3 => Some(SegmentKind::ConfedSequence),
            4 => Some(SegmentKind::ConfedSet),
            _ => None,
        }
    }
}

/// One AS_PATH segment.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Segment {
    /// What kind of segment it is.
    pub kind: SegmentKind,
    /// Its AS numbers: 1 to [`MAX_SEGMENT_ASNS`] of them.
    pub asns: Vec<u32>,
}

/// Prefixes in an MP_REACH_NLRI or MP_UNREACH_NLRI.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Nlri {
    /// IPv4 or IPv6 unicast or multicast prefixes, read.
    Prefixes(Vec<Prefix>),
    /// Any other family's routes, unread.
    Raw(Vec<u8>),
}

/// Whether this module reads the routes of a family as prefixes.
fn prefix_family(afi: u16, safi: u8) -> bool {
    matches!(afi, afi::IPV4 | afi::IPV6) && matches!(safi, safi::UNICAST | safi::MULTICAST)
}

/// The value of an MP_REACH_NLRI attribute (RFC 4760).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MpReach {
    /// The address family.
    pub afi: u16,
    /// The subsequent address family.
    pub safi: u8,
    /// The next hop's bytes: 16 or 32 for IPv6 (a global address, then
    /// maybe a link-local one, RFC 2545), and 4, 16 or 32 for IPv4 (RFC
    /// 4760, and RFC 8950 for an IPv6 next hop). For families read as
    /// [`Nlri::Raw`] any length up to 255 bytes.
    pub next_hop: Vec<u8>,
    /// The routes. [`Nlri::Prefixes`] for IPv4 and IPv6 unicast and
    /// multicast, [`Nlri::Raw`] otherwise.
    pub nlri: Nlri,
}

/// The value of an MP_UNREACH_NLRI attribute (RFC 4760).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MpUnreach {
    /// The address family.
    pub afi: u16,
    /// The subsequent address family.
    pub safi: u8,
    /// The withdrawn routes, in the same form as [`MpReach::nlri`].
    pub withdrawn: Nlri,
}

/// A path attribute. Known attributes are written with the flags RFC 4271
/// gives their type. The two optional transitive ones, AGGREGATOR and
/// COMMUNITIES, keep a PARTIAL bit: RFC 4271 section 5 forbids clearing it
/// when the route is passed on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Attribute {
    /// Type 1: where the route came from.
    Origin(Origin),
    /// Type 2: the ASes the route passed through. It may be empty.
    AsPath(Vec<Segment>),
    /// Type 3: the IPv4 address to forward to. It is a host address: not
    /// in 0.0.0.0/8, 127.0.0.0/8, 224.0.0.0/4 or 240.0.0.0/4.
    NextHop(Ipv4Addr),
    /// Type 4: the MULTI_EXIT_DISC; lower is preferred.
    Med(u32),
    /// Type 5: the LOCAL_PREF; higher is preferred.
    LocalPref(u32),
    /// Type 6: ATOMIC_AGGREGATE, which has no value.
    AtomicAggregate,
    /// Type 7: who aggregated the route.
    Aggregator {
        /// The aggregating AS. It takes two octets unless the context says
        /// four.
        asn: u32,
        /// The aggregating router's address.
        address: Ipv4Addr,
        /// The PARTIAL flag: a router on the way did not know the
        /// attribute.
        partial: bool,
    },
    /// Type 8: community tags (RFC 1997).
    Communities {
        /// The tags, at least one, each the AS in the top 16 bits and a
        /// value in the bottom 16.
        values: Vec<u32>,
        /// The PARTIAL flag: a router on the way did not know the
        /// attribute.
        partial: bool,
    },
    /// Type 14: routes of another address family.
    MpReach(MpReach),
    /// Type 15: withdrawn routes of another address family.
    MpUnreach(MpUnreach),
    /// Any other type, with its value unread, except that an AS4_PATH or
    /// AS4_AGGREGATOR is checked against RFC 6793.
    Unknown {
        /// The flags: only the optional, transitive and partial bits, which
        /// is all a reader keeps and all a writer takes. The optional bit
        /// is always set: an unknown attribute without it is an error. The
        /// partial bit is set only with the transitive bit (RFC 4271
        /// section 4.3); a reader clears it on a non-transitive attribute.
        flags: u8,
        /// The type code. It is never one of the types above.
        kind: u8,
        /// The value.
        value: Vec<u8>,
    },
}

/// The optional and transitive bits a known attribute type must carry.
fn known_flags(kind: u8) -> Option<u8> {
    match kind {
        attr::ORIGIN
        | attr::AS_PATH
        | attr::NEXT_HOP
        | attr::LOCAL_PREF
        | attr::ATOMIC_AGGREGATE => Some(flag::TRANSITIVE),
        attr::MED | attr::MP_REACH_NLRI | attr::MP_UNREACH_NLRI => Some(flag::OPTIONAL),
        attr::AGGREGATOR | attr::COMMUNITIES => Some(flag::OPTIONAL | flag::TRANSITIVE),
        _ => None,
    }
}

impl Attribute {
    /// The attribute's type code.
    pub fn kind(&self) -> u8 {
        match self {
            Attribute::Origin(_) => attr::ORIGIN,
            Attribute::AsPath(_) => attr::AS_PATH,
            Attribute::NextHop(_) => attr::NEXT_HOP,
            Attribute::Med(_) => attr::MED,
            Attribute::LocalPref(_) => attr::LOCAL_PREF,
            Attribute::AtomicAggregate => attr::ATOMIC_AGGREGATE,
            Attribute::Aggregator { .. } => attr::AGGREGATOR,
            Attribute::Communities { .. } => attr::COMMUNITIES,
            Attribute::MpReach(_) => attr::MP_REACH_NLRI,
            Attribute::MpUnreach(_) => attr::MP_UNREACH_NLRI,
            Attribute::Unknown { kind, .. } => *kind,
        }
    }

    /// Reads one attribute's value. `raw` is the whole attribute, for the
    /// error. It returns `None` for an attribute RFC 6793 drops without an
    /// error: an AS4_PATH or AS4_AGGREGATOR in a four-octet session, or an
    /// AS4_PATH with no segments left once its confederation segments are
    /// dropped.
    fn parse(
        flags: u8,
        kind: u8,
        v: &[u8],
        raw: &[u8],
        negotiated: &Context,
    ) -> Result<Option<Attribute>, Error> {
        if kind == attr::AS4_PATH || kind == attr::AS4_AGGREGATOR {
            return parse_as4(flags, kind, v, raw, negotiated);
        }
        let Some(expected) = known_flags(kind) else {
            if flags & flag::OPTIONAL == 0 {
                return Err(Error::UnrecognizedWellKnownAttribute(raw.to_vec()));
            }
            let mut flags = flags & (flag::OPTIONAL | flag::TRANSITIVE | flag::PARTIAL);
            // RFC 4271 section 4.3: PARTIAL is 0 on a non-transitive
            // attribute.
            if flags & flag::TRANSITIVE == 0 {
                flags &= !flag::PARTIAL;
            }
            return Ok(Some(Attribute::Unknown {
                flags,
                kind,
                value: v.to_vec(),
            }));
        };
        let partial_ok = expected == flag::OPTIONAL | flag::TRANSITIVE;
        if flags & (flag::OPTIONAL | flag::TRANSITIVE) != expected
            || (flags & flag::PARTIAL != 0 && !partial_ok)
        {
            return Err(Error::AttributeFlags(raw.to_vec()));
        }
        let partial = flags & flag::PARTIAL != 0;
        let length = || Error::AttributeLength(raw.to_vec());
        let u32_value = || -> Result<u32, Error> {
            let [a, b, c, d] = v else {
                return Err(length());
            };
            Ok(u32::from_be_bytes([*a, *b, *c, *d]))
        };
        Ok(Some(match kind {
            attr::ORIGIN => match v {
                [c] => Attribute::Origin(
                    Origin::from_code(*c).ok_or_else(|| Error::InvalidOrigin(raw.to_vec()))?,
                ),
                _ => return Err(length()),
            },
            attr::AS_PATH => Attribute::AsPath(
                parse_as_path(v, negotiated.four_octet_as).ok_or(Error::MalformedAsPath)?,
            ),
            attr::NEXT_HOP => {
                let a = Ipv4Addr::from(u32_value()?);
                if !host_address(a) {
                    return Err(Error::InvalidNextHop(raw.to_vec()));
                }
                Attribute::NextHop(a)
            }
            attr::MED => Attribute::Med(u32_value()?),
            attr::LOCAL_PREF => Attribute::LocalPref(u32_value()?),
            attr::ATOMIC_AGGREGATE if v.is_empty() => Attribute::AtomicAggregate,
            attr::ATOMIC_AGGREGATE => return Err(length()),
            attr::AGGREGATOR => {
                let (asn, address) = match (v, negotiated.four_octet_as) {
                    ([a, b, x @ ..], false) if x.len() == 4 => {
                        (u32::from(u16::from_be_bytes([*a, *b])), x)
                    }
                    ([a, b, c, d, x @ ..], true) if x.len() == 4 => {
                        (u32::from_be_bytes([*a, *b, *c, *d]), x)
                    }
                    _ => return Err(length()),
                };
                // RFC 7607: AS 0 makes the attribute malformed.
                if asn == 0 {
                    return Err(Error::OptionalAttribute(raw.to_vec()));
                }
                let address = Ipv4Addr::new(address[0], address[1], address[2], address[3]);
                Attribute::Aggregator {
                    asn,
                    address,
                    partial,
                }
            }
            // RFC 7606 section 7.8: a nonzero multiple of 4 bytes.
            attr::COMMUNITIES if !v.is_empty() && v.len().is_multiple_of(4) => {
                Attribute::Communities {
                    values: v
                        .as_chunks::<4>()
                        .0
                        .iter()
                        .map(|c| u32::from_be_bytes([c[0], c[1], c[2], c[3]]))
                        .collect(),
                    partial,
                }
            }
            attr::COMMUNITIES => return Err(length()),
            attr::MP_REACH_NLRI => Attribute::MpReach(
                parse_mp_reach(v).ok_or_else(|| Error::OptionalAttribute(raw.to_vec()))?,
            ),
            _ => Attribute::MpUnreach(
                parse_mp_unreach(v).ok_or_else(|| Error::OptionalAttribute(raw.to_vec()))?,
            ),
        }))
    }

    /// Writes the attribute, header and value, onto `out`.
    fn write(&self, out: &mut Vec<u8>, negotiated: &Context) -> Result<(), Error> {
        let kind = self.kind();
        let mut v = Vec::new();
        let mut partial = false;
        match self {
            Attribute::Origin(o) => v.push(o.code()),
            Attribute::AsPath(segments) => {
                put_segments(&mut v, segments, negotiated.four_octet_as)?
            }
            Attribute::NextHop(a) => {
                if !host_address(*a) {
                    return Err(Error::Unwritable);
                }
                v.extend_from_slice(&a.octets())
            }
            Attribute::Med(n) | Attribute::LocalPref(n) => v.extend_from_slice(&n.to_be_bytes()),
            Attribute::AtomicAggregate => {}
            Attribute::Aggregator {
                asn,
                address,
                partial: p,
            } => {
                if *asn == 0 {
                    return Err(Error::Unwritable);
                }
                put_asn(&mut v, *asn, negotiated.four_octet_as)?;
                v.extend_from_slice(&address.octets());
                partial = *p;
            }
            Attribute::Communities { values, partial: p } => {
                if values.is_empty() {
                    return Err(Error::Unwritable);
                }
                for n in values {
                    v.extend_from_slice(&n.to_be_bytes());
                    bound(&v)?;
                }
                partial = *p;
            }
            Attribute::MpReach(m) => {
                if m.next_hop.len() > 255 {
                    return Err(Error::Unwritable);
                }
                if !next_hop_length(m.afi, m.safi, m.next_hop.len()) {
                    return Err(Error::Unwritable);
                }
                v.extend_from_slice(&m.afi.to_be_bytes());
                v.push(m.safi);
                v.push(m.next_hop.len() as u8);
                v.extend_from_slice(&m.next_hop);
                v.push(0);
                write_nlri(&mut v, m.afi, m.safi, &m.nlri)?;
            }
            Attribute::MpUnreach(m) => {
                v.extend_from_slice(&m.afi.to_be_bytes());
                v.push(m.safi);
                write_nlri(&mut v, m.afi, m.safi, &m.withdrawn)?;
            }
            Attribute::Unknown { flags, kind, value } => {
                if known_flags(*kind).is_some() {
                    return Err(Error::Unwritable);
                }
                if flags & flag::OPTIONAL == 0 {
                    return Err(Error::Unwritable);
                }
                if flags & !(flag::OPTIONAL | flag::TRANSITIVE | flag::PARTIAL) != 0 {
                    return Err(Error::Unwritable);
                }
                if flags & flag::PARTIAL != 0 && flags & flag::TRANSITIVE == 0 {
                    return Err(Error::Unwritable);
                }
                if value.len() > MAX_BODY_LEN {
                    return Err(Error::Unwritable);
                }
                let flags = *flags;
                if *kind == attr::AS4_PATH || *kind == attr::AS4_AGGREGATOR {
                    if negotiated.four_octet_as {
                        return Err(Error::Unwritable);
                    }
                    // A reader keeps the attribute as it is only if it is
                    // well formed.
                    match parse_as4(flags, *kind, value, &[], negotiated) {
                        Ok(Some(Attribute::Unknown { value: read, .. })) if read == *value => {}
                        _ => return Err(Error::Unwritable),
                    }
                }
                return put_attribute(out, flags, *kind, value);
            }
        }
        // Every known type has flags; the match above returned for the rest.
        let flags =
            known_flags(kind).unwrap_or(flag::OPTIONAL) | if partial { flag::PARTIAL } else { 0 };
        put_attribute(out, flags, kind, &v)
    }
}

/// Reads an AS4_PATH or AS4_AGGREGATOR (RFC 6793 section 6). Between two
/// four-octet speakers it is dropped. One that is not optional transitive
/// is an `AttributeFlags` error, and a malformed one, or one naming AS 0
/// (RFC 7607), an `OptionalAttribute` error; RFC 6793 drops the attribute
/// for both. Confederation segments in an AS4_PATH are dropped.
fn parse_as4(
    flags: u8,
    kind: u8,
    v: &[u8],
    raw: &[u8],
    negotiated: &Context,
) -> Result<Option<Attribute>, Error> {
    if negotiated.four_octet_as {
        return Ok(None);
    }
    if flags & (flag::OPTIONAL | flag::TRANSITIVE) != flag::OPTIONAL | flag::TRANSITIVE {
        return Err(Error::AttributeFlags(raw.to_vec()));
    }
    let malformed = || Error::OptionalAttribute(raw.to_vec());
    let value = if kind == attr::AS4_PATH {
        let segments = parse_as_path(v, true)
            .filter(|s| !s.is_empty())
            .ok_or_else(malformed)?;
        let kept: Vec<Segment> = segments
            .into_iter()
            .filter(|s| matches!(s.kind, SegmentKind::Set | SegmentKind::Sequence))
            .collect();
        if kept.is_empty() {
            return Ok(None);
        }
        let mut value = Vec::new();
        put_segments(&mut value, &kept, true).map_err(|_| malformed())?;
        value
    } else {
        let [a, b, c, d, _, _, _, _] = v else {
            return Err(malformed());
        };
        if u32::from_be_bytes([*a, *b, *c, *d]) == 0 {
            return Err(malformed());
        }
        v.to_vec()
    };
    Ok(Some(Attribute::Unknown {
        flags: flags & (flag::OPTIONAL | flag::TRANSITIVE | flag::PARTIAL),
        kind,
        value,
    }))
}

/// Whether an MP_REACH_NLRI next hop of `len` bytes fits the family: RFC
/// 2545 for IPv6, RFC 4760 and RFC 8950 for IPv4. Families this module
/// does not read as prefixes are not checked.
fn next_hop_length(afi: u16, safi: u8, len: usize) -> bool {
    match afi {
        _ if !prefix_family(afi, safi) => true,
        afi::IPV4 => matches!(len, 4 | 16 | 32),
        _ => matches!(len, 16 | 32),
    }
}

/// Writes AS_PATH segments: each 1 to 255 AS numbers, none of them 0.
fn put_segments(v: &mut Vec<u8>, segments: &[Segment], four: bool) -> Result<(), Error> {
    for s in segments {
        if s.asns.is_empty() || s.asns.len() > MAX_SEGMENT_ASNS {
            return Err(Error::Unwritable);
        }
        if s.asns.contains(&0) {
            return Err(Error::Unwritable);
        }
        v.push(s.kind.code());
        v.push(s.asns.len() as u8);
        for &a in &s.asns {
            put_asn(v, a, four)?;
        }
        bound(v)?;
    }
    Ok(())
}

/// Whether `a` can be a NEXT_HOP: RFC 4271 section 6.3 asks for a valid
/// IP host address. Addresses in 0.0.0.0/8 (this network), 127.0.0.0/8
/// (loopback), 224.0.0.0/4 (multicast) and 240.0.0.0/4 (reserved, with
/// the broadcast address) are not.
fn host_address(a: Ipv4Addr) -> bool {
    !matches!(a.octets()[0], 0 | 127 | 224..=255)
}

fn put_asn(v: &mut Vec<u8>, asn: u32, four: bool) -> Result<(), Error> {
    if four {
        v.extend_from_slice(&asn.to_be_bytes());
    } else {
        let a = u16::try_from(asn).map_err(|_| Error::Unwritable)?;
        v.extend_from_slice(&a.to_be_bytes());
    }
    Ok(())
}

fn put_attribute(out: &mut Vec<u8>, flags: u8, kind: u8, value: &[u8]) -> Result<(), Error> {
    if value.len() > MAX_BODY_LEN {
        return Err(Error::Unwritable);
    }
    if value.len() > 255 {
        out.push(flags | flag::EXTENDED_LENGTH);
        out.push(kind);
        out.extend_from_slice(&(value.len() as u16).to_be_bytes());
    } else {
        out.push(flags);
        out.push(kind);
        out.push(value.len() as u8);
    }
    out.extend_from_slice(value);
    bound(out)
}

fn write_nlri(v: &mut Vec<u8>, afi: u16, safi: u8, nlri: &Nlri) -> Result<(), Error> {
    match (nlri, prefix_family(afi, safi)) {
        (Nlri::Prefixes(p), true) => write_prefixes(v, p, afi == afi::IPV6),
        (Nlri::Raw(r), false) => {
            if r.len() > MAX_BODY_LEN {
                return Err(Error::Unwritable);
            }
            v.extend_from_slice(r);
            bound(v)
        }
        _ => Err(Error::Unwritable),
    }
}

/// Reads AS_PATH segments. A segment with no AS numbers, or with AS 0
/// (RFC 7607), makes the path malformed.
fn parse_as_path(b: &[u8], four: bool) -> Option<Vec<Segment>> {
    let mut r = Reader::new(b);
    let size = if four { 4 } else { 2 };
    let mut out = Vec::new();
    while !r.is_empty() {
        let Ok(kind) = r.u8() else {
            return None;
        };
        let kind = SegmentKind::from_code(kind)?;
        let Ok(count) = r.u8() else {
            return None;
        };
        let count = usize::from(count);
        if count == 0 {
            return None;
        }
        let Ok(bytes) = r.take(count * size) else {
            return None;
        };
        let asns: Vec<u32> = bytes
            .chunks_exact(size)
            .map(|c| {
                if four {
                    be32(c, 0)
                } else {
                    be16(c, 0).map(u32::from)
                }
            })
            .collect::<Option<_>>()?;
        if asns.contains(&0) {
            return None;
        }
        out.push(Segment { kind, asns });
    }
    Some(out)
}

fn parse_nlri(r: &[u8], afi: u16, safi: u8) -> Option<Nlri> {
    if prefix_family(afi, safi) {
        Some(Nlri::Prefixes(read_prefixes(r, afi == afi::IPV6)?))
    } else {
        Some(Nlri::Raw(r.to_vec()))
    }
}

fn parse_mp_reach(b: &[u8]) -> Option<MpReach> {
    let mut r = Reader::new(b);
    let (Ok(afi), Ok(safi)) = (r.u16_be(), r.u8()) else {
        return None;
    };
    let Ok(n) = r.u8() else {
        return None;
    };
    if !next_hop_length(afi, safi, usize::from(n)) {
        return None;
    }
    let Ok(next_hop) = r.take(usize::from(n)) else {
        return None;
    };
    let next_hop = next_hop.to_vec();
    let Ok(_reserved) = r.u8() else {
        return None;
    };
    Some(MpReach {
        afi,
        safi,
        next_hop,
        nlri: parse_nlri(r.rest(), afi, safi)?,
    })
}

fn parse_mp_unreach(b: &[u8]) -> Option<MpUnreach> {
    let mut r = Reader::new(b);
    let (Ok(afi), Ok(safi)) = (r.u16_be(), r.u8()) else {
        return None;
    };
    Some(MpUnreach {
        afi,
        safi,
        withdrawn: parse_nlri(r.rest(), afi, safi)?,
    })
}

/// The well-known attributes an UPDATE needs, given whether it carries
/// IPv4 NLRI and whether it has an MP_REACH_NLRI. It returns the first
/// one missing.
fn missing(seen: &[bool; 256], nlri: bool) -> Option<u8> {
    let reach = seen[usize::from(attr::MP_REACH_NLRI)];
    if !nlri && !reach {
        return None;
    }
    let need: &[u8] = if nlri {
        &[attr::ORIGIN, attr::AS_PATH, attr::NEXT_HOP]
    } else {
        &[attr::ORIGIN, attr::AS_PATH]
    };
    need.iter().copied().find(|&k| !seen[usize::from(k)])
}

impl Update {
    /// Reads an UPDATE's body, the bytes after the header, as RFC 4271
    /// does: every error is one that closes the connection. `negotiated` says how
    /// many octets an AS number takes. A body longer than
    /// [`MAX_BODY_LEN`] is a bad length. Two things RFC 6793 drops without
    /// an error are dropped here too: AS4_PATH and AS4_AGGREGATOR in a
    /// four-octet session, and malformed ones in a two-octet session.
    /// MP_REACH_NLRI and MP_UNREACH_NLRI come first in the attributes
    /// read, wherever they were in the message.
    pub fn parse(b: &[u8], negotiated: &Context) -> Result<Update, Error> {
        read_update(b, negotiated, true).map(|r| r.update)
    }

    /// Reads an UPDATE's body with the error handling of RFC 7606, which
    /// closes the connection only when the routes cannot be told apart.
    /// The error it returns is one of those, and its NOTIFICATION is sent.
    /// For other errors it returns what it read and says what to do with
    /// it. LOCAL_PREF is handled as from an internal peer; a world peering
    /// with an external one drops it itself.
    pub fn receive(b: &[u8], negotiated: &Context) -> Result<Received, Error> {
        read_update(b, negotiated, false)
    }

    /// The attribute of type `kind`, if the UPDATE has one.
    pub fn attribute(&self, kind: u8) -> Option<&Attribute> {
        self.attributes.iter().find(|a| a.kind() == kind)
    }

    fn to_body(&self, negotiated: &Context) -> Result<Vec<u8>, Error> {
        // RFC 7606 section 5.1: one kind of routes per UPDATE, and an
        // MP_REACH_NLRI or MP_UNREACH_NLRI first.
        let is_mp = |a: &Attribute| matches!(a, Attribute::MpReach(_) | Attribute::MpUnreach(_));
        let mp = self.attributes.iter().filter(|a| is_mp(a)).count();
        if usize::from(!self.withdrawn.is_empty()) + usize::from(!self.nlri.is_empty()) + mp > 1 {
            return Err(Error::Unwritable);
        }
        if mp == 1 && !self.attributes.first().is_some_and(is_mp) {
            return Err(Error::Unwritable);
        }
        let mut out = vec![0, 0];
        write_prefixes(&mut out, &self.withdrawn, false)?;
        let wlen = (out.len() - 2) as u16;
        out[..2].copy_from_slice(&wlen.to_be_bytes());
        let at = out.len();
        out.extend_from_slice(&[0, 0]);
        let mut seen = [false; 256];
        for a in &self.attributes {
            if core::mem::replace(&mut seen[usize::from(a.kind())], true) {
                return Err(Error::Unwritable);
            }
            a.write(&mut out, negotiated)?;
        }
        let alen = (out.len() - at - 2) as u16;
        out[at..at + 2].copy_from_slice(&alen.to_be_bytes());
        write_prefixes(&mut out, &self.nlri, false)?;
        if missing(&seen, !self.nlri.is_empty()).is_some() {
            return Err(Error::Unwritable);
        }
        bound(&out)?;
        Ok(out)
    }
}

/// An UPDATE read with the error handling of RFC 7606, by
/// [`Update::receive`].
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Received {
    /// What was read. Attributes dropped are left out. The routes are kept
    /// even when `withdraw` is set, so the caller knows which to withdraw.
    pub update: Update,
    /// Set when the routes the UPDATE announces, in `nlri` and in an
    /// MP_REACH_NLRI, are to be handled as withdrawn ("treat-as-withdraw").
    /// It holds the first error that asked for it, for the log; no
    /// NOTIFICATION is sent.
    pub withdraw: Option<Error>,
    /// Attributes dropped, one error each, and the UPDATE read on without
    /// them: a malformed ATOMIC_AGGREGATE, AGGREGATOR, AS4_PATH or
    /// AS4_AGGREGATOR, and `MalformedAttributeList` for each attribute of a
    /// type already read.
    pub discarded: Vec<Error>,
}

/// What RFC 7606 does about an error in an UPDATE.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Handling {
    /// Drop the attribute and read on.
    AttributeDiscard,
    /// Handle the UPDATE's routes as withdrawn.
    TreatAsWithdraw,
    /// Send the NOTIFICATION and close the connection.
    SessionReset,
}

/// How RFC 7606 sections 3 and 7, and RFC 6793 section 6, handle an error
/// in an attribute of type `kind`.
fn handling(kind: u8, e: &Error) -> Handling {
    match (kind, e) {
        (_, Error::UnrecognizedWellKnownAttribute(_)) => Handling::SessionReset,
        (attr::MP_REACH_NLRI | attr::MP_UNREACH_NLRI, _) => Handling::SessionReset,
        (attr::ATOMIC_AGGREGATE | attr::AGGREGATOR | attr::AS4_PATH | attr::AS4_AGGREGATOR, _) => {
            Handling::AttributeDiscard
        }
        _ => Handling::TreatAsWithdraw,
    }
}

/// Reads an UPDATE's body. `strict` returns the first error, as RFC 4271
/// does; otherwise errors are handled as RFC 7606 says.
fn read_update(b: &[u8], negotiated: &Context, strict: bool) -> Result<Received, Error> {
    if b.len() > MAX_BODY_LEN {
        return Err(Error::BadMessageLength(length_field(b)));
    }
    let mut r = Reader::new(b);
    let wlen = r.u16_be().map_err(|_| Error::MalformedAttributeList)?;
    let withdrawn = r
        .take(usize::from(wlen))
        .map_err(|_| Error::MalformedAttributeList)?;
    let alen = r.u16_be().map_err(|_| Error::MalformedAttributeList)?;
    let attr_bytes = r
        .take(usize::from(alen))
        .map_err(|_| Error::MalformedAttributeList)?;
    let mut attrs = Reader::new(attr_bytes);
    let nlri_bytes = r.rest();
    let withdrawn = read_prefixes(withdrawn, false).ok_or(Error::InvalidNetworkField)?;
    // RFC 7606 reads the NLRI first: an error in it closes the connection
    // whatever the attributes hold.
    let early = if strict {
        None
    } else {
        Some(read_prefixes(nlri_bytes, false).ok_or(Error::InvalidNetworkField)?)
    };

    // Types met, whether read or not, and types read and kept.
    let mut seen = [false; 256];
    let mut have = [false; 256];
    let mut broken = false;
    let mut attributes = Vec::new();
    let mut withdraw = None;
    let mut discarded = Vec::new();
    while !attrs.is_empty() {
        let start = attrs.position();
        let header = (|| {
            let (flags, kind) = (attrs.u8()?, attrs.u8()?);
            let n = if flags & flag::EXTENDED_LENGTH != 0 {
                usize::from(attrs.u16_be()?)
            } else {
                usize::from(attrs.u8()?)
            };
            Ok::<_, Truncated>((flags, kind, attrs.take(n)?))
        })();
        let Ok((flags, kind, value)) = header else {
            // RFC 7606 section 4: an attribute that runs past the total
            // attribute length, which still says where the NLRI starts.
            if strict {
                return Err(Error::MalformedAttributeList);
            }
            withdraw.get_or_insert(Error::MalformedAttributeList);
            broken = true;
            break;
        };
        let raw = &attr_bytes[start..attrs.position()];
        if core::mem::replace(&mut seen[usize::from(kind)], true) {
            // RFC 7606 section 3 (g): a repeated MP attribute closes the
            // connection; other repeats are dropped.
            if strict || kind == attr::MP_REACH_NLRI || kind == attr::MP_UNREACH_NLRI {
                return Err(Error::MalformedAttributeList);
            }
            discarded.push(Error::MalformedAttributeList);
            continue;
        }
        match Attribute::parse(flags, kind, value, raw, negotiated) {
            Ok(Some(a)) => {
                have[usize::from(kind)] = true;
                attributes.push(a);
            }
            Ok(None) => {}
            Err(e) => {
                let h = handling(kind, &e);
                let as4 = kind == attr::AS4_PATH || kind == attr::AS4_AGGREGATOR;
                if h == Handling::SessionReset || (strict && !as4) {
                    return Err(e);
                }
                if h == Handling::TreatAsWithdraw {
                    withdraw.get_or_insert(e);
                } else if !strict {
                    discarded.push(e);
                }
            }
        }
    }
    let nlri = match early {
        Some(n) => n,
        None => read_prefixes(nlri_bytes, false).ok_or(Error::InvalidNetworkField)?,
    };
    if let Some(k) = missing(&have, !nlri.is_empty()) {
        // RFC 7606 section 3 (d).
        if strict {
            return Err(Error::MissingWellKnownAttribute(k));
        }
        withdraw.get_or_insert(Error::MissingWellKnownAttribute(k));
    }
    // RFC 7606 section 5.2: an UPDATE that announces nothing but carries
    // attributes other than MP_UNREACH_NLRI cannot be trusted to have been
    // read, so an error stronger than a discard closes the connection.
    if let Some(e) = &withdraw {
        let announces = !nlri.is_empty() || have[usize::from(attr::MP_REACH_NLRI)];
        let others = broken
            || seen
                .iter()
                .enumerate()
                .any(|(k, &s)| s && k != usize::from(attr::MP_UNREACH_NLRI));
        if !announces && others {
            return Err(e.clone());
        }
    }
    // RFC 7606 section 5.1 puts MP_REACH_NLRI and MP_UNREACH_NLRI first.
    attributes.sort_by_key(|a| !matches!(a, Attribute::MpReach(_) | Attribute::MpUnreach(_)));
    Ok(Received {
        update: Update {
            withdrawn,
            attributes,
            nlri,
        },
        withdraw,
        discarded,
    })
}

/// A NOTIFICATION message: an error code, a subcode and data that depends
/// on them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Notification {
    /// The error code, one of [`code`]'s.
    pub code: u8,
    /// The subcode, one of [`subcode`]'s for the code, or 0.
    pub subcode: u8,
    /// The data, at most [`MAX_BODY_LEN`] less 2 bytes.
    pub data: Vec<u8>,
}

impl Notification {
    fn parse(b: &[u8]) -> Option<Notification> {
        let [code, subcode, data @ ..] = b else {
            return None;
        };
        Some(Notification {
            code: *code,
            subcode: *subcode,
            data: data.to_vec(),
        })
    }

    fn to_body(&self) -> Result<Vec<u8>, Error> {
        if self.data.len() > MAX_BODY_LEN - 2 {
            return Err(Error::Unwritable);
        }
        let mut out = vec![self.code, self.subcode];
        out.extend_from_slice(&self.data);
        Ok(out)
    }
}

impl core::fmt::Display for Notification {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let name = match self.code {
            code::MESSAGE_HEADER => "message header error",
            code::OPEN_MESSAGE => "OPEN message error",
            code::UPDATE_MESSAGE => "UPDATE message error",
            code::HOLD_TIMER_EXPIRED => "hold timer expired",
            code::FSM => "finite state machine error",
            code::CEASE => "cease",
            code::ROUTE_REFRESH_MESSAGE => "ROUTE-REFRESH message error",
            _ => "error",
        };
        write!(f, "{name} (code {}, subcode {})", self.code, self.subcode)
    }
}

/// A ROUTE-REFRESH message (RFC 2918): a request to send the routes of one
/// address family again.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RouteRefresh {
    /// The address family.
    pub afi: u16,
    /// The byte RFC 2918 reserves. RFC 7313 uses it as a subtype: 0 for a
    /// plain request, 1 and 2 for the start and end of a refresh.
    pub subtype: u8,
    /// The subsequent address family.
    pub safi: u8,
}

impl RouteRefresh {
    fn parse(b: &[u8]) -> Option<RouteRefresh> {
        let [a0, a1, subtype, safi] = b else {
            return None;
        };
        Some(RouteRefresh {
            afi: u16::from_be_bytes([*a0, *a1]),
            subtype: *subtype,
            safi: *safi,
        })
    }

    fn to_body(self) -> Vec<u8> {
        let [a0, a1] = self.afi.to_be_bytes();
        vec![a0, a1, self.subtype, self.safi]
    }
}

/// The length field a message with body `b` would carry, or `u16::MAX`
/// if it does not fit.
fn length_field(b: &[u8]) -> u16 {
    u16::try_from(b.len().saturating_add(HEADER_LEN)).unwrap_or(u16::MAX)
}

/// Fails once a body being written has passed what a message can hold.
fn bound(out: &[u8]) -> Result<(), Error> {
    if out.len() > MAX_BODY_LEN {
        Err(Error::Unwritable)
    } else {
        Ok(())
    }
}

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::{Attribute, Context, Error, Frame, MAX_MESSAGE_LEN, Message, Update, kind};
    use fictionet::stdlib::codec::Wire;

    /// Every combination of the session settings.
    pub const CONTEXTS: [Context; 4] = [
        Context {
            four_octet_as: false,
            enhanced_route_refresh: false,
        },
        Context {
            four_octet_as: true,
            enhanced_route_refresh: false,
        },
        Context {
            four_octet_as: false,
            enhanced_route_refresh: true,
        },
        Context {
            four_octet_as: true,
            enhanced_route_refresh: true,
        },
    ];

    /// Checks what the fuzz target checks: a message read can be written,
    /// unless it mixes kinds of routes, and reads back the same. The
    /// error handling of RFC 7606 closes the connection only for errors
    /// the strict reader has too.
    pub fn check_frame(frame: &Frame) {
        for negotiated in CONTEXTS {
            if frame.kind == kind::UPDATE {
                let strict = Message::decode(frame, &negotiated);
                match Update::receive(&frame.body, &negotiated) {
                    Ok(r) => {
                        if r.withdraw.is_some() {
                            assert!(strict.is_err());
                        }
                        if let Ok(m) = strict {
                            assert_eq!(m, Message::Update(r.update));
                        }
                    }
                    Err(e) => {
                        assert!(strict.is_err());
                        assert!(
                            encode(
                                &Message::Notification(e.notification().unwrap()),
                                &negotiated
                            )
                            .is_ok()
                        );
                    }
                }
            }
            if let Ok(m) = Message::decode(frame, &negotiated) {
                if mixes(&m) {
                    assert!(matches!(encode(&m, &negotiated), Err(Error::Unwritable)));
                    continue;
                }
                let bytes = encode(&m, &negotiated)
                    .unwrap_or_else(|e| panic!("{m:?} cannot be written: {e}"));
                assert!(bytes.len() <= MAX_MESSAGE_LEN);
                let back = Frame::parse(&bytes).unwrap();
                assert_eq!(Message::decode(&back, &negotiated), Ok(m));
            } else if let Err(e) = Message::decode(frame, &negotiated) {
                let n = e.notification().unwrap();
                assert!(encode(&Message::Notification(n), &negotiated).is_ok());
            }
        }
    }

    /// Encodes a message with its negotiated context.
    pub fn encode(message: &Message, context: &Context) -> Result<Vec<u8>, Error> {
        message.to_frame(context)?.to_bytes()
    }

    /// Whether an UPDATE mixes route kinds that a writer refuses.
    pub fn mixes(m: &Message) -> bool {
        let Message::Update(u) = m else { return false };
        let mp = u
            .attributes
            .iter()
            .filter(|a| matches!(a, Attribute::MpReach(_) | Attribute::MpUnreach(_)))
            .count();
        usize::from(!u.withdrawn.is_empty()) + usize::from(!u.nlri.is_empty()) + mp > 1
    }
}

