//! Diameter: reading and writing messages and AVPs, with no I/O.
//!
//! `Message` and `Avp` implement `Wire`, and `codec::Frames<Message>` decodes
//! the message stream. There is no peer session or server layer. Capability
//! exchange, watchdog timing, request correlation, and transport belong to
//! world code.
//!
//! Diameter is the authentication, authorization and accounting protocol
//! of mobile and carrier networks. An MME asks an HSS whether a subscriber
//! may attach, and a gateway asks a charging server how much credit is
//! left. Each such question is a Diameter request, and each has an answer.
//! Two peers hold a TCP or SCTP connection, usually on port 3868. They open
//! it with a Capabilities-Exchange and keep it alive with Device-Watchdog
//! messages. This module follows RFC 6733.
//!
//! A message is a 20-byte header and a list of AVPs (attribute-value
//! pairs). The header names the command, the application, and two
//! identifiers that tie an answer to its request. Each AVP has a code,
//! flags, an optional vendor ID and data, padded to a multiple of 4 bytes.
//! The data's format (an integer, a string, an address, a list of more
//! AVPs) is not on the wire. It comes from a dictionary, so [`Avp`] keeps
//! the raw bytes and [`Avp::value`] reads them in the [`Format`] the caller
//! names. [`base_format`] is the dictionary of RFC 6733's own AVPs, and
//! [`check`] reads every AVP of a message against a dictionary, grouped
//! AVPs included, down to [`MAX_DEPTH`] levels.
//!
//! A world that plays a Diameter server pushes connection bytes into a
//! [`Stream<codec::Frames<Message>>`](fictionet::stdlib::codec::Stream), gets [`Message`]s back,
//! and writes each answer's bytes to the connection. Which applications,
//! subscribers and sessions exist is up to world code.
//!
//! Each [`Error`] names the Result-Code a real server answers it
//! with.
//!
//! ```
//! use fictionet::stdlib::codec::Frames;
//! use fictionet::stdlib::codec::{Stream, Wire};
//! use fictionet::stdlib::protocols::diameter::{avp, command, result, Avp, Identity, Message, Value};
//!
//! /// Answers a Device-Watchdog-Request, as the HSS of a pretend network.
//! fn answer(request: &Message, host: &Identity, realm: &Identity) -> Option<Message> {
//!     if !request.request || request.command != command::DEVICE_WATCHDOG {
//!         return None;
//!     }
//!     let mut reply = request.answer();
//!     reply.avps.push(Avp::new(avp::RESULT_CODE, &Value::Unsigned32(result::SUCCESS)).unwrap());
//!     reply.avps.push(Avp::new(avp::ORIGIN_HOST, &Value::DiameterIdentity(host.clone())).unwrap());
//!     reply.avps.push(Avp::new(avp::ORIGIN_REALM, &Value::DiameterIdentity(realm.clone())).unwrap());
//!     Some(reply)
//! }
//!
//! let host = Identity::new("hss.example.net").unwrap();
//! let realm = Identity::new("example.net").unwrap();
//!
//! // A peer's watchdog request: hop-by-hop 7, end-to-end 9.
//! let mut dwr = Message::request(command::DEVICE_WATCHDOG, 0, 7, 9);
//! let peer = Identity::new("mme.example.net").unwrap();
//! dwr.avps.push(Avp::new(avp::ORIGIN_HOST, &Value::DiameterIdentity(peer)).unwrap());
//! dwr.avps.push(Avp::new(avp::ORIGIN_REALM, &Value::DiameterIdentity(realm.clone())).unwrap());
//! let bytes = dwr.to_bytes().unwrap();
//! // The header, then AVPs of 8 + 15 and 8 + 11 bytes, padded to 24 and 20.
//! assert_eq!(bytes.len(), 20 + 24 + 20);
//!
//! let mut decoder = Stream::new(Frames::<Message>::new());
//! assert_eq!(decoder.push(&bytes), bytes.len());
//! let got = decoder.next().unwrap().unwrap().unwrap();
//! assert_eq!(got, dwr);
//! let reply = answer(&got, &host, &realm).unwrap();
//! let back = Message::parse(&reply.to_bytes().unwrap()).unwrap();
//! assert!(!back.request);
//! assert_eq!((back.hop_by_hop, back.end_to_end), (7, 9));
//! assert_eq!(back.avp(avp::RESULT_CODE).and_then(Avp::as_u32), Some(result::SUCCESS));
//! ```

use fictionet::stdlib::codec::pad_to_4 as padded;
use fictionet::stdlib::codec::{be24, be32};
use std::net::{Ipv4Addr, Ipv6Addr};

use fictionet::stdlib::codec::Wire;

/// The port Diameter peers listen on, over TCP or SCTP.
pub const PORT: u16 = 3868;
/// The port Diameter peers listen on with TLS or DTLS.
pub const TLS_PORT: u16 = 5658;
/// The protocol version in every message header.
pub const VERSION: u8 = 1;
/// The length of a message header.
pub const HEADER_LEN: usize = 20;
/// The length of an AVP header without a vendor ID.
pub const AVP_HEADER_LEN: usize = 8;
/// The length of an AVP header with a vendor ID.
pub const VENDOR_AVP_HEADER_LEN: usize = 12;
/// The longest message: the largest multiple of 4 the 24-bit length field
/// can hold.
pub const MAX_MESSAGE: usize = 0x00ff_fffc;
/// The largest message accepted by [`codec::Frames<Message>::new`](fictionet::stdlib::codec::Frames::new).
pub const DEFAULT_LIMIT: usize = 65_536;
/// The most data one AVP with a vendor ID can carry in a message. One
/// without a vendor ID can carry 4 bytes more. Writers refuse data that
/// exceeds the applicable limit.
pub const MAX_AVP_DATA: usize = MAX_MESSAGE - HEADER_LEN - VENDOR_AVP_HEADER_LEN;
/// The most AVPs in one list: a message's, or one grouped AVP's.
pub const MAX_AVPS: usize = 4096;
/// The most levels of grouped AVPs [`check`] reads into.
pub const MAX_DEPTH: usize = 8;
/// The longest [`Identity`]: the longest DNS name, written as text.
pub const MAX_IDENTITY: usize = 253;
/// The longest label, the part of an [`Identity`] between dots.
pub const MAX_LABEL: usize = 63;

/// Bits of the command flags in the message header.
pub mod flags {
    /// The message is a request. Clear in an answer.
    pub const REQUEST: u8 = 0x80;
    /// The message may be proxied, relayed or redirected.
    pub const PROXIABLE: u8 = 0x40;
    /// The answer reports a protocol error. Never set in a request.
    pub const ERROR: u8 = 0x20;
    /// The request may be a retransmission.
    pub const RETRANSMIT: u8 = 0x10;
}

/// Bits of the flags in an AVP header.
pub mod avp_flags {
    /// A vendor ID follows the length.
    pub const VENDOR: u8 = 0x80;
    /// The receiver must understand the AVP or reject the message.
    pub const MANDATORY: u8 = 0x40;
    /// Reserved for end-to-end security. RFC 6733 deprecates it.
    pub const PROTECTED: u8 = 0x20;
}

/// The command codes of the base protocol. Each names a request and its
/// answer, told apart by the request flag.
pub mod command {
    /// Capabilities-Exchange-Request and Answer (CER and CEA).
    pub const CAPABILITIES_EXCHANGE: u32 = 257;
    /// Re-Auth-Request and Answer (RAR and RAA).
    pub const RE_AUTH: u32 = 258;
    /// Accounting-Request and Answer (ACR and ACA).
    pub const ACCOUNTING: u32 = 271;
    /// Abort-Session-Request and Answer (ASR and ASA).
    pub const ABORT_SESSION: u32 = 274;
    /// Session-Termination-Request and Answer (STR and STA).
    pub const SESSION_TERMINATION: u32 = 275;
    /// Device-Watchdog-Request and Answer (DWR and DWA).
    pub const DEVICE_WATCHDOG: u32 = 280;
    /// Disconnect-Peer-Request and Answer (DPR and DPA).
    pub const DISCONNECT_PEER: u32 = 282;
}

/// Application IDs with a meaning of their own.
pub mod application {
    /// The base protocol's own messages, such as CER and DWR.
    pub const COMMON: u32 = 0;
    /// Base accounting.
    pub const BASE_ACCOUNTING: u32 = 3;
    /// A relay agent: it forwards every application.
    pub const RELAY: u32 = 0xffff_ffff;
}

/// The codes of the base protocol's AVPs (RFC 6733, section 4.5).
/// The function `base_format` gives each one's format.
pub mod avp {
    /// The USER-NAME AVP code.
    pub const USER_NAME: u32 = 1;
    /// The CLASS AVP code.
    pub const CLASS: u32 = 25;
    /// The SESSION-TIMEOUT AVP code.
    pub const SESSION_TIMEOUT: u32 = 27;
    /// The PROXY-STATE AVP code.
    pub const PROXY_STATE: u32 = 33;
    /// The ACCT-SESSION-ID AVP code.
    pub const ACCT_SESSION_ID: u32 = 44;
    /// The ACCT-MULTI-SESSION-ID AVP code.
    pub const ACCT_MULTI_SESSION_ID: u32 = 50;
    /// The EVENT-TIMESTAMP AVP code.
    pub const EVENT_TIMESTAMP: u32 = 55;
    /// The ACCT-INTERIM-INTERVAL AVP code.
    pub const ACCT_INTERIM_INTERVAL: u32 = 85;
    /// The HOST-IP-ADDRESS AVP code.
    pub const HOST_IP_ADDRESS: u32 = 257;
    /// The AUTH-APPLICATION-ID AVP code.
    pub const AUTH_APPLICATION_ID: u32 = 258;
    /// The ACCT-APPLICATION-ID AVP code.
    pub const ACCT_APPLICATION_ID: u32 = 259;
    /// The VENDOR-SPECIFIC-APPLICATION-ID AVP code.
    pub const VENDOR_SPECIFIC_APPLICATION_ID: u32 = 260;
    /// The REDIRECT-HOST-USAGE AVP code.
    pub const REDIRECT_HOST_USAGE: u32 = 261;
    /// The REDIRECT-MAX-CACHE-TIME AVP code.
    pub const REDIRECT_MAX_CACHE_TIME: u32 = 262;
    /// The SESSION-ID AVP code.
    pub const SESSION_ID: u32 = 263;
    /// The ORIGIN-HOST AVP code.
    pub const ORIGIN_HOST: u32 = 264;
    /// The SUPPORTED-VENDOR-ID AVP code.
    pub const SUPPORTED_VENDOR_ID: u32 = 265;
    /// The VENDOR-ID AVP code.
    pub const VENDOR_ID: u32 = 266;
    /// The FIRMWARE-REVISION AVP code.
    pub const FIRMWARE_REVISION: u32 = 267;
    /// The RESULT-CODE AVP code.
    pub const RESULT_CODE: u32 = 268;
    /// The PRODUCT-NAME AVP code.
    pub const PRODUCT_NAME: u32 = 269;
    /// The SESSION-BINDING AVP code.
    pub const SESSION_BINDING: u32 = 270;
    /// The SESSION-SERVER-FAILOVER AVP code.
    pub const SESSION_SERVER_FAILOVER: u32 = 271;
    /// The MULTI-ROUND-TIME-OUT AVP code.
    pub const MULTI_ROUND_TIME_OUT: u32 = 272;
    /// The DISCONNECT-CAUSE AVP code.
    pub const DISCONNECT_CAUSE: u32 = 273;
    /// The AUTH-REQUEST-TYPE AVP code.
    pub const AUTH_REQUEST_TYPE: u32 = 274;
    /// The AUTH-GRACE-PERIOD AVP code.
    pub const AUTH_GRACE_PERIOD: u32 = 276;
    /// The AUTH-SESSION-STATE AVP code.
    pub const AUTH_SESSION_STATE: u32 = 277;
    /// The ORIGIN-STATE-ID AVP code.
    pub const ORIGIN_STATE_ID: u32 = 278;
    /// The FAILED-AVP AVP code.
    pub const FAILED_AVP: u32 = 279;
    /// The PROXY-HOST AVP code.
    pub const PROXY_HOST: u32 = 280;
    /// The ERROR-MESSAGE AVP code.
    pub const ERROR_MESSAGE: u32 = 281;
    /// The ROUTE-RECORD AVP code.
    pub const ROUTE_RECORD: u32 = 282;
    /// The DESTINATION-REALM AVP code.
    pub const DESTINATION_REALM: u32 = 283;
    /// The PROXY-INFO AVP code.
    pub const PROXY_INFO: u32 = 284;
    /// The RE-AUTH-REQUEST-TYPE AVP code.
    pub const RE_AUTH_REQUEST_TYPE: u32 = 285;
    /// The ACCOUNTING-SUB-SESSION-ID AVP code.
    pub const ACCOUNTING_SUB_SESSION_ID: u32 = 287;
    /// The AUTHORIZATION-LIFETIME AVP code.
    pub const AUTHORIZATION_LIFETIME: u32 = 291;
    /// The REDIRECT-HOST AVP code.
    pub const REDIRECT_HOST: u32 = 292;
    /// The DESTINATION-HOST AVP code.
    pub const DESTINATION_HOST: u32 = 293;
    /// The ERROR-REPORTING-HOST AVP code.
    pub const ERROR_REPORTING_HOST: u32 = 294;
    /// The TERMINATION-CAUSE AVP code.
    pub const TERMINATION_CAUSE: u32 = 295;
    /// The ORIGIN-REALM AVP code.
    pub const ORIGIN_REALM: u32 = 296;
    /// The EXPERIMENTAL-RESULT AVP code.
    pub const EXPERIMENTAL_RESULT: u32 = 297;
    /// The EXPERIMENTAL-RESULT-CODE AVP code.
    pub const EXPERIMENTAL_RESULT_CODE: u32 = 298;
    /// The INBAND-SECURITY-ID AVP code.
    pub const INBAND_SECURITY_ID: u32 = 299;
    /// The ACCOUNTING-RECORD-TYPE AVP code.
    pub const ACCOUNTING_RECORD_TYPE: u32 = 480;
    /// The ACCOUNTING-REALTIME-REQUIRED AVP code.
    pub const ACCOUNTING_REALTIME_REQUIRED: u32 = 483;
    /// The ACCOUNTING-RECORD-NUMBER AVP code.
    pub const ACCOUNTING_RECORD_NUMBER: u32 = 485;
}

/// Values of the Result-Code AVP (RFC 6733, section 7.1). The thousands
/// digit is the class: 1 informational, 2 success, 3 protocol error, 4
/// transient failure, 5 permanent failure.
pub mod result {
    /// The MULTI-ROUND-AUTH Result-Code.
    pub const MULTI_ROUND_AUTH: u32 = 1001;
    /// The SUCCESS Result-Code.
    pub const SUCCESS: u32 = 2001;
    /// The LIMITED-SUCCESS Result-Code.
    pub const LIMITED_SUCCESS: u32 = 2002;
    /// The COMMAND-UNSUPPORTED Result-Code.
    pub const COMMAND_UNSUPPORTED: u32 = 3001;
    /// The UNABLE-TO-DELIVER Result-Code.
    pub const UNABLE_TO_DELIVER: u32 = 3002;
    /// The REALM-NOT-SERVED Result-Code.
    pub const REALM_NOT_SERVED: u32 = 3003;
    /// The TOO-BUSY Result-Code.
    pub const TOO_BUSY: u32 = 3004;
    /// The LOOP-DETECTED Result-Code.
    pub const LOOP_DETECTED: u32 = 3005;
    /// The REDIRECT-INDICATION Result-Code.
    pub const REDIRECT_INDICATION: u32 = 3006;
    /// The APPLICATION-UNSUPPORTED Result-Code.
    pub const APPLICATION_UNSUPPORTED: u32 = 3007;
    /// The INVALID-HDR-BITS Result-Code.
    pub const INVALID_HDR_BITS: u32 = 3008;
    /// The INVALID-AVP-BITS Result-Code.
    pub const INVALID_AVP_BITS: u32 = 3009;
    /// The UNKNOWN-PEER Result-Code.
    pub const UNKNOWN_PEER: u32 = 3010;
    /// The AUTHENTICATION-REJECTED Result-Code.
    pub const AUTHENTICATION_REJECTED: u32 = 4001;
    /// The OUT-OF-SPACE Result-Code.
    pub const OUT_OF_SPACE: u32 = 4002;
    /// The ELECTION-LOST Result-Code.
    pub const ELECTION_LOST: u32 = 4003;
    /// The AVP-UNSUPPORTED Result-Code.
    pub const AVP_UNSUPPORTED: u32 = 5001;
    /// The UNKNOWN-SESSION-ID Result-Code.
    pub const UNKNOWN_SESSION_ID: u32 = 5002;
    /// The AUTHORIZATION-REJECTED Result-Code.
    pub const AUTHORIZATION_REJECTED: u32 = 5003;
    /// The INVALID-AVP-VALUE Result-Code.
    pub const INVALID_AVP_VALUE: u32 = 5004;
    /// The MISSING-AVP Result-Code.
    pub const MISSING_AVP: u32 = 5005;
    /// The RESOURCES-EXCEEDED Result-Code.
    pub const RESOURCES_EXCEEDED: u32 = 5006;
    /// The CONTRADICTING-AVPS Result-Code.
    pub const CONTRADICTING_AVPS: u32 = 5007;
    /// The AVP-NOT-ALLOWED Result-Code.
    pub const AVP_NOT_ALLOWED: u32 = 5008;
    /// The AVP-OCCURS-TOO-MANY-TIMES Result-Code.
    pub const AVP_OCCURS_TOO_MANY_TIMES: u32 = 5009;
    /// The NO-COMMON-APPLICATION Result-Code.
    pub const NO_COMMON_APPLICATION: u32 = 5010;
    /// The UNSUPPORTED-VERSION Result-Code.
    pub const UNSUPPORTED_VERSION: u32 = 5011;
    /// The UNABLE-TO-COMPLY Result-Code.
    pub const UNABLE_TO_COMPLY: u32 = 5012;
    /// The INVALID-BIT-IN-HEADER Result-Code.
    pub const INVALID_BIT_IN_HEADER: u32 = 5013;
    /// The INVALID-AVP-LENGTH Result-Code.
    pub const INVALID_AVP_LENGTH: u32 = 5014;
    /// The INVALID-MESSAGE-LENGTH Result-Code.
    pub const INVALID_MESSAGE_LENGTH: u32 = 5015;
    /// The INVALID-AVP-BIT-COMBO Result-Code.
    pub const INVALID_AVP_BIT_COMBO: u32 = 5016;
    /// The NO-COMMON-SECURITY Result-Code.
    pub const NO_COMMON_SECURITY: u32 = 5017;
}

/// Values of the Disconnect-Cause AVP, sent in a Disconnect-Peer-Request.
pub mod disconnect_cause {
    /// The peer is going down and will come back.
    pub const REBOOTING: i32 = 0;
    /// The peer has too many connections.
    pub const BUSY: i32 = 1;
    /// The peer has no use for this connection.
    pub const DO_NOT_WANT_TO_TALK_TO_YOU: i32 = 2;
}

/// The name of a base protocol command, such as "Device-Watchdog" for 280.
pub fn command_name(code: u32) -> Option<&'static str> {
    Some(match code {
        command::CAPABILITIES_EXCHANGE => "Capabilities-Exchange",
        command::RE_AUTH => "Re-Auth",
        command::ACCOUNTING => "Accounting",
        command::ABORT_SESSION => "Abort-Session",
        command::SESSION_TERMINATION => "Session-Termination",
        command::DEVICE_WATCHDOG => "Device-Watchdog",
        command::DISCONNECT_PEER => "Disconnect-Peer",
        _ => return None,
    })
}

/// Why a message's header cannot frame it: the faults that end a
/// [`codec::Frames<Message>`](fictionet::stdlib::codec::Frames) stream, its [`fictionet::stdlib::codec::Decode::Error`]. [`Message::parse`] reports
/// them as [`Error::Frame`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FrameError {
    /// The version byte was not 1.
    Version(u8),
    /// The message length was below the header's 20 bytes or not a
    /// multiple of 4.
    MessageLength(u32),
    /// The message length was above the reader's limit.
    TooBig(u32),
}

impl FrameError {
    /// The Result-Code a server answers it with.
    pub fn result_code(self) -> u32 {
        match self {
            FrameError::Version(_) => result::UNSUPPORTED_VERSION,
            FrameError::MessageLength(_) => result::INVALID_MESSAGE_LENGTH,
            FrameError::TooBig(_) => result::RESOURCES_EXCEEDED,
        }
    }
}

fictionet::error_display!(FrameError, f, {
    FrameError::Version(v) => write!(f, "Diameter version {v}, not 1"),
    FrameError::MessageLength(n) => {
        write!(f, "message length {n}, below 20 or not a multiple of 4")
    }
    FrameError::TooBig(n) => write!(f, "message length {n}, above the limit"),
});

/// Why bytes are not a Diameter message, or an AVP is not what its
/// dictionary says: the module's error, and the reason inside an
/// [`AvpFault`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Error {
    /// The header cannot frame the message.
    Frame(FrameError),
    /// An AVP's length was shorter than its header, ran past the bytes
    /// that hold it, left out the padding an AVP in a list needs, or did
    /// not match its format's fixed size. Also an AVP too large to fit in
    /// one message.
    AvpLength {
        /// The AVP's code, or 0 if fewer than 4 bytes were left.
        code: u32,
        /// The AVP's length field, or how many bytes were left if the
        /// header itself did not fit.
        length: u32,
    },
    /// One list held more than [`MAX_AVPS`] AVPs.
    TooManyAvps,
    /// Grouped AVPs nested deeper than [`MAX_DEPTH`]. It holds the code of
    /// the grouped AVP that went too deep.
    TooDeep(u32),
    /// An AVP's data was not a valid value of its format.
    Value {
        /// The AVP's code.
        code: u32,
        /// The format its data was read as.
        format: Format,
    },
    /// The header's flags were a combination RFC 6733 forbids: the E flag
    /// on a request, or the T flag on an answer. It holds the flags byte.
    /// [`Message::check_header`] reports it.
    HeaderBits(u8),
    /// An AVP's flags were a combination RFC 6733 forbids: the V flag with
    /// vendor ID 0. [`check`] reports it.
    AvpBits {
        /// The AVP's code.
        code: u32,
    },
    /// The input ends before a complete message.
    Incomplete,
    /// Bytes follow a complete wire value.
    Trailing {
        /// Number of trailing bytes.
        remaining: usize,
    },
    /// The value cannot be written without changing it.
    Unwritable,
}

impl Error {
    /// The Result-Code a server answers a read error with.
    /// [`Error::Unwritable`] is a write-side error and must never produce
    /// a reply. Its fallback code here is not a response to a peer.
    pub fn result_code(self) -> u32 {
        match self {
            Error::Incomplete | Error::Trailing { .. } | Error::Unwritable => {
                result::INVALID_MESSAGE_LENGTH
            }
            Error::HeaderBits(_) => result::INVALID_HDR_BITS,
            Error::AvpBits { .. } => result::INVALID_AVP_BITS,
            Error::Frame(e) => e.result_code(),
            Error::TooManyAvps | Error::TooDeep(_) => result::RESOURCES_EXCEEDED,
            Error::AvpLength { .. } => result::INVALID_AVP_LENGTH,
            Error::Value { .. } => result::INVALID_AVP_VALUE,
        }
    }
}

fictionet::error_display!(Error, f, {
    Error::Incomplete => f.write_str("incomplete Diameter message"),
    Error::Trailing { remaining } => write!(f, "{remaining} bytes after Diameter value"),
    Error::Unwritable => {
        f.write_str("Diameter value cannot be written without changing it")
    }
    Error::Frame(e) => e.fmt(f),
    Error::AvpLength { code, length } => {
        write!(f, "AVP {code} has length {length}, which does not fit")
    }
    Error::TooManyAvps => write!(f, "more than {MAX_AVPS} AVPs in one list"),
    Error::TooDeep(code) => {
        write!(f, "grouped AVP {code} nests deeper than {MAX_DEPTH} levels")
    }
    Error::Value { code, format } => {
        write!(f, "AVP {code} is not a valid {}", format.name())
    }
    Error::HeaderBits(flags) => {
        write!(f, "header flags {flags:#04x} are a forbidden combination")
    }
    Error::AvpBits { code } => write!(f, "AVP {code} has the vendor flag with vendor ID 0"),
});

impl From<FrameError> for Error {
    fn from(e: FrameError) -> Error {
        Error::Frame(e)
    }
}

/// One Diameter message: the header's fields and the AVPs it carries. The
/// version is always 1 and the length is worked out from the AVPs, so
/// neither is kept. The header's reserved flag bits are ignored on read
/// and written as 0, as RFC 6733 asks.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Message {
    /// The R flag: a request, not an answer.
    pub request: bool,
    /// The P flag: agents may proxy, relay or redirect it.
    pub proxiable: bool,
    /// The E flag: an answer that reports a protocol error. RFC 6733
    /// forbids it in a request. Readers accept it there, and
    /// [`Message::check_header`] reports it.
    pub error: bool,
    /// The T flag: a request sent again after a link failed. RFC 6733
    /// forbids it in an answer, which [`Message::check_header`] reports.
    pub retransmit: bool,
    /// The command code. Only its low 24 bits go on the wire, so
    /// [`Wire::write`] refuses a larger one.
    pub command: u32,
    /// The application the message belongs to, 0 for the base protocol.
    pub application: u32,
    /// Chosen by the sender of a request, and copied into the answer, so
    /// it can match answers to requests on one connection.
    pub hop_by_hop: u32,
    /// Chosen by the request's origin and kept through every agent, so it
    /// can spot duplicates.
    pub end_to_end: u32,
    /// The AVPs, in order.
    pub avps: Vec<Avp>,
}

impl Message {
    /// A request with no AVPs and only the request flag set.
    pub fn request(command: u32, application: u32, hop_by_hop: u32, end_to_end: u32) -> Message {
        Message {
            request: true,
            proxiable: false,
            error: false,
            retransmit: false,
            command,
            application,
            hop_by_hop,
            end_to_end,
            avps: Vec::new(),
        }
    }

    /// An answer to this message: the same command, application,
    /// identifiers and proxiable flag, with the other flags clear. As RFC
    /// 6733 asks (section 6.2), it carries the request's first Session-Id
    /// and all its Proxy-Info AVPs, in order, and no others yet. Add the
    /// Result-Code, Origin-Host and Origin-Realm after them. A protocol
    /// error answer also sets [`Message::error`].
    pub fn answer(&self) -> Message {
        let base = |code| move |a: &&Avp| a.code == code && a.vendor.is_none();
        let session = self.avps.iter().find(base(avp::SESSION_ID));
        let proxies = self.avps.iter().filter(base(avp::PROXY_INFO));
        Message {
            request: false,
            proxiable: self.proxiable,
            error: false,
            retransmit: false,
            command: self.command,
            application: self.application,
            hop_by_hop: self.hop_by_hop,
            end_to_end: self.end_to_end,
            avps: session.into_iter().chain(proxies).cloned().collect(),
        }
    }

    /// The header's flags byte.
    pub fn flags(&self) -> u8 {
        let mut f = 0;
        for (on, bit) in [
            (self.request, flags::REQUEST),
            (self.proxiable, flags::PROXIABLE),
            (self.error, flags::ERROR),
            (self.retransmit, flags::RETRANSMIT),
        ] {
            if on {
                f |= bit;
            }
        }
        f
    }

    /// The first AVP with code `code` and no vendor ID.
    pub fn avp(&self, code: u32) -> Option<&Avp> {
        self.avps
            .iter()
            .find(|a| a.code == code && a.vendor.is_none())
    }

    /// The first AVP with code `code` in vendor `vendor`'s space, such as
    /// 3GPP's (10415).
    pub fn vendor_avp(&self, code: u32, vendor: u32) -> Option<&Avp> {
        self.avps
            .iter()
            .find(|a| a.code == code && a.vendor == Some(vendor))
    }

    // Validate framing before either parser interprets the AVPs.
    fn frame_length(b: &[u8], limit: usize) -> Result<Option<usize>, FrameError> {
        let limit = limit.clamp(HEADER_LEN, MAX_MESSAGE);
        let Some(&version) = b.first() else {
            return Ok(None);
        };
        if version != VERSION {
            return Err(FrameError::Version(version));
        }
        if b.len() < 4 {
            return Ok(None);
        }
        let Some(length) = be24(b, 1) else {
            return Ok(None);
        };
        let len = length as usize;
        if len < HEADER_LEN || !len.is_multiple_of(4) {
            return Err(FrameError::MessageLength(length));
        }
        if len > limit {
            return Err(FrameError::TooBig(length));
        }
        Ok(Some(len))
    }

    /// The header fields of the at least [`HEADER_LEN`] bytes `h`, with
    /// no AVPs.
    fn header(h: &[u8]) -> Option<Message> {
        let f = h[4];
        Some(Message {
            request: f & flags::REQUEST != 0,
            proxiable: f & flags::PROXIABLE != 0,
            error: f & flags::ERROR != 0,
            retransmit: f & flags::RETRANSMIT != 0,
            command: be24(h, 5)?,
            application: be32(h, 8)?,
            hop_by_hop: be32(h, 12)?,
            end_to_end: be32(h, 16)?,
            avps: Vec::new(),
        })
    }

    /// Checks the header's flags against RFC 6733, section 3: the E flag
    /// is never set in a request, and the T flag never in an answer.
    /// Readers accept either, since the answer to them is
    /// [`result::INVALID_HDR_BITS`] and the connection stays up.
    pub fn check_header(&self) -> Result<(), Error> {
        if (self.request && self.error) || (!self.request && self.retransmit) {
            return Err(Error::HeaderBits(self.flags()));
        }
        Ok(())
    }
}

impl Wire for Message {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one message. Refuses invalid versions or lengths, truncated
    /// messages, malformed AVPs, excessive AVP counts, and trailing bytes.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let length = Self::frame_length(bytes, MAX_MESSAGE)?.ok_or(Error::Incomplete)?;
        let body = bytes.get(HEADER_LEN..length).ok_or(Error::Incomplete)?;
        if bytes.len() != length {
            return Err(Error::Trailing {
                remaining: bytes.len() - length,
            });
        }
        Ok(Self {
            avps: Avp::parse_list(body)?,
            ..Self::header(bytes).ok_or(Error::Incomplete)?
        })
    }

    /// Appends one message. Refuses commands above 24 bits, more than
    /// [`MAX_AVPS`] AVPs, or messages exceeding [`MAX_MESSAGE`].
    /// Leaves `out` unchanged on error. Keeps forbidden flag combinations
    /// and vendor ID zero; use [`Message::check_header`] and [`check`] to
    /// validate those semantic rules.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.command > 0x00ff_ffff {
            return Err(Error::Unwritable);
        }
        let length = HEADER_LEN + list_length(&self.avps, MAX_MESSAGE - HEADER_LEN)?;
        let mut bytes = Vec::with_capacity(length);
        bytes.push(VERSION);
        bytes.extend_from_slice(&(length as u32).to_be_bytes()[1..]);
        bytes.push(self.flags());
        bytes.extend_from_slice(&self.command.to_be_bytes()[1..]);
        bytes.extend_from_slice(&self.application.to_be_bytes());
        bytes.extend_from_slice(&self.hop_by_hop.to_be_bytes());
        bytes.extend_from_slice(&self.end_to_end.to_be_bytes());
        for avp in &self.avps {
            avp.write(&mut bytes)?;
        }
        out.extend_from_slice(&bytes);
        Ok(())
    }
}

/// A framed message whose AVPs could not be read.
///
/// [`codec::Frames<Message>`](fictionet::stdlib::codec::Frames) consumes the complete message and returns this as an item,
/// so the caller can answer using the header and then read the next message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AvpFault {
    /// The command, application, flags and identifiers, with no AVPs.
    pub header: Message,
    /// The AVP error that caused this message to be refused.
    pub error: Error,
}

impl core::fmt::Display for AvpFault {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "Diameter command {} has an AVP that cannot be read",
            self.header.command
        )
    }
}

impl core::error::Error for AvpFault {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        Some(&self.error)
    }
}

fictionet::prefixed! {
    /// Reads Diameter messages without retaining input.
    ///
    /// Use with [`fictionet::stdlib::codec::Stream`] for bounded buffering. The first four
    /// bytes suffice to refuse a message above [`limit`](fictionet::stdlib::codec::Frames::limit). Partial
    /// messages return [`fictionet::stdlib::codec::Step::Need`], including at EOF. The driver reports
    /// truncation and reports header errors once. Only a [`FrameError`] ends
    /// the stream. AVP errors
    /// yield [`AvpFault`] items with the header and no AVPs, then decoding
    /// continues at the next message. Use that header to construct an answer.
    ///
    /// ```
    /// use fictionet::stdlib::codec::{Frames, Stream, Wire, finish, pump};
    /// use fictionet::stdlib::protocols::diameter::{command, Message};
    /// let message = Message::request(command::DEVICE_WATCHDOG, 0, 7, 9);
    /// let bytes = Wire::to_bytes(&message)?;
    /// let mut stream = Stream::new(Frames::<Message>::new());
    /// let mut messages = Vec::new();
    /// for chunk in bytes.chunks(3) {
    ///     pump(&mut stream, chunk, |item| messages.push(item))?;
    /// }
    /// finish(&mut stream, |item| messages.push(item))?;
    /// assert_eq!(messages, vec![Ok(message)]);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    Message => (Result<Message, AvpFault>, FrameError, usize);
    name = "Diameter";
    default { DEFAULT_LIMIT }
    normalize(limit) { limit.clamp(HEADER_LEN, MAX_MESSAGE) }
    capacity(limit) { *limit }

    #[inline]
    fn parse_prefix(
        input: &[u8],
        limit: &Self::Limit,
    ) -> Result<Option<(Self::Item, usize)>, Self::Error> {
        let limit = *limit;
        let Some(used) = Message::frame_length(input, limit)? else {
            return Ok(None);
        };
        let Some(body) = input.get(HEADER_LEN..used) else {
            return Ok(None);
        };
        let Some(header) = Message::header(input) else {
            return Ok(None);
        };
        let message = match Avp::parse_list(body) {
            Ok(avps) => Ok(Message { avps, ..header }),
            Err(error) => Err(AvpFault { header, error }),
        };
        Ok(Some((message, used)))
    }
}

/// Checks the count and padded byte length before a list is copied.
fn list_length(avps: &[Avp], limit: usize) -> Result<usize, Error> {
    if avps.len() > MAX_AVPS {
        return Err(Error::Unwritable);
    }
    let mut length = 0usize;
    for avp in avps {
        let size = avp
            .header_len()
            .checked_add(avp.data.len())
            .ok_or(Error::Unwritable)?;
        let size = size.checked_add(3).ok_or(Error::Unwritable)? & !3;
        length = length
            .checked_add(size)
            .filter(|n| *n <= limit)
            .ok_or(Error::Unwritable)?;
    }
    Ok(length)
}

/// One AVP: its header's fields and its data, unread. The data's format
/// comes from a dictionary; [`Avp::value`] reads it. The header's
/// reserved flag bits are ignored on read and written as 0.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Avp {
    /// The AVP code. With no vendor ID, codes are assigned by IANA.
    pub code: u32,
    /// The vendor ID, which puts the code in that vendor's space. Its
    /// presence sets the V flag. RFC 6733 forbids vendor ID 0, which
    /// [`check`] reports.
    pub vendor: Option<u32>,
    /// The M flag: the receiver must understand this AVP, or reject the
    /// message with [`result::AVP_UNSUPPORTED`].
    pub mandatory: bool,
    /// The P flag, kept for older peers.
    pub protected: bool,
    /// The data, without padding.
    pub data: Vec<u8>,
}

impl Wire for Avp {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one AVP. Refuses invalid lengths, incomplete headers or data,
    /// values too large for one message, and trailing bytes. A final AVP
    /// may omit padding; [`Avp::parse_list`] requires it.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let (avp, used) = Self::read_prefix(bytes)?;
        if used != bytes.len() {
            return Err(Error::Trailing {
                remaining: bytes.len() - used,
            });
        }
        Ok(avp)
    }

    /// Appends one AVP and its four-byte alignment padding. Refuses data
    /// that cannot fit in one message. Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let header = self.header_len();
        if self.data.len() > MAX_MESSAGE - HEADER_LEN - header {
            return Err(Error::Unwritable);
        }
        let data = &self.data;
        let mut f = 0;
        if self.vendor.is_some() {
            f |= avp_flags::VENDOR;
        }
        if self.mandatory {
            f |= avp_flags::MANDATORY;
        }
        if self.protected {
            f |= avp_flags::PROTECTED;
        }
        let len = header + data.len();
        out.extend_from_slice(&self.code.to_be_bytes());
        out.push(f);
        out.extend_from_slice(&(len as u32).to_be_bytes()[1..]);
        if let Some(v) = self.vendor {
            out.extend_from_slice(&v.to_be_bytes());
        }
        out.extend_from_slice(data);
        out.resize(out.len() + (padded(len) - len), 0);
        Ok(())
    }
}

impl Avp {
    /// An AVP with code `code` holding `value`, with no vendor ID. The
    /// mandatory flag follows RFC 6733, section 4.5: clear for
    /// Product-Name, Firmware-Revision, Error-Message and
    /// Error-Reporting-Host, and set for every other code. Refuses values
    /// that exceed length or AVP count limits, text containing NUL, UDP
    /// Diameter URIs, and [`Address::Other`] with an IPv4 or IPv6 family.
    pub fn new(code: u32, value: &Value) -> Result<Avp, Error> {
        let mandatory = !matches!(
            code,
            avp::PRODUCT_NAME
                | avp::FIRMWARE_REVISION
                | avp::ERROR_MESSAGE
                | avp::ERROR_REPORTING_HOST
        );
        Ok(Avp {
            code,
            vendor: None,
            mandatory,
            protected: false,
            data: value.encode()?,
        })
    }

    /// The length of this AVP's header: 12 with a vendor ID, 8 without.
    fn header_len(&self) -> usize {
        if self.vendor.is_some() {
            VENDOR_AVP_HEADER_LEN
        } else {
            AVP_HEADER_LEN
        }
    }

    /// Reads the AVP at the start of `b`. It returns the AVP and how many
    /// bytes it took, padding included. An AVP that ends `b` may leave out
    /// its padding, as some peers do; [`Avp::parse_list`] does not allow
    /// that.
    fn read_prefix(b: &[u8]) -> Result<(Avp, usize), Error> {
        let code = be32(b, 0).unwrap_or(0);
        if b.len() < AVP_HEADER_LEN {
            return Err(Error::AvpLength {
                code,
                length: b.len() as u32,
            });
        }
        let f = b[4];
        let length = be24(b, 5).ok_or(Error::AvpLength {
            code,
            length: b.len() as u32,
        })?;
        let len = length as usize;
        let has_vendor = f & avp_flags::VENDOR != 0;
        let header = if has_vendor {
            VENDOR_AVP_HEADER_LEN
        } else {
            AVP_HEADER_LEN
        };
        if len < header || len > b.len() || padded(len) > MAX_MESSAGE - HEADER_LEN {
            return Err(Error::AvpLength { code, length });
        }
        let avp = Avp {
            code,
            vendor: if has_vendor {
                Some(be32(b, 8).ok_or(Error::AvpLength { code, length })?)
            } else {
                None
            },
            mandatory: f & avp_flags::MANDATORY != 0,
            protected: f & avp_flags::PROTECTED != 0,
            data: b[header..len].to_vec(),
        };
        Ok((avp, padded(len).min(b.len())))
    }

    /// Reads a list of AVPs that fills `b`: a message's body, or a
    /// grouped AVP's data. Refuses more than [`MAX_AVPS`] entries or more
    /// than [`MAX_MESSAGE`] minus [`HEADER_LEN`] bytes. Each AVP, the last included, must have its
    /// padding, since RFC 6733 (section 4.2) counts it in the list.
    pub fn parse_list(b: &[u8]) -> Result<Vec<Avp>, Error> {
        if b.len() > MAX_MESSAGE - HEADER_LEN {
            return Err(FrameError::TooBig(b.len().min(u32::MAX as usize) as u32).into());
        }
        let mut avps = Vec::new();
        let mut at = 0;
        while let Some(rest) = b.get(at..).filter(|r| !r.is_empty()) {
            if avps.len() == MAX_AVPS {
                return Err(Error::TooManyAvps);
            }
            let (avp, used) = Avp::read_prefix(rest)?;
            let len = avp.header_len() + avp.data.len();
            if used < padded(len) {
                return Err(Error::AvpLength {
                    code: avp.code,
                    length: len as u32,
                });
            }
            avps.push(avp);
            at += used;
        }
        Ok(avps)
    }

    /// Reads the data as `format`. Data of the wrong size for a
    /// fixed-size format, such as 3 bytes for an Unsigned32, is an
    /// [`Error::AvpLength`], as RFC 6733 (section 7.1.5) answers it.
    pub fn value(&self, format: Format) -> Result<Value, Error> {
        let bad = Error::Value {
            code: self.code,
            format,
        };
        let d = &self.data[..];
        let length = (self.header_len() + d.len()).min(u32::MAX as usize) as u32;
        let size = Error::AvpLength {
            code: self.code,
            length,
        };
        Ok(match format {
            Format::OctetString => Value::OctetString(d.to_vec()),
            Format::Integer32 => {
                Value::Integer32(i32::from_be_bytes(d.try_into().map_err(|_| size)?))
            }
            Format::Integer64 => {
                Value::Integer64(i64::from_be_bytes(d.try_into().map_err(|_| size)?))
            }
            Format::Unsigned32 => {
                Value::Unsigned32(u32::from_be_bytes(d.try_into().map_err(|_| size)?))
            }
            Format::Unsigned64 => {
                Value::Unsigned64(u64::from_be_bytes(d.try_into().map_err(|_| size)?))
            }
            Format::Float32 => Value::Float32(f32::from_be_bytes(d.try_into().map_err(|_| size)?)),
            Format::Float64 => Value::Float64(f64::from_be_bytes(d.try_into().map_err(|_| size)?)),
            Format::Enumerated => {
                Value::Enumerated(i32::from_be_bytes(d.try_into().map_err(|_| size)?))
            }
            Format::Time => Value::Time(u32::from_be_bytes(d.try_into().map_err(|_| size)?)),
            Format::Grouped => Value::Grouped(Avp::parse_list(d)?),
            Format::Address => Value::Address(Address::parse(d).map_err(|_| bad)?),
            Format::Utf8String => {
                // RFC 6733 allows code points from 1 up, so no NUL.
                if d.contains(&0) {
                    return Err(bad);
                }
                Value::Utf8String(core::str::from_utf8(d).map_err(|_| bad)?.to_owned())
            }
            Format::DiameterIdentity => {
                let s = std::str::from_utf8(d).map_err(|_| bad)?;
                Value::DiameterIdentity(Identity::new(s).ok_or(bad)?)
            }
            Format::DiameterUri => {
                let s = std::str::from_utf8(d).map_err(|_| bad)?;
                Value::DiameterUri(Uri::parse(s).ok_or(bad)?)
            }
        })
    }

    /// The data as an Unsigned32, if it is 4 bytes long.
    pub fn as_u32(&self) -> Option<u32> {
        Some(u32::from_be_bytes(self.data[..].try_into().ok()?))
    }

    /// The data as an Integer32 or Enumerated, if it is 4 bytes long.
    pub fn as_i32(&self) -> Option<i32> {
        Some(i32::from_be_bytes(self.data[..].try_into().ok()?))
    }

    /// The data as an Unsigned64, if it is 8 bytes long.
    pub fn as_u64(&self) -> Option<u64> {
        Some(u64::from_be_bytes(self.data[..].try_into().ok()?))
    }

    /// The data as text, if it is valid UTF-8.
    pub fn as_str(&self) -> Option<&str> {
        std::str::from_utf8(&self.data).ok()
    }
}

/// The data formats of RFC 6733, section 4.2 and 4.3. Enumerated is
/// stored as an Integer32.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Format {
    /// Any bytes.
    OctetString,
    /// A signed 32-bit integer.
    Integer32,
    /// A signed 64-bit integer.
    Integer64,
    /// An unsigned 32-bit integer.
    Unsigned32,
    /// An unsigned 64-bit integer.
    Unsigned64,
    /// An IEEE 754 single-precision number.
    Float32,
    /// An IEEE 754 double-precision number.
    Float64,
    /// A list of more AVPs.
    Grouped,
    /// An address family (2 bytes) and an address.
    Address,
    /// Seconds since 1900, as the first 4 bytes of an NTP timestamp.
    Time,
    /// UTF-8 text with no NUL character.
    Utf8String,
    /// The name of a Diameter node or realm.
    DiameterIdentity,
    /// An aaa:// or aaas:// URI naming a Diameter node.
    DiameterUri,
    /// A named value, stored as an Integer32.
    Enumerated,
}

impl Format {
    /// The format's name, as RFC 6733 spells it.
    pub fn name(self) -> &'static str {
        match self {
            Format::OctetString => "OctetString",
            Format::Integer32 => "Integer32",
            Format::Integer64 => "Integer64",
            Format::Unsigned32 => "Unsigned32",
            Format::Unsigned64 => "Unsigned64",
            Format::Float32 => "Float32",
            Format::Float64 => "Float64",
            Format::Grouped => "Grouped",
            Format::Address => "Address",
            Format::Time => "Time",
            Format::Utf8String => "UTF8String",
            Format::DiameterIdentity => "DiameterIdentity",
            Format::DiameterUri => "DiameterURI",
            Format::Enumerated => "Enumerated",
        }
    }
}

/// The format of a base protocol AVP with no vendor ID, or `None` for a
/// code RFC 6733 does not define.
pub fn base_format(code: u32) -> Option<Format> {
    use Format::*;
    Some(match code {
        avp::USER_NAME => Utf8String,
        avp::CLASS | avp::PROXY_STATE | avp::ACCT_SESSION_ID => OctetString,
        avp::SESSION_TIMEOUT
        | avp::ACCT_INTERIM_INTERVAL
        | avp::AUTH_APPLICATION_ID
        | avp::ACCT_APPLICATION_ID
        | avp::REDIRECT_MAX_CACHE_TIME
        | avp::SUPPORTED_VENDOR_ID
        | avp::VENDOR_ID
        | avp::FIRMWARE_REVISION
        | avp::RESULT_CODE
        | avp::SESSION_BINDING
        | avp::MULTI_ROUND_TIME_OUT
        | avp::AUTH_GRACE_PERIOD
        | avp::ORIGIN_STATE_ID
        | avp::AUTHORIZATION_LIFETIME
        | avp::EXPERIMENTAL_RESULT_CODE
        | avp::INBAND_SECURITY_ID
        | avp::ACCOUNTING_RECORD_NUMBER => Unsigned32,
        avp::ACCOUNTING_SUB_SESSION_ID => Unsigned64,
        avp::ACCT_MULTI_SESSION_ID | avp::SESSION_ID | avp::PRODUCT_NAME | avp::ERROR_MESSAGE => {
            Utf8String
        }
        avp::EVENT_TIMESTAMP => Time,
        avp::HOST_IP_ADDRESS => Address,
        avp::VENDOR_SPECIFIC_APPLICATION_ID
        | avp::FAILED_AVP
        | avp::PROXY_INFO
        | avp::EXPERIMENTAL_RESULT => Grouped,
        avp::REDIRECT_HOST_USAGE
        | avp::SESSION_SERVER_FAILOVER
        | avp::DISCONNECT_CAUSE
        | avp::AUTH_REQUEST_TYPE
        | avp::AUTH_SESSION_STATE
        | avp::RE_AUTH_REQUEST_TYPE
        | avp::TERMINATION_CAUSE
        | avp::ACCOUNTING_RECORD_TYPE
        | avp::ACCOUNTING_REALTIME_REQUIRED => Enumerated,
        avp::ORIGIN_HOST
        | avp::PROXY_HOST
        | avp::ROUTE_RECORD
        | avp::DESTINATION_REALM
        | avp::DESTINATION_HOST
        | avp::ERROR_REPORTING_HOST
        | avp::ORIGIN_REALM => DiameterIdentity,
        avp::REDIRECT_HOST => DiameterUri,
        _ => return None,
    })
}

/// Reads every AVP in `avps` as the format `dictionary` gives for its code
/// and vendor ID, and reads into grouped AVPs down to [`MAX_DEPTH`]
/// levels. An AVP with vendor ID 0, which RFC 6733 (section 4.1.1)
/// forbids, is a [`Error::AvpBits`]. AVPs the dictionary does not know
/// are otherwise skipped. Whether one
/// with the mandatory flag is an error is the caller's call. The data of a
/// base Failed-AVP is not read at all: it holds the AVP that failed, which
/// RFC 6733 (section 7.5) lets be malformed. For the base
/// protocol alone, pass `|code, vendor| vendor.map_or_else(|| base_format(code), |_| None)`.
pub fn check(
    avps: &[Avp],
    dictionary: impl Fn(u32, Option<u32>) -> Option<Format>,
) -> Result<(), Error> {
    check_at(avps, &dictionary, 0)
}

/// [`check`] for a list `depth` grouped AVPs down. The depth is at most
/// [`MAX_DEPTH`], which bounds the recursion.
fn check_at(
    avps: &[Avp],
    dictionary: &dyn Fn(u32, Option<u32>) -> Option<Format>,
    depth: usize,
) -> Result<(), Error> {
    for a in avps {
        if a.vendor == Some(0) {
            return Err(Error::AvpBits { code: a.code });
        }
        if a.code == avp::FAILED_AVP && a.vendor.is_none() {
            continue;
        }
        match dictionary(a.code, a.vendor) {
            None => {}
            Some(Format::Grouped) => {
                if depth >= MAX_DEPTH {
                    return Err(Error::TooDeep(a.code));
                }
                check_at(&Avp::parse_list(&a.data)?, dictionary, depth + 1)?;
            }
            Some(format) => {
                a.value(format)?;
            }
        }
    }
    Ok(())
}

/// An AVP's data, read in its format.
#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    /// A value in the [`Format::OctetString`] format.
    OctetString(Vec<u8>),
    /// A value in the [`Format::Integer32`] format.
    Integer32(i32),
    /// A value in the [`Format::Integer64`] format.
    Integer64(i64),
    /// A value in the [`Format::Unsigned32`] format.
    Unsigned32(u32),
    /// A value in the [`Format::Unsigned64`] format.
    Unsigned64(u64),
    /// A value in the [`Format::Float32`] format.
    Float32(f32),
    /// A value in the [`Format::Float64`] format.
    Float64(f64),
    /// The AVPs inside, with their data unread.
    Grouped(Vec<Avp>),
    /// A value in the [`Format::Address`] format.
    Address(Address),
    /// Seconds since 1900; see [`time_to_unix`].
    Time(u32),
    /// A value in the [`Format::Utf8String`] format.
    Utf8String(String),
    /// A value in the [`Format::DiameterIdentity`] format.
    DiameterIdentity(Identity),
    /// A value in the [`Format::DiameterUri`] format.
    DiameterUri(Uri),
    /// A value in the [`Format::Enumerated`] format.
    Enumerated(i32),
}

impl Value {
    /// The format the value is in.
    pub fn format(&self) -> Format {
        match self {
            Value::OctetString(_) => Format::OctetString,
            Value::Integer32(_) => Format::Integer32,
            Value::Integer64(_) => Format::Integer64,
            Value::Unsigned32(_) => Format::Unsigned32,
            Value::Unsigned64(_) => Format::Unsigned64,
            Value::Float32(_) => Format::Float32,
            Value::Float64(_) => Format::Float64,
            Value::Grouped(_) => Format::Grouped,
            Value::Address(_) => Format::Address,
            Value::Time(_) => Format::Time,
            Value::Utf8String(_) => Format::Utf8String,
            Value::DiameterIdentity(_) => Format::DiameterIdentity,
            Value::DiameterUri(_) => Format::DiameterUri,
            Value::Enumerated(_) => Format::Enumerated,
        }
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        let limit = MAX_MESSAGE - HEADER_LEN - AVP_HEADER_LEN;
        Ok(match self {
            Value::OctetString(b) => {
                if b.len() > limit {
                    return Err(Error::Unwritable);
                }
                b.clone()
            }
            Value::Integer32(v) | Value::Enumerated(v) => v.to_be_bytes().to_vec(),
            Value::Integer64(v) => v.to_be_bytes().to_vec(),
            Value::Unsigned32(v) | Value::Time(v) => v.to_be_bytes().to_vec(),
            Value::Unsigned64(v) => v.to_be_bytes().to_vec(),
            Value::Float32(v) => v.to_be_bytes().to_vec(),
            Value::Float64(v) => v.to_be_bytes().to_vec(),
            Value::Grouped(avps) => {
                let length = list_length(avps, limit)?;
                let mut out = Vec::with_capacity(length);
                for avp in avps {
                    avp.write(&mut out)?;
                }
                out
            }
            Value::Address(a) => a.to_bytes()?,
            Value::Utf8String(s) => {
                if s.len() > limit || s.contains('\0') {
                    return Err(Error::Unwritable);
                }
                s.as_bytes().to_vec()
            }
            Value::DiameterIdentity(id) => id.as_str().as_bytes().to_vec(),
            Value::DiameterUri(uri) => {
                if uri.udp_diameter() {
                    return Err(Error::Unwritable);
                }
                uri.to_string().into_bytes()
            }
        })
    }
}

/// An Address value: an IANA address family and the address.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Address {
    /// Family 1, with 4 bytes.
    V4(Ipv4Addr),
    /// Family 2, with 16 bytes.
    V6(Ipv6Addr),
    /// Any other family. The reader never makes one with family 1 or 2.
    /// The writer refuses `Other` with family 1 or 2.
    Other {
        /// The address family number.
        family: u16,
        /// The address bytes.
        bytes: Vec<u8>,
    },
}

impl Wire for Address {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads an address family and data. Refuses missing families, incorrect
    /// IPv4 or IPv6 lengths, and values over [`MAX_AVP_DATA`].
    fn parse(d: &[u8]) -> Result<Self, Error> {
        let bad = Error::Value {
            code: 0,
            format: Format::Address,
        };
        if d.len() > MAX_AVP_DATA {
            return Err(bad);
        }
        let (family, rest) = d.split_first_chunk::<2>().ok_or(bad)?;
        let family = u16::from_be_bytes(*family);
        Ok(match (family, rest.len()) {
            (Address::IPV4, 4) => Address::V4(Ipv4Addr::new(rest[0], rest[1], rest[2], rest[3])),
            (Address::IPV6, 16) => {
                let mut a = [0u8; 16];
                a.copy_from_slice(rest);
                Address::V6(Ipv6Addr::from(a))
            }
            (Address::IPV4 | Address::IPV6, _) => return Err(bad),
            _ => Address::Other {
                family,
                bytes: rest.to_vec(),
            },
        })
    }

    /// Appends the family and address. Refuses `Other` with family 1 or 2
    /// and values over [`MAX_AVP_DATA`]. Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        match self {
            Address::V4(a) => {
                out.extend_from_slice(&Address::IPV4.to_be_bytes());
                out.extend_from_slice(&a.octets());
            }
            Address::V6(a) => {
                out.extend_from_slice(&Address::IPV6.to_be_bytes());
                out.extend_from_slice(&a.octets());
            }
            Address::Other { family, bytes } => {
                if matches!(*family, Address::IPV4 | Address::IPV6)
                    || bytes.len() > MAX_AVP_DATA - 2
                {
                    return Err(Error::Unwritable);
                }
                out.extend_from_slice(&family.to_be_bytes());
                out.extend_from_slice(bytes);
            }
        }
        Ok(())
    }
}

impl Address {
    /// IANA's address family number for IPv4.
    pub const IPV4: u16 = 1;
    /// IANA's address family number for IPv6.
    pub const IPV6: u16 = 2;
}

/// Seconds from 1900, the NTP epoch, to 1970, the Unix epoch.
pub const NTP_TO_UNIX: i64 = 2_208_988_800;

/// The Unix time a Time value names. Time wraps in February 2036, so a
/// value with its top bit clear counts from then, as RFC 4330 describes.
/// That covers 1968 to 2104.
pub fn time_to_unix(t: u32) -> i64 {
    let since_1900 = if t & 0x8000_0000 != 0 {
        i64::from(t)
    } else {
        i64::from(t) + (1 << 32)
    };
    since_1900 - NTP_TO_UNIX
}

/// The Time value for a Unix time, or `None` outside 1968 to 2104.
pub fn time_from_unix(secs: i64) -> Option<u32> {
    let since_1900 = secs.checked_add(NTP_TO_UNIX)?;
    if (1 << 31..1 << 32).contains(&since_1900) {
        u32::try_from(since_1900).ok()
    } else if (1 << 32..(1 << 32) + (1 << 31)).contains(&since_1900) {
        u32::try_from(since_1900 - (1 << 32)).ok()
    } else {
        None
    }
}

/// A DiameterIdentity: the name of a node (an FQDN) or a realm. It holds
/// up to [`MAX_IDENTITY`] ASCII letters, digits, hyphens, dots and
/// underscores. Dots split it into labels of 1 to [`MAX_LABEL`]
/// characters, so it has no leading, trailing or double dot. Any valid
/// one can be written and read back.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Identity(String);

impl Identity {
    /// The identity `s`, if it is a valid one.
    pub fn new(s: &str) -> Option<Identity> {
        let ok = s.len() <= MAX_IDENTITY
            && s.split('.').all(|label| {
                (1..=MAX_LABEL).contains(&label.len())
                    && label
                        .bytes()
                        .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'-' | b'_'))
            });
        ok.then(|| Identity(s.to_string()))
    }

    /// The identity as text.
    pub fn as_str(&self) -> &str {
        &self.0
    }

    /// Whether two identities name the same node or realm. DNS names do
    /// not depend on ASCII case, though `==` does.
    pub fn eq_ignore_case(&self, other: &Identity) -> bool {
        self.0.eq_ignore_ascii_case(&other.0)
    }
}

impl std::fmt::Display for Identity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

/// The transport a DiameterURI names.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Transport {
    /// TCP, the default when the URI names none.
    Tcp,
    /// SCTP.
    Sctp,
    /// UDP, which RFC 6733 forbids for Diameter.
    Udp,
}

/// The AAA protocol a DiameterURI names.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AaaProtocol {
    /// Diameter, the default when the URI names none.
    Diameter,
    /// RADIUS.
    Radius,
    /// TACACS+.
    TacacsPlus,
}

/// A DiameterURI, such as `aaa://host.example.com:6666;transport=tcp`.
/// Its parts come in this order: the scheme, the FQDN, then an optional
/// port, transport and protocol. Scheme and parameter names are read
/// without regard to case and written in lower case. RFC 6733 forbids UDP
/// with Diameter, the default protocol. The reader and the AVP writer
/// refuse that pair. Display still prints `transport=udp` for it, producing
/// text that [`Uri::parse`] refuses.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Uri {
    /// The `aaas` scheme: the connection uses TLS or DTLS.
    pub secure: bool,
    /// The node's name.
    pub fqdn: Identity,
    /// The port, if given. See [`Uri::port_or_default`].
    pub port: Option<u16>,
    /// The `transport` parameter, if given.
    pub transport: Option<Transport>,
    /// The `protocol` parameter, if given.
    pub protocol: Option<AaaProtocol>,
}

impl Uri {
    /// Reads a DiameterURI, or `None` if `s` is not one.
    pub fn parse(s: &str) -> Option<Uri> {
        let (secure, rest) = if let Some(r) = strip_prefix_ci(s, "aaas://") {
            (true, r)
        } else {
            (false, strip_prefix_ci(s, "aaa://")?)
        };
        let end = rest.find([':', ';']).unwrap_or(rest.len());
        let fqdn = Identity::new(&rest[..end])?;
        let mut rest = &rest[end..];
        let mut port = None;
        if let Some(r) = rest.strip_prefix(':') {
            let e = r.find(';').unwrap_or(r.len());
            let digits = &r[..e];
            if digits.is_empty() || !digits.bytes().all(|c| c.is_ascii_digit()) {
                return None;
            }
            port = Some(digits.parse::<u16>().ok()?);
            rest = &r[e..];
        }
        let mut transport = None;
        if let Some(r) = strip_prefix_ci(rest, ";transport=") {
            let e = r.find(';').unwrap_or(r.len());
            let t = &r[..e];
            transport = Some(if t.eq_ignore_ascii_case("tcp") {
                Transport::Tcp
            } else if t.eq_ignore_ascii_case("sctp") {
                Transport::Sctp
            } else if t.eq_ignore_ascii_case("udp") {
                Transport::Udp
            } else {
                return None;
            });
            rest = &r[e..];
        }
        let mut protocol = None;
        if let Some(r) = strip_prefix_ci(rest, ";protocol=") {
            protocol = Some(if r.eq_ignore_ascii_case("diameter") {
                AaaProtocol::Diameter
            } else if r.eq_ignore_ascii_case("radius") {
                AaaProtocol::Radius
            } else if r.eq_ignore_ascii_case("tacacs+") {
                AaaProtocol::TacacsPlus
            } else {
                return None;
            });
            rest = "";
        }
        let uri = Uri {
            secure,
            fqdn,
            port,
            transport,
            protocol,
        };
        (rest.is_empty() && !uri.udp_diameter()).then_some(uri)
    }

    /// Whether the URI names UDP for Diameter, given or by default, which
    /// RFC 6733 (section 4.3.1) forbids.
    fn udp_diameter(&self) -> bool {
        self.transport == Some(Transport::Udp)
            && matches!(self.protocol, None | Some(AaaProtocol::Diameter))
    }

    /// The port, or the default when none is given: [`PORT`], or
    /// [`TLS_PORT`] for `aaas`.
    pub fn port_or_default(&self) -> u16 {
        self.port
            .unwrap_or(if self.secure { TLS_PORT } else { PORT })
    }
}

impl std::fmt::Display for Uri {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{}://{}",
            if self.secure { "aaas" } else { "aaa" },
            self.fqdn
        )?;
        if let Some(p) = self.port {
            write!(f, ":{p}")?;
        }
        if let Some(t) = self.transport {
            let t = match t {
                Transport::Tcp => "tcp",
                Transport::Sctp => "sctp",
                Transport::Udp => "udp",
            };
            write!(f, ";transport={t}")?;
        }
        if let Some(p) = self.protocol {
            let p = match p {
                AaaProtocol::Diameter => "diameter",
                AaaProtocol::Radius => "radius",
                AaaProtocol::TacacsPlus => "tacacs+",
            };
            write!(f, ";protocol={p}")?;
        }
        Ok(())
    }
}

/// `s` without `prefix`, matched without regard to ASCII case.
fn strip_prefix_ci<'a>(s: &'a str, prefix: &str) -> Option<&'a str> {
    let head = s.get(..prefix.len())?;
    if head.eq_ignore_ascii_case(prefix) {
        s.get(prefix.len()..)
    } else {
        None
    }
}

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::*;
    use fictionet::stdlib::codec::{Frames, Stream};
    use fictionet::stdlib::test_support::{assert_write, chunks, decode_all, decode_chunks};

    /// AVP formats checked by the wire tests.
    pub const FORMATS: [Format; 14] = [
        Format::OctetString,
        Format::Integer32,
        Format::Integer64,
        Format::Unsigned32,
        Format::Unsigned64,
        Format::Float32,
        Format::Float64,
        Format::Grouped,
        Format::Address,
        Format::Time,
        Format::Utf8String,
        Format::DiameterIdentity,
        Format::DiameterUri,
        Format::Enumerated,
    ];

    /// Exercises framing, semantic checks, and every named wire unit.
    pub fn check_bytes(data: &[u8]) {
        for frames in [
            Frames::<Message>::new(),
            Frames::<Message>::with_limit(0),
            Frames::<Message>::with_limit(64),
        ] {
            let alloc = 2 * frames.capacity();
            assert_eq!(
                decode_chunks(
                    &mut Stream::new(frames),
                    chunks(data, &[1, 7, 64]),
                    |s| assert!(s.allocated() <= alloc)
                ),
                decode_all(|| frames, data)
            );
        }
        if let Ok(value) = Message::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = Avp::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = Address::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(address) = Address::parse(data) {
            assert_eq!(address.to_bytes().unwrap(), data);
        }
        let (items, _) = decode_all(Frames::<Message>::new, data);
        for malformed in items.iter().filter_map(|item| item.as_ref().err()) {
            assert!(malformed.header.avps.is_empty());
        }
        for message in items.into_iter().flatten() {
            let bytes = assert_write(&message).unwrap();
            assert_eq!(Message::parse(&bytes).as_ref(), Ok(&message));
            let _ = check(&message.avps, |code, vendor| {
                if vendor.is_none() {
                    base_format(code)
                } else {
                    None
                }
            });
            // Every AVP read as grouped goes down to the depth limit.
            let _ = check(&message.avps, |_, _| Some(Format::Grouped));
            let reply = message.answer();
            let _ = assert_write(&reply);
            assert_eq!(Message::parse(&reply.to_bytes().unwrap()).unwrap(), reply);
            // Each AVP in every format: a value read writes bytes that read
            // back to the same bytes. Only URIs (case) and grouped AVPs
            // (reserved bits, padding bytes) may first come out as other bytes.
            for avp in &message.avps {
                for format in FORMATS {
                    if let Ok(value) = avp.value(format) {
                        let rebuilt = Avp::new(avp.code, &value).unwrap();
                        if !matches!(format, Format::Grouped | Format::DiameterUri) {
                            assert_eq!(rebuilt.data, avp.data);
                        }
                        let reread = rebuilt.value(format).unwrap();
                        assert_eq!(Avp::new(avp.code, &reread).unwrap().data, rebuilt.data);
                    }
                }
            }
        }
        if let Ok(list) = Avp::parse_list(data) {
            let grouped = Avp::new(1, &Value::Grouped(list.clone()));
            if data.len() <= MAX_AVP_DATA {
                assert_eq!(
                    Avp::parse_list(&grouped.as_ref().unwrap().data),
                    Ok(list.clone())
                );
            }
            if let Ok(avp) = grouped {
                assert_eq!(avp.value(Format::Grouped), Ok(Value::Grouped(list)));
            }
        }
        if let Ok(text) = std::str::from_utf8(data) {
            check_text(text);
        }
    }

    /// Checks identity and URI text round trips.
    pub fn check_text(text: &str) {
        if let Some(uri) = Uri::parse(text) {
            assert_eq!(Uri::parse(&uri.to_string()), Some(uri));
        }
        if let Some(identity) = Identity::new(text) {
            assert_eq!(identity.as_str(), text);
            assert_eq!(Identity::new(identity.as_str()), Some(identity));
        }
    }
}

