//! The PROXY protocol: reading and writing the header a proxy puts in
//! front of a TCP connection, with no I/O.
//!
//! `Header` implements `Wire`, and `Headers` decodes one initial header before
//! handing off the remaining bytes. This module supplies no proxy session,
//! server layer, forwarding loop, or TLS termination.
//!
//! A load balancer or TLS terminator that passes a connection on loses the
//! client's address: the server sees the proxy's. The PROXY protocol fixes
//! that. Before any of the client's bytes, the proxy sends one header that
//! names the original source and destination. Version 1 is a line of text,
//! such as `PROXY TCP4 192.0.2.1 198.51.100.2 56324 443\r\n`. Version 2 is
//! binary: a 16-byte header, an address block, and TLVs (type, length,
//! value) that carry extras such as the TLS server name, the ALPN protocol
//! and details of the client's certificate. This module follows the HAProxy
//! "PROXY protocol" specification, versions 1 and 2.
//!
//! A server behind a proxy pushes the first connection bytes into
//! [`Stream<Headers>`](fictionet::stdlib::codec::Stream). It reads one [`Header`] result,
//! then hands the unread suffix to the next protocol with `swap` or
//! `into_parts`. A proxy appends its header with [`Wire::write`] before
//! sending the client's bytes.
//!
//! Every reader checks lengths and ranges, because the agent can send any
//! bytes it likes. A version 2 header with a CRC32C TLV is checked against
//! its checksum. The specification says a receiver accepts a version 2
//! LOCAL header and discards its address block, so a LOCAL header whose
//! family, addresses or TLVs cannot be read gives no addresses and no TLVs
//! instead of an error. A CRC32C TLV that the reader can find in a LOCAL
//! header is still checked, even when a later TLV cannot be read.
//!
//! ```
//! use fictionet::stdlib::codec::{Stream, Wire};
//! use fictionet::stdlib::protocols::proxy_protocol::{Addresses, Command, Headers, Header, Tlv, Transport, V2};
//! use std::net::Ipv4Addr;
//!
//! // A version 1 header that arrives in two reads, with the client's
//! // request right behind it.
//! let mut decoder = Stream::new(Headers::new());
//! assert_eq!(decoder.push(b"PROXY TCP4 192.0.2.1 "), 21);
//! assert_eq!(decoder.next(), None);
//! let tail = b"198.51.100.2 56324 443\r\nGET / HTTP/1.1\r\n";
//! assert_eq!(decoder.push(tail), tail.len());
//! let header = decoder.next().unwrap().unwrap().unwrap();
//! let (source, destination) = header.addresses().unwrap();
//! assert_eq!(source.to_string(), "192.0.2.1:56324");
//! assert_eq!(destination.port(), 443);
//! assert_eq!(decoder.unread(), b"GET / HTTP/1.1\r\n");
//!
//! // A version 2 header, as a TLS terminator would send it, reads back the same.
//! let header = Header::V2(V2 {
//!     command: Command::Proxy,
//!     addresses: Addresses::Inet {
//!         transport: Transport::Stream,
//!         src: Ipv4Addr::new(192, 0, 2, 1),
//!         dst: Ipv4Addr::new(198, 51, 100, 2),
//!         src_port: 56324,
//!         dst_port: 443,
//!     },
//!     tlvs: vec![Tlv::Authority(b"example.com".to_vec())],
//! });
//! let bytes = header.to_bytes().unwrap();
//! assert_eq!(Header::parse(&bytes), Ok(header));
//! ```

use fictionet::stdlib::codec::be16;
use fictionet::stdlib::codec::crc32c::{checksum as crc32c, update as crc32c_update};
use std::net::{Ipv4Addr, Ipv6Addr, SocketAddr};

use fictionet::stdlib::codec::{self, Decode, Wire};

/// Why the next PROXY header cannot be framed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrameError {
    /// A signature or fixed header is invalid, or a v1 line exceeds [`V1_MAX_LEN`].
    Protocol(Error),
    /// The declared header exceeds the configured whole-header limit.
    TooLong,
}

impl core::fmt::Display for FrameError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Protocol(_) => f.write_str("malformed PROXY header"),
            Self::TooLong => f.write_str("PROXY header exceeds its limit"),
        }
    }
}
impl core::error::Error for FrameError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Protocol(e) => Some(e),
            Self::TooLong => None,
        }
    }
}

impl Wire for Header {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one header. Refuses incomplete or trailing bytes,
    /// malformed headers and checksums changed by canonical re-encoding.
    /// LOCAL ignores an unreadable address block, but still checks any
    /// checksum TLV it can find, even before a later malformed TLV.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let (header, used) = Self::parse_prefix(bytes)?.ok_or(Error::Truncated)?;
        if used != bytes.len() {
            return Err(Error::Trailing);
        }
        Ok(header)
    }

    /// Appends at most [`MAX_HEADER_LEN`] bytes. Refuses oversized fields,
    /// duplicate or incorrect checksums, variant changes and UNKNOWN text
    /// with a newline or without its leading space. Leaves `out` unchanged
    /// on error. Checksums must already match the canonical header.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let mut bytes = Vec::new();
        match self {
            Header::V1(h) => h.write(&mut bytes)?,
            Header::V2(h) => h.write(&mut bytes)?,
        }
        out.extend_from_slice(&bytes);
        Ok(())
    }
}

/// Reads one PROXY header, then returns [`codec::Step::End`].
///
/// Use with [`codec::Stream`]. Items are `Result<Header, Error>`: a bad
/// complete line or v2 body is one refused item, followed by `End`.
/// Bad signatures, fixed headers and limits are terminal errors.
/// A v1 line without a newline within [`V1_MAX_LEN`] fails with
/// [`Error::V1TooLong`]; a smaller configured limit gives [`FrameError::TooLong`].
/// In particular, [`Error::NotProxy`] is a terminal `Protocol` error with
/// no consumption. Use [`codec::Stream::swap`] or
/// [`codec::Stream::into_parts`] to give every unread byte to the plain
/// protocol. After a header item, only its bytes have been consumed.
/// After `End`, [`codec::Stream::push`] takes and drops further input.
/// Give any unaccepted input to the next decoder along with the unread
/// suffix. Partial headers return `Need`, including at EOF.
#[derive(Clone, Debug)]
pub struct Headers {
    limit: usize,
    scanned: usize,
    done: bool,
}

impl Headers {
    /// Accepts headers up to [`MAX_HEADER_LEN`] bytes.
    pub fn new() -> Self {
        Self::with_limit(MAX_HEADER_LEN)
    }

    /// Sets the whole-header limit, clamped to [`V2_HEADER_LEN`] through
    /// [`MAX_HEADER_LEN`]. A v2 length is checked before its body arrives.
    pub fn with_limit(limit: usize) -> Self {
        Self {
            limit: limit.clamp(V2_HEADER_LEN, MAX_HEADER_LEN),
            scanned: 0,
            done: false,
        }
    }

    /// The largest accepted header, including its fixed part.
    pub fn limit(&self) -> usize {
        self.limit
    }
}

impl Default for Headers {
    fn default() -> Self {
        Self::new()
    }
}

impl Decode for Headers {
    type Item = Result<Header, Error>;
    type Error = FrameError;
    const NAME: &'static str = "PROXY protocol";

    fn capacity(&self) -> usize {
        self.limit
    }

    fn decode(&mut self, input: &[u8], _: bool) -> Result<codec::Step<Self::Item>, FrameError> {
        if self.done {
            return Ok(codec::Step::End);
        }
        let used = match detect(input) {
            Detection::NeedMore => return Ok(codec::Step::Need),
            Detection::NotProxy => return Err(FrameError::Protocol(Error::NotProxy)),
            Detection::V1 => {
                let cap = self.limit.min(V1_MAX_LEN);
                let end = input.len().min(cap);
                let window = input.get(self.scanned..end).unwrap_or_default();
                match window.iter().position(|&b| b == b'\n') {
                    Some(n) => self
                        .scanned
                        .checked_add(n)
                        .and_then(|n| n.checked_add(1))
                        .ok_or(FrameError::TooLong)?,
                    None => {
                        self.scanned = end;
                        return if end == V1_MAX_LEN {
                            Err(FrameError::Protocol(Error::V1TooLong))
                        } else if end == cap {
                            Err(FrameError::TooLong)
                        } else {
                            Ok(codec::Step::Need)
                        };
                    }
                }
            }
            Detection::V2 => {
                // Validate just the fixed prefix even when a whole body is
                // available, so header faults always have the same priority.
                let fixed = input
                    .get(..input.len().min(V2_HEADER_LEN))
                    .unwrap_or_default();
                Header::parse_prefix(fixed).map_err(FrameError::Protocol)?;
                let Some(&[hi, lo]) = input.get(14..16) else {
                    return Ok(codec::Step::Need);
                };
                let used = V2_HEADER_LEN
                    .checked_add(usize::from(u16::from_be_bytes([hi, lo])))
                    .ok_or(FrameError::TooLong)?;
                if used > self.limit {
                    return Err(FrameError::TooLong);
                }
                used
            }
        };
        let Some(bytes) = input.get(..used) else {
            return Ok(codec::Step::Need);
        };
        let item =
            Header::parse_prefix(bytes).and_then(|m| m.map(|(h, _)| h).ok_or(Error::V1Syntax));
        self.done = true;
        Ok(codec::Step::Item(item, used))
    }
}

/// What every version 1 header starts with.
pub const V1_PREFIX: &[u8; 6] = b"PROXY ";
/// The longest version 1 header, counting the CR and LF at its end.
pub const V1_MAX_LEN: usize = 107;
/// The longest text a version 1 `UNKNOWN` header can carry after the word
/// `UNKNOWN` and still fit in [`V1_MAX_LEN`].
pub const V1_MAX_UNKNOWN_REST: usize = V1_MAX_LEN - b"PROXY UNKNOWN\r\n".len();
/// The 12 bytes every version 2 header starts with.
pub const V2_SIGNATURE: [u8; 12] = [
    0x0d, 0x0a, 0x0d, 0x0a, 0x00, 0x0d, 0x0a, 0x51, 0x55, 0x49, 0x54, 0x0a,
];
/// The length of the fixed part of a version 2 header: the signature, the
/// version and command, the family and transport, and the length.
pub const V2_HEADER_LEN: usize = 16;
/// The most bytes a version 2 header may carry after its fixed part: the
/// address block and the TLVs. The length field is 16 bits.
pub const V2_MAX_BODY: usize = 0xffff;
/// The longest version 2 header.
pub const V2_MAX_LEN: usize = V2_HEADER_LEN + V2_MAX_BODY;
/// The longest header of either version. [`Headers`] never needs more input.
pub const MAX_HEADER_LEN: usize = V2_MAX_LEN;
/// The length of an IPv4 address block: two addresses and two ports.
pub const INET_BLOCK_LEN: usize = 12;
/// The length of an IPv6 address block: two addresses and two ports.
pub const INET6_BLOCK_LEN: usize = 36;
/// The length of one Unix socket address in a version 2 header.
pub const UNIX_ADDR_LEN: usize = 108;
/// The length of a Unix address block: two socket addresses.
pub const UNIX_BLOCK_LEN: usize = 2 * UNIX_ADDR_LEN;
/// The longest value a `UNIQUE_ID` TLV may hold.
pub const MAX_UNIQUE_ID: usize = 128;
/// The length of the fixed part of an `SSL` TLV's value: the client flags
/// and the verify result.
pub const SSL_FIXED_LEN: usize = 5;
/// The longest value any TLV can hold inside a header: the whole body less
/// the TLV's own type and length. [`Tlv::from_raw`] and [`Ssl::parse`]
/// refuse longer values.
pub const MAX_TLV_VALUE: usize = V2_MAX_BODY - 3;

/// The TLV types this module names. Others are kept as [`Tlv::Other`].
pub mod tlv_type {
    #![allow(missing_docs)]
    pub const ALPN: u8 = 0x01;
    pub const AUTHORITY: u8 = 0x02;
    pub const CRC32C: u8 = 0x03;
    pub const NOOP: u8 = 0x04;
    pub const UNIQUE_ID: u8 = 0x05;
    pub const SSL: u8 = 0x20;
    pub const NETNS: u8 = 0x30;
    // Sub-TLVs, found only inside an `SSL` TLV.
    pub const SSL_VERSION: u8 = 0x21;
    pub const SSL_CN: u8 = 0x22;
    pub const SSL_CIPHER: u8 = 0x23;
    pub const SSL_SIG_ALG: u8 = 0x24;
    pub const SSL_KEY_ALG: u8 = 0x25;
}

/// The bits of an `SSL` TLV's client field.
pub mod client {
    /// The client connected over SSL or TLS.
    pub const SSL: u8 = 0x01;
    /// The client sent a certificate on this connection.
    pub const CERT_CONN: u8 = 0x02;
    /// The client sent a certificate at least once in this TLS session.
    pub const CERT_SESS: u8 = 0x04;
}

/// A PROXY protocol header of either version.
#[derive(Clone, Debug, PartialEq, Eq)]
// A connection has one header, so the size of the v2 variant (its Unix
// paths) costs nothing worth boxing it for.
#[allow(clippy::large_enum_variant)]
pub enum Header {
    /// A version 1 text header.
    V1(V1),
    /// A version 2 binary header.
    V2(V2),
}

/// A version 1 header: one line of text.
#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(missing_docs)] // each variant's doc names its fields
pub enum V1 {
    /// `PROXY TCP4`: a TCP connection over IPv4, from `src:src_port` to
    /// `dst:dst_port`.
    Tcp4 {
        src: Ipv4Addr,
        dst: Ipv4Addr,
        src_port: u16,
        dst_port: u16,
    },
    /// `PROXY TCP6`: a TCP connection over IPv6.
    Tcp6 {
        src: Ipv6Addr,
        dst: Ipv6Addr,
        src_port: u16,
        dst_port: u16,
    },
    /// `PROXY UNKNOWN`: the proxy does not say where the connection came
    /// from. The bytes are whatever followed the word `UNKNOWN` on the line,
    /// before the CR and LF. They are empty or start with a space. A
    /// receiver ignores them.
    Unknown(Vec<u8>),
}

/// A version 2 header.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct V2 {
    /// Whether the connection is proxied or made by the proxy itself.
    pub command: Command,
    /// The address family, the transport and the addresses.
    pub addresses: Addresses,
    /// The TLVs after the address block, in order.
    pub tlvs: Vec<Tlv>,
}

/// A version 2 command.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Command {
    /// The proxy made the connection itself, such as for a health check.
    /// The receiver uses the connection's real endpoints.
    Local,
    /// The connection is relayed for a client. The receiver uses the
    /// addresses in the header.
    Proxy,
}

/// A version 2 transport.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Transport {
    /// A stream: TCP, or a Unix stream socket.
    Stream,
    /// Datagrams: UDP, or a Unix datagram socket.
    Dgram,
}

/// A version 2 address block, with the family and transport it belongs to.
/// Only these combinations are allowed by the specification.
#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(missing_docs)] // each variant's doc names its fields
pub enum Addresses {
    /// No addresses: the family and transport are both unspecified.
    Unspec,
    /// IPv4 source and destination, with ports.
    Inet {
        transport: Transport,
        src: Ipv4Addr,
        dst: Ipv4Addr,
        src_port: u16,
        dst_port: u16,
    },
    /// IPv6 source and destination, with ports.
    Inet6 {
        transport: Transport,
        src: Ipv6Addr,
        dst: Ipv6Addr,
        src_port: u16,
        dst_port: u16,
    },
    /// Unix socket paths, each padded with zero bytes to
    /// [`UNIX_ADDR_LEN`]. [`unix_path`] cuts the padding off. Writers take
    /// all [`UNIX_ADDR_LEN`] bytes as given, padding included.
    Unix {
        transport: Transport,
        src: [u8; UNIX_ADDR_LEN],
        dst: [u8; UNIX_ADDR_LEN],
    },
}

/// One TLV of a version 2 header.
#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(missing_docs)] // each variant's doc names its fields
pub enum Tlv {
    /// `ALPN`: the protocol the client chose with TLS ALPN, such as `h2`.
    Alpn(Vec<u8>),
    /// `AUTHORITY`: the host name the client asked for, such as the TLS
    /// server name, in UTF-8.
    Authority(Vec<u8>),
    /// `CRC32C`: a checksum of the whole header. A reader checks it. A
    /// header writer refuses a value that does not match the canonical
    /// header's checksum. Use [`V2::with_checksum`] to set it.
    Crc32c(u32),
    /// `NOOP`: padding a receiver skips.
    Noop(Vec<u8>),
    /// `UNIQUE_ID`: an opaque ID for the connection, at most
    /// [`MAX_UNIQUE_ID`] bytes.
    UniqueId(Vec<u8>),
    /// `SSL`: how the client connected over TLS.
    Ssl(Ssl),
    /// `NETNS`: the name of the network namespace the connection came in on.
    NetNs(Vec<u8>),
    /// Any other type, such as one in the custom range 0xE0 to 0xEF. The
    /// parser never makes an `Other` of a type named above. Writers refuse
    /// an `Other` that holds a type named above.
    Other { kind: u8, value: Vec<u8> },
}

/// The value of an `SSL` TLV.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ssl {
    /// The bits in [`client`]: TLS was used, and whether a client
    /// certificate was sent.
    pub client: u8,
    /// Zero if the client's certificate was verified, and otherwise not.
    pub verify: u32,
    /// The sub-TLVs, in order.
    pub tlvs: Vec<SslTlv>,
}

/// One sub-TLV inside an `SSL` TLV. Every value is text, as the proxy
/// wrote it.
#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(missing_docs)] // each variant's doc names its fields
pub enum SslTlv {
    /// `SSL_VERSION`: the TLS version, such as `TLSv1.3`.
    Version(Vec<u8>),
    /// `SSL_CN`: the common name of the client certificate's subject.
    CommonName(Vec<u8>),
    /// `SSL_CIPHER`: the cipher, such as `ECDHE-RSA-AES128-GCM-SHA256`.
    Cipher(Vec<u8>),
    /// `SSL_SIG_ALG`: the algorithm that signed the certificate the proxy
    /// itself presented to the client (the frontend's certificate, not the
    /// client's), such as `SHA256`.
    SigAlg(Vec<u8>),
    /// `SSL_KEY_ALG`: the algorithm of the key of the certificate the proxy
    /// itself presented to the client (the frontend's certificate, not the
    /// client's), such as `RSA2048`.
    KeyAlg(Vec<u8>),
    /// Any other sub-type. Writers refuse an `Other` that holds a type
    /// named above.
    Other { kind: u8, value: Vec<u8> },
}

/// Why bytes are not a PROXY protocol header. A real server closes the
/// connection, unless the error is [`Error::NotProxy`] and it also accepts
/// connections with no header.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The value cannot be written without changing it.
    Unwritable,
    /// The bytes start with neither `PROXY ` nor the version 2 signature.
    NotProxy,
    /// A version 1 line ran past [`V1_MAX_LEN`] bytes with no LF byte.
    V1TooLong,
    /// A version 1 line is not shaped right: an LF with no CR before it,
    /// an unknown protocol word, or the wrong number of fields.
    V1Syntax,
    /// A version 1 address is not an address of the line's family.
    V1Address,
    /// A version 1 port is not a number from 0 to 65535 written without
    /// leading zeros.
    V1Port,
    /// The version 2 version field (the high 4 bits of byte 13) was not 2.
    Version(u8),
    /// The version 2 command (the low 4 bits of byte 13) was neither LOCAL
    /// (0) nor PROXY (1).
    Command(u8),
    /// The family and transport byte of a version 2 PROXY header was not
    /// one of the seven the specification allows. A LOCAL header ignores it.
    Family(u8),
    /// The length of a version 2 PROXY header was too short to hold the
    /// address block.
    Length(u16),
    /// A TLV or SSL sub-TLV ran past the end of what holds it.
    TlvTruncated,
    /// A TLV of this type had a value of the wrong length: a CRC32C not 4
    /// bytes, a UNIQUE_ID over [`MAX_UNIQUE_ID`], an SSL value shorter
    /// than [`SSL_FIXED_LEN`], or any value over [`MAX_TLV_VALUE`]. A LOCAL
    /// header gives this error only for a CRC32C TLV.
    TlvLength(u8),
    /// The CRC32C TLV did not match the header, or there was more than one.
    Checksum,
    /// The input ends inside a header.
    Truncated,
    /// Bytes follow the header.
    Trailing,
    /// The header has a different version from the requested wire type.
    WrongVersion,
}

fictionet::error_display!(Error, f, {
    Error::Unwritable => f.write_str("PROXY value cannot be written unchanged"),
    Error::NotProxy => f.write_str("not a PROXY protocol header"),
    Error::V1TooLong => write!(f, "PROXY v1 line longer than {V1_MAX_LEN} bytes"),
    Error::V1Syntax => f.write_str("malformed PROXY v1 line"),
    Error::V1Address => f.write_str("bad address in PROXY v1 line"),
    Error::V1Port => f.write_str("bad port in PROXY v1 line"),
    Error::Version(v) => write!(f, "PROXY header version {v}, not 2"),
    Error::Command(c) => write!(f, "PROXY v2 command {c}, not LOCAL or PROXY"),
    Error::Family(b) => {
        write!(f, "PROXY v2 family and transport byte {b:#04x} not allowed")
    }
    Error::Length(n) => write!(f, "PROXY v2 length {n} too short for the address block"),
    Error::TlvTruncated => f.write_str("PROXY v2 TLV runs past its end"),
    Error::TlvLength(k) => write!(
        f,
        "PROXY v2 TLV type {k:#04x} has a value of the wrong length"
    ),
    Error::Checksum => f.write_str("PROXY v2 CRC32C checksum does not match"),
    Error::Truncated => f.write_str("incomplete PROXY header"),
    Error::Trailing => f.write_str("bytes after the PROXY header"),
    Error::WrongVersion => f.write_str("PROXY header has the wrong version"),
});

/// What the start of a connection looks like, from its first bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Detection {
    /// The bytes so far could start a header of either version.
    NeedMore,
    /// The bytes start with `PROXY `.
    V1,
    /// The bytes start with the version 2 signature.
    V2,
    /// The bytes cannot start a header.
    NotProxy,
}

/// Says which version of header `b` starts with, if any, looking only at
/// the prefix. It does not check the rest of the header.
pub fn detect(b: &[u8]) -> Detection {
    if let Some(d) = match_prefix(b, V1_PREFIX, Detection::V1) {
        return d;
    }
    if let Some(d) = match_prefix(b, &V2_SIGNATURE, Detection::V2) {
        return d;
    }
    Detection::NotProxy
}

fn match_prefix(b: &[u8], prefix: &[u8], whole: Detection) -> Option<Detection> {
    let n = b.len().min(prefix.len());
    if b[..n] != prefix[..n] {
        None
    } else if n == prefix.len() {
        Some(whole)
    } else {
        Some(Detection::NeedMore)
    }
}

impl Header {
    /// Reads the header at the start of `b`. It returns `Ok(None)` if `b`
    /// holds only part of one, and otherwise the header and how many bytes
    /// of `b` it took. An error found in a part is the same error the whole
    /// header gives.
    ///
    /// Successful values are writable: v1 bounds UNKNOWN text; v2 bounds
    /// the body and nested TLVs, selects their named variants and checks CRCs.
    /// V2 preserves the wire bytes unless LOCAL normalizes to an empty header.
    fn parse_prefix(b: &[u8]) -> Result<Option<(Header, usize)>, Error> {
        match detect(b) {
            Detection::NeedMore => Ok(None),
            Detection::NotProxy => Err(Error::NotProxy),
            Detection::V1 => Ok(parse_v1(b)?.map(|(h, n)| (Header::V1(h), n))),
            Detection::V2 => Ok(parse_v2(b)?.map(|(h, n)| (Header::V2(h), n))),
        }
    }

    /// The client's address and the address it connected to, when the
    /// header gives IP addresses for a relayed connection. It is `None`
    /// for `UNKNOWN`, `LOCAL`, an unspecified family and Unix sockets, where
    /// a receiver uses the connection's real endpoints.
    pub fn addresses(&self) -> Option<(SocketAddr, SocketAddr)> {
        match self {
            Header::V1(V1::Tcp4 {
                src,
                dst,
                src_port,
                dst_port,
            }) => Some((
                SocketAddr::from((*src, *src_port)),
                SocketAddr::from((*dst, *dst_port)),
            )),
            Header::V1(V1::Tcp6 {
                src,
                dst,
                src_port,
                dst_port,
            }) => Some((
                SocketAddr::from((*src, *src_port)),
                SocketAddr::from((*dst, *dst_port)),
            )),
            Header::V1(V1::Unknown(_)) => None,
            Header::V2(h) if h.command == Command::Local => None,
            Header::V2(h) => match &h.addresses {
                Addresses::Inet {
                    src,
                    dst,
                    src_port,
                    dst_port,
                    ..
                } => Some((
                    SocketAddr::from((*src, *src_port)),
                    SocketAddr::from((*dst, *dst_port)),
                )),
                Addresses::Inet6 {
                    src,
                    dst,
                    src_port,
                    dst_port,
                    ..
                } => Some((
                    SocketAddr::from((*src, *src_port)),
                    SocketAddr::from((*dst, *dst_port)),
                )),
                Addresses::Unspec | Addresses::Unix { .. } => None,
            },
        }
    }
}

fn parse_v1(b: &[u8]) -> Result<Option<(V1, usize)>, Error> {
    let window = &b[..b.len().min(V1_MAX_LEN)];
    let Some(lf) = window.iter().position(|&c| c == b'\n') else {
        return if b.len() >= V1_MAX_LEN {
            Err(Error::V1TooLong)
        } else {
            Ok(None)
        };
    };
    // The prefix holds no LF, so `lf` is at least 6.
    let cr = lf.checked_sub(1).ok_or(Error::V1Syntax)?;
    if window.get(cr) != Some(&b'\r') || cr < V1_PREFIX.len() {
        return Err(Error::V1Syntax);
    }
    let line = window.get(V1_PREFIX.len()..cr).ok_or(Error::V1Syntax)?;
    let used = lf + 1;
    if let Some(rest) = line.strip_prefix(b"UNKNOWN") {
        // The word ends at the CR or at a space.
        if rest.first().is_some_and(|&c| c != b' ') {
            return Err(Error::V1Syntax);
        }
        return Ok(Some((V1::Unknown(rest.to_vec()), used)));
    }
    let mut fields = line.split(|&c| c == b' ');
    let (Some(proto), Some(src), Some(dst), Some(sport), Some(dport), None) = (
        fields.next(),
        fields.next(),
        fields.next(),
        fields.next(),
        fields.next(),
        fields.next(),
    ) else {
        return Err(Error::V1Syntax);
    };
    let header = match proto {
        b"TCP4" => {
            let (src, dst) = (v1_addr::<Ipv4Addr>(src)?, v1_addr::<Ipv4Addr>(dst)?);
            V1::Tcp4 {
                src,
                dst,
                src_port: v1_port(sport)?,
                dst_port: v1_port(dport)?,
            }
        }
        b"TCP6" => {
            let (src, dst) = (v1_addr::<Ipv6Addr>(src)?, v1_addr::<Ipv6Addr>(dst)?);
            V1::Tcp6 {
                src,
                dst,
                src_port: v1_port(sport)?,
                dst_port: v1_port(dport)?,
            }
        }
        _ => return Err(Error::V1Syntax),
    };
    Ok(Some((header, used)))
}

fn v1_addr<A: std::str::FromStr>(field: &[u8]) -> Result<A, Error> {
    std::str::from_utf8(field)
        .ok()
        .and_then(|s| s.parse().ok())
        .ok_or(Error::V1Address)
}

fn v1_port(field: &[u8]) -> Result<u16, Error> {
    let ok = !field.is_empty()
        && field.len() <= 5
        && field.iter().all(u8::is_ascii_digit)
        && (field[0] != b'0' || field.len() == 1);
    if !ok {
        return Err(Error::V1Port);
    }
    let mut n: u32 = 0;
    for &d in field {
        n = n * 10 + u32::from(d - b'0');
    }
    u16::try_from(n).map_err(|_| Error::V1Port)
}

/// Two socket addresses as IP addresses of one family. If they differ, the
/// IPv4 one becomes an IPv4-mapped IPv6 address.
enum SamePair {
    V4(Ipv4Addr, Ipv4Addr),
    V6(Ipv6Addr, Ipv6Addr),
}

fn same_family(src: SocketAddr, dst: SocketAddr) -> SamePair {
    let v6 = |a: SocketAddr| match a {
        SocketAddr::V4(a) => a.ip().to_ipv6_mapped(),
        SocketAddr::V6(a) => *a.ip(),
    };
    match (src, dst) {
        (SocketAddr::V4(s), SocketAddr::V4(d)) => SamePair::V4(*s.ip(), *d.ip()),
        _ => SamePair::V6(v6(src), v6(dst)),
    }
}

impl Wire for V1 {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one V1 header. Refuses the other version, malformed
    /// addresses or ports, lines longer than `V1_MAX_LEN`, incomplete input
    /// and trailing bytes.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        match Header::parse(bytes)? {
            Header::V1(value) => Ok(value),
            _ => Err(Error::WrongVersion),
        }
    }

    /// Appends one CRLF-terminated line. Refuses UNKNOWN text longer than
    /// `V1_MAX_UNKNOWN_REST`, containing LF or missing its leading space.
    /// Leaves the destination unchanged on error.
    fn write(&self, dest: &mut Vec<u8>) -> Result<(), Error> {
        let mut out = V1_PREFIX.to_vec();
        match self {
            V1::Tcp4 {
                src,
                dst,
                src_port,
                dst_port,
            } => {
                out.extend_from_slice(format!("TCP4 {src} {dst} {src_port} {dst_port}").as_bytes());
            }
            V1::Tcp6 {
                src,
                dst,
                src_port,
                dst_port,
            } => {
                out.extend_from_slice(format!("TCP6 {src} {dst} {src_port} {dst_port}").as_bytes());
            }
            V1::Unknown(rest) => {
                if rest.len() > V1_MAX_UNKNOWN_REST
                    || rest.contains(&b'\n')
                    || (!rest.is_empty() && rest.first() != Some(&b' '))
                {
                    return Err(Error::Unwritable);
                }
                out.extend_from_slice(b"UNKNOWN");
                out.extend_from_slice(rest);
            }
        }
        out.extend_from_slice(b"\r\n");
        dest.extend_from_slice(&out);
        Ok(())
    }
}
impl V1 {
    /// A `TCP4` or `TCP6` line for a connection from `src` to `dst`, as a
    /// proxy writes it. If one address is IPv4 and the other IPv6, both
    /// are written as IPv6, the IPv4 one as an IPv4-mapped address. IPv6
    /// scope IDs and flow labels are not carried.
    pub fn from_addrs(src: SocketAddr, dst: SocketAddr) -> V1 {
        let (src_port, dst_port) = (src.port(), dst.port());
        match same_family(src, dst) {
            SamePair::V4(src, dst) => V1::Tcp4 {
                src,
                dst,
                src_port,
                dst_port,
            },
            SamePair::V6(src, dst) => V1::Tcp6 {
                src,
                dst,
                src_port,
                dst_port,
            },
        }
    }
}

impl Addresses {
    /// An `Inet` or `Inet6` block for a connection from `src` to `dst` over
    /// `transport`. If one address is IPv4 and the other IPv6, both are
    /// written as IPv6, the IPv4 one as an IPv4-mapped address. IPv6 scope
    /// IDs and flow labels are not carried.
    pub fn from_addrs(transport: Transport, src: SocketAddr, dst: SocketAddr) -> Addresses {
        let (src_port, dst_port) = (src.port(), dst.port());
        match same_family(src, dst) {
            SamePair::V4(src, dst) => Addresses::Inet {
                transport,
                src,
                dst,
                src_port,
                dst_port,
            },
            SamePair::V6(src, dst) => Addresses::Inet6 {
                transport,
                src,
                dst,
                src_port,
                dst_port,
            },
        }
    }
}

/// The address block length and transport for a family and transport
/// byte, or `None` if the specification does not allow the byte.
fn family(fam: u8) -> Option<(usize, Transport)> {
    Some(match fam {
        0x00 => (0, Transport::Stream),
        0x11 => (INET_BLOCK_LEN, Transport::Stream),
        0x12 => (INET_BLOCK_LEN, Transport::Dgram),
        0x21 => (INET6_BLOCK_LEN, Transport::Stream),
        0x22 => (INET6_BLOCK_LEN, Transport::Dgram),
        0x31 => (UNIX_BLOCK_LEN, Transport::Stream),
        0x32 => (UNIX_BLOCK_LEN, Transport::Dgram),
        _ => return None,
    })
}

fn parse_v2(b: &[u8]) -> Result<Option<(V2, usize)>, Error> {
    let Some(&ver_cmd) = b.get(12) else {
        return Ok(None);
    };
    if ver_cmd >> 4 != 2 {
        return Err(Error::Version(ver_cmd >> 4));
    }
    let command = match ver_cmd & 0x0f {
        0 => Command::Local,
        1 => Command::Proxy,
        c => return Err(Error::Command(c)),
    };
    let Some(&fam) = b.get(13) else {
        return Ok(None);
    };
    // A LOCAL header's block is discarded, so only PROXY fails early.
    let proxy = command == Command::Proxy;
    if proxy && family(fam).is_none() {
        return Err(Error::Family(fam));
    }
    if b.len() < V2_HEADER_LEN {
        return Ok(None);
    }
    let len = be16(b, 14).ok_or(Error::Truncated)?;
    if let (true, Some((block, _))) = (proxy, family(fam))
        && usize::from(len) < block
    {
        return Err(Error::Length(len));
    }
    let total = V2_HEADER_LEN + usize::from(len);
    if b.len() < total {
        return Ok(None);
    }
    match parse_v2_body(b, fam, total) {
        Ok((addresses, tlvs)) => Ok(Some((
            V2 {
                command,
                addresses,
                tlvs,
            },
            total,
        ))),
        // The specification says a receiver accepts a LOCAL header and
        // discards its address block, family included. A wrong checksum,
        // or a CRC32C TLV that cannot be checked, still makes the header
        // invalid.
        Err(e) if !proxy && e != Error::Checksum && e != Error::TlvLength(tlv_type::CRC32C) => {
            Ok(Some((
                V2 {
                    command,
                    addresses: Addresses::Unspec,
                    tlvs: Vec::new(),
                },
                total,
            )))
        }
        Err(e) => Err(e),
    }
}

/// Reads the address block and TLVs of the whole version 2 header
/// `b[..total]`, whose family and transport byte is `fam`.
fn parse_v2_body(b: &[u8], fam: u8, total: usize) -> Result<(Addresses, Vec<Tlv>), Error> {
    let (block, transport) = family(fam).ok_or(Error::Family(fam))?;
    let len = be16(b, 14).ok_or(Error::Truncated)?;
    if usize::from(len) < block {
        return Err(Error::Length(len));
    }
    let a = &b[V2_HEADER_LEN..V2_HEADER_LEN + block];
    let addresses = match fam >> 4 {
        1 => Addresses::Inet {
            transport,
            src: Ipv4Addr::new(a[0], a[1], a[2], a[3]),
            dst: Ipv4Addr::new(a[4], a[5], a[6], a[7]),
            src_port: be16(a, 8).ok_or(Error::Truncated)?,
            dst_port: be16(a, 10).ok_or(Error::Truncated)?,
        },
        2 => {
            let mut src = [0u8; 16];
            let mut dst = [0u8; 16];
            src.copy_from_slice(&a[..16]);
            dst.copy_from_slice(&a[16..32]);
            Addresses::Inet6 {
                transport,
                src: Ipv6Addr::from(src),
                dst: Ipv6Addr::from(dst),
                src_port: be16(a, 32).ok_or(Error::Truncated)?,
                dst_port: be16(a, 34).ok_or(Error::Truncated)?,
            }
        }
        3 => {
            let mut src = [0u8; UNIX_ADDR_LEN];
            let mut dst = [0u8; UNIX_ADDR_LEN];
            src.copy_from_slice(&a[..UNIX_ADDR_LEN]);
            dst.copy_from_slice(&a[UNIX_ADDR_LEN..]);
            Addresses::Unix {
                transport,
                src,
                dst,
            }
        }
        _ => Addresses::Unspec,
    };
    // First the framing and the checksum, so that a TLV that cannot be
    // read never hides a wrong checksum before it.
    let start = V2_HEADER_LEN + block;
    let mut crc_at = None;
    let mut framing = Ok(());
    let mut i = start;
    while i < total {
        match next_tlv(b, i, total) {
            Ok((kind, value, value_at, next)) => {
                if kind == tlv_type::CRC32C {
                    if value.len() != 4 {
                        return Err(Error::TlvLength(kind));
                    }
                    if crc_at.is_some() {
                        return Err(Error::Checksum);
                    }
                    crc_at = Some(value_at);
                }
                i = next;
            }
            Err(e) => {
                framing = Err(e);
                break;
            }
        }
    }
    if let Some(at) = crc_at {
        let expected = u32::from_be_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]]);
        let mut crc = crc32c_update(!0, &b[..at]);
        crc = crc32c_update(crc, &[0; 4]);
        crc = crc32c_update(crc, &b[at + 4..total]) ^ !0;
        if crc != expected {
            return Err(Error::Checksum);
        }
    }
    framing?;
    let mut tlvs = Vec::new();
    let mut i = start;
    while i < total {
        let (kind, value, _, next) = next_tlv(b, i, total)?;
        tlvs.push(Tlv::from_raw(kind, value)?);
        i = next;
    }
    Ok((addresses, tlvs))
}

/// Reads the TLV at `b[i..end]`: its type, its value, where the value
/// starts, and where the next TLV starts.
fn next_tlv(b: &[u8], i: usize, end: usize) -> Result<(u8, &[u8], usize, usize), Error> {
    if end.saturating_sub(i) < 3 {
        return Err(Error::TlvTruncated);
    }
    let kind = b[i];
    let value_at = i + 3;
    let next = value_at + usize::from(be16(b, i + 1).ok_or(Error::TlvTruncated)?);
    if next > end {
        return Err(Error::TlvTruncated);
    }
    Ok((kind, &b[value_at..next], value_at, next))
}

/// Checks that `value` is valid for a TLV of type `kind`, as
/// [`Tlv::from_raw`] does, without copying it.
fn check_raw(kind: u8, value: &[u8]) -> Result<(), Error> {
    let ok = match kind {
        _ if value.len() > MAX_TLV_VALUE => false,
        tlv_type::CRC32C => value.len() == 4,
        tlv_type::UNIQUE_ID => value.len() <= MAX_UNIQUE_ID,
        tlv_type::SSL => {
            check_ssl(value)?;
            true
        }
        _ => true,
    };
    if ok {
        Ok(())
    } else {
        Err(Error::TlvLength(kind))
    }
}

/// Checks an `SSL` TLV's value, as [`Ssl::parse`] does, without copying it.
fn check_ssl(value: &[u8]) -> Result<(), Error> {
    if value.len() < SSL_FIXED_LEN || value.len() > MAX_TLV_VALUE {
        return Err(Error::TlvLength(tlv_type::SSL));
    }
    let mut i = SSL_FIXED_LEN;
    while i < value.len() {
        i = next_tlv(value, i, value.len())?.3;
    }
    Ok(())
}

impl Tlv {
    /// Reads a TLV of type `kind` from its value. A value longer than
    /// [`MAX_TLV_VALUE`], which no header can hold, is refused.
    pub fn from_raw(kind: u8, value: &[u8]) -> Result<Tlv, Error> {
        check_raw(kind, value)?;
        Ok(match kind {
            tlv_type::ALPN => Tlv::Alpn(value.to_vec()),
            tlv_type::AUTHORITY => Tlv::Authority(value.to_vec()),
            tlv_type::CRC32C => match <[u8; 4]>::try_from(value) {
                Ok(v) => Tlv::Crc32c(u32::from_be_bytes(v)),
                Err(_) => return Err(Error::TlvLength(kind)),
            },
            tlv_type::NOOP => Tlv::Noop(value.to_vec()),
            tlv_type::UNIQUE_ID => Tlv::UniqueId(value.to_vec()),
            tlv_type::SSL => Tlv::Ssl(Ssl::parse(value)?),
            tlv_type::NETNS => Tlv::NetNs(value.to_vec()),
            _ => Tlv::Other {
                kind,
                value: value.to_vec(),
            },
        })
    }

    /// The TLV's type.
    pub fn kind(&self) -> u8 {
        match self {
            Tlv::Alpn(_) => tlv_type::ALPN,
            Tlv::Authority(_) => tlv_type::AUTHORITY,
            Tlv::Crc32c(_) => tlv_type::CRC32C,
            Tlv::Noop(_) => tlv_type::NOOP,
            Tlv::UniqueId(_) => tlv_type::UNIQUE_ID,
            Tlv::Ssl(_) => tlv_type::SSL,
            Tlv::NetNs(_) => tlv_type::NETNS,
            Tlv::Other { kind, .. } => *kind,
        }
    }
}

impl Wire for Ssl {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads an SSL TLV value. Refuses fewer than [`SSL_FIXED_LEN`] bytes,
    /// more than [`MAX_TLV_VALUE`] bytes and incomplete sub-TLVs.
    fn parse(value: &[u8]) -> Result<Self, Error> {
        check_ssl(value)?;
        let client = value[0];
        let verify = u32::from_be_bytes([value[1], value[2], value[3], value[4]]);
        let mut tlvs = Vec::new();
        let mut i = SSL_FIXED_LEN;
        while i < value.len() {
            let (kind, v, _, next) = next_tlv(value, i, value.len())?;
            tlvs.push(SslTlv::from_raw(kind, v)?);
            i = next;
        }
        Ok(Ssl {
            client,
            verify,
            tlvs,
        })
    }

    /// Refuses oversized sub-TLVs, named codes stored as `Other` and values
    /// exceeding [`MAX_TLV_VALUE`]. Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let len = self.wire_len()?;
        let mut bytes = Vec::with_capacity(len);
        bytes.push(self.client);
        bytes.extend_from_slice(&self.verify.to_be_bytes());
        for tlv in &self.tlvs {
            tlv.write(&mut bytes)?;
        }
        out.extend_from_slice(&bytes);
        Ok(())
    }
}
impl Ssl {
    fn wire_len(&self) -> Result<usize, Error> {
        self.tlvs.iter().try_fold(SSL_FIXED_LEN, |len, tlv| {
            len.checked_add(tlv.wire_len()?)
                .filter(|&n| n <= MAX_TLV_VALUE)
                .ok_or(Error::Unwritable)
        })
    }
}

impl Tlv {
    fn wire_len(&self) -> Result<usize, Error> {
        let n = match self {
            Self::Crc32c(_) => 4,
            Self::Ssl(ssl) => ssl.wire_len()?,
            Self::Alpn(v) | Self::Authority(v) | Self::Noop(v) | Self::NetNs(v) => v.len(),
            Self::UniqueId(v) if v.len() <= MAX_UNIQUE_ID => v.len(),
            Self::Other { kind, value } if !matches!(*kind, 1..=5 | 0x20 | 0x30) => value.len(),
            _ => return Err(Error::Unwritable),
        };
        n.checked_add(3)
            .filter(|&n| n <= V2_MAX_BODY)
            .ok_or(Error::Unwritable)
    }
}
impl SslTlv {
    fn wire_len(&self) -> Result<usize, Error> {
        if matches!(
            self,
            Self::Other {
                kind: 0x21..=0x25,
                ..
            }
        ) {
            return Err(Error::Unwritable);
        }
        self.value()
            .len()
            .checked_add(3)
            .filter(|&n| n <= MAX_TLV_VALUE - SSL_FIXED_LEN)
            .ok_or(Error::Unwritable)
    }
}

macro_rules! tlv_wire {
    ($ty:ty, $read:expr, |$value:ident, $bytes:ident| $body:block) => {
        impl Wire for $ty {
            type ParseError = Error;
            type WriteError = Error;

            /// Reads one type, length and value. Refuses oversized values,
            /// malformed lengths and trailing bytes.
            fn parse(bytes: &[u8]) -> Result<Self, Error> {
                let (kind, value, _, used) = next_tlv(bytes, 0, bytes.len())?;
                if used != bytes.len() {
                    return Err(Error::TlvTruncated);
                }
                let parsed: Self = ($read)(kind, value)?;
                parsed.wire_len()?;
                Ok(parsed)
            }

            /// Refuses oversized values and `Other` variants with named codes.
            /// Leaves `out` unchanged on error. CRC32C values are stored as supplied.
            fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
                let n = self.wire_len()?;
                let mut bytes = Vec::with_capacity(n);
                bytes.push(self.kind());
                bytes.extend_from_slice(&((n - 3) as u16).to_be_bytes());
                let $value = self;
                let $bytes = &mut bytes;
                $body
                out.extend_from_slice(&bytes);
                Ok(())
            }
        }
    };
}
tlv_wire!(Tlv, Tlv::from_raw, |value, bytes| {
    match value {
        Tlv::Crc32c(crc) => bytes.extend_from_slice(&crc.to_be_bytes()),
        Tlv::Ssl(ssl) => ssl.write(bytes)?,
        Tlv::Alpn(v)
        | Tlv::Authority(v)
        | Tlv::Noop(v)
        | Tlv::NetNs(v)
        | Tlv::UniqueId(v)
        | Tlv::Other { value: v, .. } => bytes.extend_from_slice(v),
    }
});
tlv_wire!(SslTlv, SslTlv::from_raw, |value, bytes| {
    bytes.extend_from_slice(value.value());
});

impl SslTlv {
    /// Reads a sub-TLV of type `kind` from its value. Refuses a value that
    /// cannot fit beside the SSL fields inside [`MAX_TLV_VALUE`].
    pub fn from_raw(kind: u8, value: &[u8]) -> Result<SslTlv, Error> {
        if value.len() > MAX_TLV_VALUE - SSL_FIXED_LEN - 3 {
            return Err(Error::TlvLength(kind));
        }
        let v = value.to_vec();
        Ok(match kind {
            tlv_type::SSL_VERSION => SslTlv::Version(v),
            tlv_type::SSL_CN => SslTlv::CommonName(v),
            tlv_type::SSL_CIPHER => SslTlv::Cipher(v),
            tlv_type::SSL_SIG_ALG => SslTlv::SigAlg(v),
            tlv_type::SSL_KEY_ALG => SslTlv::KeyAlg(v),
            kind => SslTlv::Other { kind, value: v },
        })
    }

    /// The sub-TLV's type.
    pub fn kind(&self) -> u8 {
        match self {
            SslTlv::Version(_) => tlv_type::SSL_VERSION,
            SslTlv::CommonName(_) => tlv_type::SSL_CN,
            SslTlv::Cipher(_) => tlv_type::SSL_CIPHER,
            SslTlv::SigAlg(_) => tlv_type::SSL_SIG_ALG,
            SslTlv::KeyAlg(_) => tlv_type::SSL_KEY_ALG,
            SslTlv::Other { kind, .. } => *kind,
        }
    }

    /// The sub-TLV's value.
    pub fn value(&self) -> &[u8] {
        match self {
            SslTlv::Version(v)
            | SslTlv::CommonName(v)
            | SslTlv::Cipher(v)
            | SslTlv::SigAlg(v)
            | SslTlv::KeyAlg(v)
            | SslTlv::Other { value: v, .. } => v,
        }
    }
}

impl Wire for V2 {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one V2 header. Refuses the other version, malformed
    /// or incomplete input, trailing bytes and noncanonical checksums.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        match Header::parse(bytes)? {
            Header::V2(value) => Ok(value),
            _ => Err(Error::WrongVersion),
        }
    }

    /// Appends one binary header. Refuses oversized fields, variant changes,
    /// and incorrect or duplicate checksums. Leaves the destination unchanged
    /// on error. Use [`V2::with_checksum`] to set the canonical checksum.
    fn write(&self, dest: &mut Vec<u8>) -> Result<(), Error> {
        let mut out = Vec::with_capacity(V2_HEADER_LEN + UNIX_BLOCK_LEN);
        out.extend_from_slice(&V2_SIGNATURE);
        out.push(match self.command {
            Command::Local => 0x20,
            Command::Proxy => 0x21,
        });
        let t = |t: &Transport| match t {
            Transport::Stream => 1,
            Transport::Dgram => 2,
        };
        out.push(match &self.addresses {
            Addresses::Unspec => 0x00,
            Addresses::Inet { transport, .. } => 0x10 | t(transport),
            Addresses::Inet6 { transport, .. } => 0x20 | t(transport),
            Addresses::Unix { transport, .. } => 0x30 | t(transport),
        });
        out.extend_from_slice(&[0, 0]);
        match &self.addresses {
            Addresses::Unspec => {}
            Addresses::Inet {
                src,
                dst,
                src_port,
                dst_port,
                ..
            } => {
                out.extend_from_slice(&src.octets());
                out.extend_from_slice(&dst.octets());
                out.extend_from_slice(&src_port.to_be_bytes());
                out.extend_from_slice(&dst_port.to_be_bytes());
            }
            Addresses::Inet6 {
                src,
                dst,
                src_port,
                dst_port,
                ..
            } => {
                out.extend_from_slice(&src.octets());
                out.extend_from_slice(&dst.octets());
                out.extend_from_slice(&src_port.to_be_bytes());
                out.extend_from_slice(&dst_port.to_be_bytes());
            }
            Addresses::Unix { src, dst, .. } => {
                out.extend_from_slice(src);
                out.extend_from_slice(dst);
            }
        }
        for tlv in &self.tlvs {
            let len = tlv.wire_len()?;
            if out.len().checked_add(len).is_none_or(|n| n > V2_MAX_LEN) {
                return Err(Error::Unwritable);
            }
            tlv.write(&mut out)?;
        }
        let len = u16::try_from(out.len().saturating_sub(V2_HEADER_LEN))
            .map_err(|_| Error::Unwritable)?;
        out[14..16].copy_from_slice(&len.to_be_bytes());
        if parse_v2(&out).ok().flatten().as_ref().map(|(h, _)| h) != Some(self) {
            return Err(Error::Unwritable);
        }
        dest.extend_from_slice(&out);
        Ok(())
    }
}
impl V2 {
    /// Appends a CRC32C TLV, or replaces the value of the existing one.
    /// The checksum covers the canonical header with its CRC32C value zeroed.
    /// Refuses duplicate checksums and any fields or total length that
    /// [`Wire::write`] refuses. All other fields and the TLV order stay as given.
    pub fn with_checksum(mut self) -> Result<V2, Error> {
        if self.tlvs.len() > V2_MAX_BODY / 3 {
            return Err(Error::Unwritable);
        }
        let mut found = None;
        for (index, tlv) in self.tlvs.iter().enumerate() {
            if matches!(tlv, Tlv::Crc32c(_)) && found.replace(index).is_some() {
                return Err(Error::Unwritable);
            }
        }
        let index = found.unwrap_or(self.tlvs.len());
        // A four-byte NOOP has the same size as CRC32C and can be written
        // before its checksum is known. Only its tag changes for calculation.
        let placeholder = Tlv::Noop(vec![0; 4]);
        if let Some(tlv) = self.tlvs.get_mut(index) {
            *tlv = placeholder;
        } else {
            self.tlvs.push(placeholder);
        }
        let mut bytes = self.to_bytes()?;
        let tail_len = self.tlvs[index..].iter().try_fold(0usize, |len, tlv| {
            len.checked_add(tlv.wire_len()?).ok_or(Error::Unwritable)
        })?;
        let at = bytes.len().checked_sub(tail_len).ok_or(Error::Unwritable)?;
        *bytes.get_mut(at).ok_or(Error::Unwritable)? = tlv_type::CRC32C;
        self.tlvs[index] = Tlv::Crc32c(crc32c(&bytes));
        Ok(self)
    }

    /// The value of the first TLV of type `kind`, if there is one whose
    /// value is plain bytes (not CRC32C or SSL).
    pub fn tlv(&self, kind: u8) -> Option<&[u8]> {
        self.tlvs
            .iter()
            .find(|t| t.kind() == kind)
            .and_then(|t| match t {
                Tlv::Alpn(v)
                | Tlv::Authority(v)
                | Tlv::Noop(v)
                | Tlv::UniqueId(v)
                | Tlv::NetNs(v) => Some(&v[..]),
                Tlv::Other { value, .. } => Some(&value[..]),
                Tlv::Crc32c(_) | Tlv::Ssl(_) => None,
            })
    }

    /// The first `SSL` TLV, if there is one.
    pub fn ssl(&self) -> Option<&Ssl> {
        self.tlvs.iter().find_map(|t| match t {
            Tlv::Ssl(s) => Some(s),
            _ => None,
        })
    }
}

/// A Unix socket path without the zero bytes that pad it: the bytes before
/// the first zero.
pub fn unix_path(addr: &[u8; UNIX_ADDR_LEN]) -> &[u8] {
    let end = addr.iter().position(|&c| c == 0).unwrap_or(UNIX_ADDR_LEN);
    &addr[..end]
}

