//! IPsec: reading and writing ESP and AH headers, with no I/O.
//!
//! A real client can send ESP or AH packets whose headers this module reads,
//! but cannot exchange protected tunnel traffic unless the world supplies
//! keys and cryptographic processing.
//!
//! `EspPacket`, `AhPacket`, and NAT traversal datagrams implement `Wire`.
//! [`Envelope::classify`] borrows NAT-T payloads without validating IKE or
//! ESP or imposing a size limit. `Plaintext` reads and writes decrypted ESP
//! payloads. There is no cryptography, security association state machine,
//! protocol stream decoder, or live tunnel transport.
//!
//! IPsec protects IP packets with keys two hosts agree on, usually through
//! IKE. It adds one of two headers. ESP (the Encapsulating Security
//! Payload, IP protocol 50) encrypts what it carries: after a 4-byte SPI,
//! which names the security association, and a 4-byte sequence number,
//! everything is ciphertext and an integrity check value (the ICV). AH
//! (the Authentication Header, IP protocol 51) only signs: it carries the
//! SPI, the sequence number and the ICV in a header of its own, and the
//! packet it protects follows in the clear. When a NAT sits between the
//! hosts, ESP rides inside UDP on port 4500, next to the IKE messages and
//! one-byte keepalives that share the port. This module follows RFC 4303
//! (ESP), RFC 4302 (AH) and RFC 3948 (UDP encapsulation of ESP).
//!
//! Nothing here reads a socket, and nothing here encrypts, decrypts or
//! checks an ICV. A world that plays a VPN gateway hands the payload of
//! each IP packet of protocol [`ESP_PROTOCOL`] or [`AH_PROTOCOL`], or of
//! each UDP datagram to port [`NAT_T_PORT`], to [`EspPacket::parse`],
//! [`AhPacket::parse`] or [`Datagram::parse`]. It finds its keys by the
//! SPI. Once world code has decrypted an ESP payload (or the algorithm is
//! NULL encryption, from RFC 2410, which leaves it as it is),
//! [`Plaintext::parse`] reads the trailer: the padding, the pad length and
//! the next header. To send, it builds the same values and writes their
//! bytes through [`Wire::write`]. For pieces of one packet, use
//! [`Stream<Collect<EspPacket>>`](fictionet::stdlib::codec::Stream),
//! `Collect<AhPacket>`, or `Collect<Datagram>`. Set the limit to [`MAX_PACKET`]
//! for IP payloads or [`MAX_DATAGRAM`] for UDP. Call `end` at that boundary.
//!
//! An SPI of zero is refused, since RFC 4303 and RFC 4302 forbid
//! it on the wire. So is an AH payload length too short for the fixed
//! fields, and a pad length longer than the plaintext. The AH reserved
//! field is kept as read, since RFC 4302 has it count in the ICV, and is
//! zero in every header a world builds with [`AhHeader::new`]. The AH
//! ICV field can end in padding after the algorithm's tag, which also
//! counts in the ICV as sent, so [`AhHeader::for_icv`] takes the
//! tag's length and zeroes only the tag.
//! Writers refuse what a reader would refuse, so bytes they return always
//! read back.
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::protocols::ipsec::{next_header, Datagram, EspPacket, Plaintext};
//!
//! // An IPv4 packet (cut short here), padded to a 4-byte boundary with
//! // the default padding: 1, 2, and so on.
//! let plain = Plaintext::padded(b"ping".to_vec(), next_header::IPV4, 4).unwrap();
//! assert_eq!(plain.to_bytes().unwrap(), [b'p', b'i', b'n', b'g', 1, 2, 2, 4]);
//!
//! // With NULL encryption and no ICV, the plaintext is the ESP payload.
//! let esp = EspPacket { spi: 0x1000, sequence: 1, payload: plain.to_bytes().unwrap() };
//! let bytes = Datagram::Esp(esp).to_bytes().unwrap();
//! assert_eq!(&bytes[..8], [0, 0, 0x10, 0, 0, 0, 0, 1]);
//!
//! // A gateway on UDP port 4500 tells ESP from IKE and keepalives.
//! match Datagram::parse(&bytes).unwrap() {
//!     Datagram::Esp(p) => {
//!         assert_eq!(p.spi, 0x1000);
//!         let back = Plaintext::parse(&p.payload).unwrap();
//!         assert_eq!(back.data, b"ping");
//!         assert_eq!(back.next_header, next_header::IPV4);
//!         assert!(back.has_default_padding());
//!     }
//!     other => panic!("not ESP: {other:?}"),
//! }
//! assert_eq!(Datagram::parse(&[0xff]), Ok(Datagram::Keepalive));
//! assert_eq!(Datagram::parse(&[0, 0, 0, 0, 1]), Ok(Datagram::Ike(vec![1])));
//! ```

use fictionet::stdlib::codec::{Wire, be32};

/// The IP protocol number that marks an ESP packet.
pub const ESP_PROTOCOL: u8 = 50;
/// The IP protocol number that marks an AH packet.
pub const AH_PROTOCOL: u8 = 51;
/// The UDP port that carries ESP through a NAT, shared with IKE.
pub const NAT_T_PORT: u16 = 4500;
/// The length of the ESP header: the SPI and the sequence number.
pub const ESP_HEADER_LEN: usize = 8;
/// The length of the ESP trailer's fixed part: the pad length and the
/// next header.
pub const ESP_TRAILER_LEN: usize = 2;
/// The shortest ESP packet: the header, and at least the trailer's two
/// bytes after it, encrypted or not.
pub const MIN_ESP_LEN: usize = ESP_HEADER_LEN + ESP_TRAILER_LEN;
/// The length of the AH header's fixed fields: next header, payload
/// length, reserved, SPI and sequence number.
pub const AH_FIXED_LEN: usize = 12;
/// The longest AH header: a payload length of 255 means 257 32-bit words.
pub const MAX_AH_LEN: usize = (255 + 2) * 4;
/// The longest ICV an AH header can hold.
pub const MAX_ICV: usize = MAX_AH_LEN - AH_FIXED_LEN;
/// The most padding bytes an ESP trailer can hold, since the pad length
/// is one byte.
pub const MAX_PADDING: usize = 255;
/// The largest block size [`Plaintext::padded`] pads to.
pub const MAX_BLOCK_SIZE: usize = 256;
/// The longest ESP or AH packet, or plaintext, this module reads or
/// writes: the most an IPv4 total length or an IPv6 payload length field
/// allows.
pub const MAX_PACKET: usize = 65535;
/// The longest UDP payload, and so the longest [`Datagram`], this module
/// reads or writes: 65535 bytes less the 8-byte UDP header. Over IPv6 a
/// datagram this long can be sent.
pub const MAX_DATAGRAM: usize = MAX_PACKET - 8;
/// The longest UDP payload that fits in one IPv4 packet: [`MAX_DATAGRAM`]
/// less the 20-byte IPv4 header. [`Datagram::fits_ipv4`] checks it.
pub const MAX_DATAGRAM_IPV4: usize = MAX_DATAGRAM - 20;
/// The one byte of a NAT keepalive datagram, from RFC 3948, section 2.3.
pub const KEEPALIVE: u8 = 0xff;
/// The four zero bytes that start an IKE message on port 4500, where an
/// ESP packet would have its SPI. From RFC 3948, section 2.2.
pub const NON_ESP_MARKER: [u8; 4] = [0; 4];

/// Next header values: the IP protocol number of what ESP or AH protects.
pub mod next_header {
    /// An IPv4 packet, in tunnel mode.
    pub const IPV4: u8 = 4;
    /// A TCP segment, in transport mode.
    pub const TCP: u8 = 6;
    /// A UDP datagram, in transport mode.
    pub const UDP: u8 = 17;
    /// An IPv6 packet, in tunnel mode.
    pub const IPV6: u8 = 41;
    /// An ESP packet, as when AH protects ESP.
    pub const ESP: u8 = 50;
    /// An ICMPv6 message, in transport mode.
    pub const ICMPV6: u8 = 58;
    /// No next header. In ESP it marks a dummy packet, sent to hide
    /// traffic patterns, which the receiver drops (RFC 4303, section 2.6).
    pub const NONE: u8 = 59;
}

/// Why bytes are not a packet this module reads, or why a value cannot be
/// written.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Error {
    /// The bytes end before the packet does. Writers return it for an ESP
    /// payload shorter than the trailer's two bytes.
    Truncated,
    /// Bytes follow a standalone AH header.
    Trailing {
        /// Number of bytes after the AH header.
        remaining: usize,
    },
    /// The bytes are longer than [`MAX_PACKET`], or a datagram is longer
    /// than [`MAX_DATAGRAM`].
    TooLong,
    /// The SPI is zero, which RFC 4303 and RFC 4302 reserve for local use
    /// and forbid on the wire.
    ZeroSpi,
    /// The AH payload length field is zero: too short for the fixed fields.
    AhLength(u8),
    /// An AH ICV of this many bytes cannot be written: it must be a
    /// multiple of 4, and no longer than [`MAX_ICV`].
    IcvLength(usize),
    /// The ESP pad length says there are more padding bytes than the
    /// plaintext holds.
    PadLength(u8),
    /// An ESP trailer with this many padding bytes cannot be written: the
    /// most is [`MAX_PADDING`]. [`Plaintext::padded`] returns it for a
    /// block size that would need more.
    Padding(usize),
    /// [`Plaintext::padded`] was asked for a block size of zero, or above
    /// [`MAX_BLOCK_SIZE`].
    BlockSize(usize),
}

fictionet::error_display!(Error, f, {
    Error::Trailing { remaining } => {
        write!(f, "{remaining} bytes after the AH header")
    }
    Error::Truncated => f.write_str("bytes end inside the IPsec packet"),
    Error::TooLong => write!(f, "IPsec packet longer than {MAX_PACKET} bytes"),
    Error::ZeroSpi => f.write_str("SPI of zero"),
    Error::AhLength(n) => write!(f, "AH payload length {n}, below 1"),
    Error::IcvLength(n) => write!(
        f,
        "AH ICV of {n} bytes, not a multiple of 4 up to {MAX_ICV}"
    ),
    Error::PadLength(n) => write!(f, "ESP pad length {n}, longer than the plaintext"),
    Error::Padding(n) => write!(f, "{n} ESP padding bytes, above {MAX_PADDING}"),
    Error::BlockSize(n) => write!(f, "block size {n}, outside 1..={MAX_BLOCK_SIZE}"),
});

/// One ESP packet: the header's fields and the bytes after them. The
/// payload holds whatever the algorithm puts there: an IV if it uses one,
/// the encrypted data and trailer, and the ICV. Only world code, which
/// knows the algorithm, can tell them apart.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct EspPacket {
    /// The Security Parameters Index: which security association, and so
    /// which keys, the packet uses. Never zero.
    pub spi: u32,
    /// The low 32 bits of the sender's packet counter, which starts at 1.
    /// A receiver uses it to refuse replayed packets.
    pub sequence: u32,
    /// Everything after the header. At least [`ESP_TRAILER_LEN`] bytes.
    pub payload: Vec<u8>,
}

impl EspPacket {
    /// Splits the payload into the part before the ICV and the ICV of
    /// `icv_len` bytes, which the algorithm fixes. It fails with
    /// [`Error::Truncated`] if that leaves fewer than
    /// [`ESP_TRAILER_LEN`] bytes before the ICV.
    pub fn split_icv(&self, icv_len: usize) -> Result<(&[u8], &[u8]), Error> {
        let rest = self
            .payload
            .len()
            .checked_sub(icv_len)
            .ok_or(Error::Truncated)?;
        if rest < ESP_TRAILER_LEN {
            return Err(Error::Truncated);
        }
        Ok(self.payload.split_at(rest))
    }
}

/// The error the first bytes of an ESP packet already show, if any.
fn esp_prefix_error(b: &[u8]) -> Option<Error> {
    (b.len() >= 4 && be32(b, 0)? == 0).then_some(Error::ZeroSpi)
}

/// The decrypted part of an ESP payload: the data, the padding, the pad
/// length and the next header, in that order (RFC 4303, section 2). The
/// pad length is worked out from the padding, so it is not kept. Any IV
/// and ICV are not part of it; world code removes them when it decrypts.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Plaintext {
    /// The protected packet or segment. Traffic flow confidentiality
    /// padding, if the sender added any, is part of it, since only the
    /// inner packet's own length can tell where it ends.
    pub data: Vec<u8>,
    /// The padding bytes, at most [`MAX_PADDING`].
    pub padding: Vec<u8>,
    /// The IP protocol number of the data, from [`next_header`].
    pub next_header: u8,
}

impl Plaintext {
    /// The plaintext for `data`, with the default padding of RFC 4303,
    /// section 2.4 (the bytes 1, 2, 3, and so on), just long enough that
    /// the whole is a multiple of `block_size` bytes and of 4 bytes. RFC
    /// 4303 asks for both: a multiple of the cipher's block size, and a
    /// multiple of 4 whatever the cipher, so that an ICV after it starts
    /// on a 4-byte boundary. For NULL encryption, pass a block size of 1.
    /// Any IV the algorithm puts before the ciphertext must keep that
    /// boundary too; the usual ones, of 8 or 16 bytes, do.
    ///
    /// It fails with [`Error::BlockSize`] for a block size of 0 or
    /// above [`MAX_BLOCK_SIZE`], with [`Error::Padding`] if the
    /// padding would be longer than [`MAX_PADDING`] (only a block size
    /// above 64 that is not a multiple of 4 can need that), and with [`Error::TooLong`] if
    /// the whole would be longer than [`MAX_PACKET`].
    pub fn padded(data: Vec<u8>, next_header: u8, block_size: usize) -> Result<Plaintext, Error> {
        if block_size == 0 || block_size > MAX_BLOCK_SIZE {
            return Err(Error::BlockSize(block_size));
        }
        if data.len() > MAX_PACKET {
            return Err(Error::TooLong);
        }
        // The least common multiple of the block size and 4.
        let align = match block_size % 4 {
            0 => block_size,
            2 => block_size * 2,
            _ => block_size * 4,
        };
        let used = (data.len() + ESP_TRAILER_LEN) % align;
        let pad = (align - used) % align;
        if pad > MAX_PADDING {
            return Err(Error::Padding(pad));
        }
        let padding = (1..=pad).map(|i| i as u8).collect();
        let p = Plaintext {
            data,
            padding,
            next_header,
        };
        if p.len() > MAX_PACKET {
            return Err(Error::TooLong);
        }
        Ok(p)
    }

    /// Whether the padding is the default one: 1, 2, 3, and so on. A
    /// receiver using an algorithm with no padding rules of its own should
    /// check it (RFC 4303, section 2.4).
    pub fn has_default_padding(&self) -> bool {
        self.padding
            .iter()
            .enumerate()
            .all(|(i, &b)| usize::from(b) == i + 1)
    }

    /// How many bytes the plaintext takes.
    pub fn len(&self) -> usize {
        self.data
            .len()
            .saturating_add(self.padding.len())
            .saturating_add(ESP_TRAILER_LEN)
    }

    /// Whether the plaintext takes no bytes. It never does: the trailer
    /// always takes two.
    pub fn is_empty(&self) -> bool {
        false
    }
}

/// An AH header. The payload length is not kept: it is worked out from
/// the ICV.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AhHeader {
    /// The IP protocol number of what follows the header, from
    /// [`next_header`].
    pub next_header: u8,
    /// The reserved field. A sender must set it to zero. A receiver
    /// ignores it, except that its value is part of the ICV computation
    /// (RFC 4302, section 2.3), so it is kept as read and written as is.
    pub reserved: u16,
    /// The Security Parameters Index, as in ESP. Never zero.
    pub spi: u32,
    /// The low 32 bits of the sender's packet counter, as in ESP.
    pub sequence: u32,
    /// The whole ICV field: the integrity check value (the tag), whose
    /// length the algorithm fixes, then any padding the sender added to
    /// keep the header a multiple of 4 bytes (8 in IPv6). A multiple of 4
    /// bytes, at most [`MAX_ICV`]. [`AhHeader::split_icv`] tells the tag
    /// from the padding.
    pub icv: Vec<u8>,
}

impl AhHeader {
    /// A header with the reserved field set to zero, as a sender must.
    pub fn new(next_header: u8, spi: u32, sequence: u32, icv: Vec<u8>) -> AhHeader {
        AhHeader {
            next_header,
            reserved: 0,
            spi,
            sequence,
            icv,
        }
    }

    /// Reads the AH header at the start of `b`, and returns it and its
    /// length in bytes, or `None` if `b` holds only part of one.
    pub fn parse_prefix(b: &[u8]) -> Result<Option<(AhHeader, usize)>, Error> {
        if let Some(e) = ah_prefix_error(b) {
            return Err(e);
        }
        if b.len() < 2 {
            return Ok(None);
        }
        let len = (usize::from(b[1]) + 2) * 4;
        if b.len() < len {
            return Ok(None);
        }
        let header = AhHeader {
            next_header: b[0],
            reserved: u16::from_be_bytes([b[2], b[3]]),
            spi: be32(b, 4).ok_or(Error::Truncated)?,
            sequence: be32(b, 8).ok_or(Error::Truncated)?,
            icv: b[AH_FIXED_LEN..len].to_vec(),
        };
        Ok(Some((header, len)))
    }

    /// How many bytes the header takes.
    pub fn len(&self) -> usize {
        AH_FIXED_LEN.saturating_add(self.icv.len())
    }

    /// Whether the header takes no bytes. It never does.
    pub fn is_empty(&self) -> bool {
        false
    }

    /// Whether the header's length is a multiple of 8 bytes, as RFC 4302
    /// asks of AH in IPv6. In IPv4 a multiple of 4 is enough, and every
    /// header this module writes is one.
    pub fn is_ipv6_aligned(&self) -> bool {
        self.len().is_multiple_of(8)
    }

    fn check(&self) -> Result<(), Error> {
        if self.spi == 0 {
            return Err(Error::ZeroSpi);
        }
        if !self.icv.len().is_multiple_of(4) || self.icv.len() > MAX_ICV {
            return Err(Error::IcvLength(self.icv.len()));
        }
        Ok(())
    }

    /// Splits the ICV field into the tag of `tag_len` bytes, which the
    /// algorithm fixes, and the padding after it. It fails with
    /// [`Error::Truncated`] if the field is shorter than the tag.
    pub fn split_icv(&self, tag_len: usize) -> Result<(&[u8], &[u8]), Error> {
        if tag_len > self.icv.len() {
            return Err(Error::Truncated);
        }
        Ok(self.icv.split_at(tag_len))
    }

    /// Prepares the header for its ICV calculation (RFC 4302, section 3.3.3).
    /// Zeros the first `tag_len` ICV bytes. Preserves the reserved field and
    /// padding after the tag. Refuses an invalid header or a tag longer than
    /// the ICV field. Serialize the returned header with [`Wire::write`].
    pub fn for_icv(&self, tag_len: usize) -> Result<AhHeader, Error> {
        self.check()?;
        self.split_icv(tag_len)?;
        let mut header = self.clone();
        header.icv[..tag_len].fill(0);
        Ok(header)
    }
}

/// The error the first bytes of an AH header already show, if any.
fn ah_prefix_error(b: &[u8]) -> Option<Error> {
    if b.len() >= 2 && b[1] == 0 {
        return Some(Error::AhLength(0));
    }
    (b.len() >= 8 && be32(b, 4)? == 0).then_some(Error::ZeroSpi)
}

/// One AH packet: the header and the packet it protects, which follows in
/// the clear.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AhPacket {
    /// The AH header.
    pub header: AhHeader,
    /// The protected packet, of the type `header.next_header` names.
    pub payload: Vec<u8>,
}

impl AhPacket {
    /// Reads the AH header at the start of `b`, and returns it with the
    /// rest of `b`, without copying the payload. It checks what
    /// [`AhPacket::parse`] checks.
    pub fn split(b: &[u8]) -> Result<(AhHeader, &[u8]), Error> {
        if let Some(e) = ah_prefix_error(b) {
            return Err(e);
        }
        if b.len() > MAX_PACKET {
            return Err(Error::TooLong);
        }
        let (header, used) = AhHeader::parse_prefix(b)?.ok_or(Error::Truncated)?;
        Ok((header, &b[used..]))
    }
}

/// A borrowed NAT-T envelope, without payload validation or a size limit.
/// [`Datagram`] validates ESP and keeps IKE opaque. [`fictionet::stdlib::protocols::ike::NatT`]
/// validates IKE and keeps ESP opaque. Each wrapper applies its own size limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Envelope<'a> {
    /// The single byte [`KEEPALIVE`].
    Keepalive,
    /// Bytes after the [`NON_ESP_MARKER`], which may be empty.
    Ike(&'a [u8]),
    /// The whole UDP payload, starting with a nonzero four-byte SPI.
    Esp(&'a [u8]),
}

impl<'a> Envelope<'a> {
    /// Classifies a whole UDP payload on [`NAT_T_PORT`] without allocating.
    /// Returns `None` for fewer than four bytes, except for the one-byte
    /// keepalive. Four zero bytes mark IKE; any other four-byte prefix marks ESP.
    /// The payload is not validated, and there is no maximum length.
    ///
    /// ```
    /// use fictionet::stdlib::protocols::ipsec::Envelope;
    ///
    /// assert_eq!(Envelope::classify(&[0xff]), Some(Envelope::Keepalive));
    /// assert_eq!(Envelope::classify(&[0, 0, 0, 0]), Some(Envelope::Ike(&[])));
    /// let esp = [0, 0, 0, 1];
    /// assert_eq!(Envelope::classify(&esp), Some(Envelope::Esp(&esp)));
    /// assert_eq!(Envelope::classify(&[0, 0, 0]), None);
    /// ```
    pub fn classify(b: &'a [u8]) -> Option<Self> {
        if b == [KEEPALIVE] {
            return Some(Self::Keepalive);
        }
        let marker = b.get(..NON_ESP_MARKER.len())?;
        if marker == NON_ESP_MARKER {
            Some(Self::Ike(&b[NON_ESP_MARKER.len()..]))
        } else {
            Some(Self::Esp(b))
        }
    }
}

/// One UDP datagram on port [`NAT_T_PORT`], as RFC 3948 sorts them.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Datagram {
    /// A NAT keepalive: the one byte [`KEEPALIVE`], sent to keep a NAT's
    /// mapping open. The receiver drops it.
    Keepalive,
    /// An IKE message, after the [`NON_ESP_MARKER`]. The marker is not
    /// kept.
    Ike(Vec<u8>),
    /// An ESP packet, which starts right at the UDP payload.
    Esp(EspPacket),
}

impl Datagram {
    /// Whether the datagram's UDP payload fits in one IPv4 packet: at most
    /// [`MAX_DATAGRAM_IPV4`] bytes.
    pub fn fits_ipv4(&self) -> bool {
        self.wire_len() <= MAX_DATAGRAM_IPV4
    }

    /// How many bytes the UDP payload takes.
    fn wire_len(&self) -> usize {
        match self {
            Datagram::Keepalive => 1,
            Datagram::Ike(m) => NON_ESP_MARKER.len().saturating_add(m.len()),
            Datagram::Esp(p) => ESP_HEADER_LEN.saturating_add(p.payload.len()),
        }
    }
}

impl Wire for EspPacket {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads the ESP packet that fills `b`.
    /// Refuses a zero SPI, fewer than [`MIN_ESP_LEN`] bytes, or more than
    /// [`MAX_PACKET`] bytes.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        if let Some(e) = esp_prefix_error(b) {
            return Err(e);
        }
        if b.len() > MAX_PACKET {
            return Err(Error::TooLong);
        }
        if b.len() < MIN_ESP_LEN {
            return Err(Error::Truncated);
        }
        Ok(EspPacket {
            spi: be32(b, 0).ok_or(Error::Truncated)?,
            sequence: be32(b, 4).ok_or(Error::Truncated)?,
            payload: b[ESP_HEADER_LEN..].to_vec(),
        })
    }

    /// The packet's bytes: the SPI, the sequence number and the payload.
    /// It fails with [`Error::ZeroSpi`] for an SPI of zero, with
    /// [`Error::Truncated`] for a payload shorter than
    /// [`ESP_TRAILER_LEN`], and with [`Error::TooLong`] if the packet
    /// would be longer than [`MAX_PACKET`].
    /// Leaves the destination unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.spi == 0 {
            return Err(Error::ZeroSpi);
        }
        if self.payload.len() < ESP_TRAILER_LEN {
            return Err(Error::Truncated);
        }
        if self.payload.len() > MAX_PACKET - ESP_HEADER_LEN {
            return Err(Error::TooLong);
        }
        out.reserve(ESP_HEADER_LEN + self.payload.len());
        out.extend_from_slice(&self.spi.to_be_bytes());
        out.extend_from_slice(&self.sequence.to_be_bytes());
        out.extend_from_slice(&self.payload);
        Ok(())
    }
}

impl Wire for Plaintext {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads the plaintext that fills `b`, from its last two bytes back.
    /// Refuses a missing trailer, padding beyond the slice, or more than
    /// [`MAX_PACKET`] bytes.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        if b.len() > MAX_PACKET {
            return Err(Error::TooLong);
        }
        let Some(body) = b.len().checked_sub(ESP_TRAILER_LEN) else {
            return Err(Error::Truncated);
        };
        let pad_len = b[body];
        let Some(data_len) = body.checked_sub(usize::from(pad_len)) else {
            return Err(Error::PadLength(pad_len));
        };
        Ok(Plaintext {
            data: b[..data_len].to_vec(),
            padding: b[data_len..body].to_vec(),
            next_header: b[body + 1],
        })
    }

    /// The plaintext's bytes, ready for world code to encrypt. It fails
    /// with [`Error::Padding`] for more than [`MAX_PADDING`] padding
    /// bytes, and with [`Error::TooLong`] if the whole would be longer
    /// than [`MAX_PACKET`].
    /// Leaves the destination unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.padding.len() > MAX_PADDING {
            return Err(Error::Padding(self.padding.len()));
        }
        if self.len() > MAX_PACKET {
            return Err(Error::TooLong);
        }
        out.reserve(self.len());
        out.extend_from_slice(&self.data);
        out.extend_from_slice(&self.padding);
        out.push(self.padding.len() as u8);
        out.push(self.next_header);
        Ok(())
    }
}

impl Wire for AhPacket {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads the AH packet that fills `b`.
    /// Refuses a zero SPI, an invalid AH length, truncation, or more than
    /// [`MAX_PACKET`] bytes.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        let (header, payload) = AhPacket::split(b)?;
        Ok(AhPacket {
            header,
            payload: payload.to_vec(),
        })
    }

    /// Appends an AH packet. Refuses a zero SPI, an ICV length that is not
    /// a multiple of four or exceeds [`MAX_ICV`], or a packet above
    /// [`MAX_PACKET`]. Leaves the destination unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        self.header.check()?;
        let total = self.header.len().saturating_add(self.payload.len());
        if total > MAX_PACKET {
            return Err(Error::TooLong);
        }
        out.reserve(total);
        self.header.write(out)?;
        out.extend_from_slice(&self.payload);
        Ok(())
    }
}

impl Wire for Datagram {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads the datagram whose UDP payload is `b`. Refuses truncation
    /// and an ESP packet with a zero SPI. Returns [`Error::TooLong`]
    /// for more than [`MAX_DATAGRAM`] bytes.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        if b.len() > MAX_DATAGRAM {
            return Err(Error::TooLong);
        }
        match Envelope::classify(b).ok_or(Error::Truncated)? {
            Envelope::Keepalive => Ok(Datagram::Keepalive),
            Envelope::Ike(message) => Ok(Datagram::Ike(message.to_vec())),
            Envelope::Esp(packet) => EspPacket::parse(packet).map(Datagram::Esp),
        }
    }

    /// Appends a NAT-T datagram. Refuses datagrams above [`MAX_DATAGRAM`]
    /// and ESP packets with a zero SPI or a short trailer. A datagram may
    /// still exceed an IPv4 payload; see [`Self::fits_ipv4`].
    /// Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.wire_len() > MAX_DATAGRAM {
            return Err(Error::TooLong);
        }
        match self {
            Self::Keepalive => out.push(KEEPALIVE),
            Self::Ike(message) => {
                out.extend_from_slice(&NON_ESP_MARKER);
                out.extend_from_slice(message);
            }
            Self::Esp(packet) => packet.write(out)?,
        }
        Ok(())
    }
}

impl Wire for AhHeader {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a standalone AH header. Refuses a zero SPI, an invalid length,
    /// truncation, and bytes after the header.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        let (header, used) = Self::parse_prefix(b)?.ok_or(Error::Truncated)?;
        if used != b.len() {
            return Err(Error::Trailing {
                remaining: b.len() - used,
            });
        }
        Ok(header)
    }

    /// Appends a header. Refuses a zero SPI or an ICV whose length is not
    /// a multiple of four or exceeds [`MAX_ICV`]. Leaves `out` unchanged
    /// on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        self.check()?;
        out.push(self.next_header);
        out.push((self.len() / 4 - 2) as u8);
        out.extend_from_slice(&self.reserved.to_be_bytes());
        out.extend_from_slice(&self.spi.to_be_bytes());
        out.extend_from_slice(&self.sequence.to_be_bytes());
        out.extend_from_slice(&self.icv);
        Ok(())
    }
}

