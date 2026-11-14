//! RTP and RTCP: reading and writing media packets and their control
//! packets, with no I/O.
//!
//! `Packet` and `Demux` implement `Wire`. TCP envelope decoding comes from
//! `rtcp::Frame`. There is no media session, codec, jitter buffer, server layer,
//! live transport, or SRTP cryptography.
//!
//! RTP carries audio and video in real time: voice calls, video calls,
//! WebRTC, IP cameras and media servers all send it. Each RTP packet has a
//! 12-byte header with a payload type, a sequence number, a timestamp and
//! the sender's source identifier (SSRC), then the media. RTCP travels
//! beside it and says how the media is doing: senders and receivers send
//! reports, name themselves in source descriptions (SDES), say goodbye
//! (BYE), and ask for lost packets or new pictures in feedback messages.
//! Both run over UDP, on ports the two ends agree on in SDP. This module
//! follows RFC 3550 (RTP and RTCP), RFC 8285 (header extensions), RFC 4585
//! (feedback messages), RFC 5761 (RTP and RTCP on one port) and RFC 4571
//! (RTP and RTCP over a byte stream).
//!
//! An RTP packet is a [`Packet`]. It may list contributing sources,
//! carry padding, and carry a [`HeaderExtension`] in either RFC 8285 form.
//! RTCP datagrams use [`fictionet::stdlib::protocols::rtcp::Datagram`]; compound packets use
//! [`fictionet::stdlib::protocols::rtcp::Compound`].
//!
//! Nothing here reads a socket. A world reads each UDP datagram with
//! [`Demux::parse`], which tells RTP from RTCP using RFC 5761. Over TCP,
//! [`Stream<codec::Frames<rtcp::Frame>>`](fictionet::stdlib::codec::Stream) splits RFC 4571 envelopes.
//! [`rtcp::Frame`] supplies the length prefix when sending. Media contents and
//! report policy belong to world code. SRTP and SRTCP are not handled here.
//!
//! ```
//! use fictionet::stdlib::{codec::Wire, protocols::{rtcp, rtp::{Demux, Packet}}};
//! let packet = Packet {
//!     marker: false, payload_type: 111, sequence: 1, timestamp: 160,
//!     ssrc: 7, csrcs: vec![], extension: None, payload: vec![0xf8], padding: 0,
//! };
//! let bytes = packet.to_bytes().unwrap();
//! assert_eq!(Demux::parse(&bytes), Ok(Demux::Rtp(packet)));
//! let tcp = rtcp::Frame(bytes).to_bytes().unwrap();
//! assert_eq!(&tcp[..2], &[0, 13]);
//! ```

/// The RTP version every packet carries, in its top two bits.
pub const VERSION: u8 = 2;
/// The longest RTP or RTCP packet a reader takes: the most a 16-bit length
/// can say, as in RFC 4571 framing. A UDP datagram is never longer.
pub const MAX_PACKET: usize = 65535;
/// The length of the fixed RTP header, before the CSRCs.
pub const RTP_HEADER_LEN: usize = 12;
/// The most CSRCs an RTP header can list: its 4-bit count.
pub const MAX_CSRCS: usize = 15;
/// The longest element data in the one-byte header extension form.
pub const MAX_ONE_BYTE_DATA: usize = 16;
/// The longest element data in the two-byte header extension form.
pub const MAX_TWO_BYTE_DATA: usize = 255;
/// The profile value that marks the one-byte header extension form.
pub const ONE_BYTE_PROFILE: u16 = 0xbede;
/// The profile value of the two-byte form, with its 4 application bits
/// zero.
pub const TWO_BYTE_PROFILE: u16 = 0x1000;

// ---------------------------------------------------------------------------
// RTP

use fictionet::stdlib::codec::{Reader, Truncated};

use fictionet::stdlib::{codec::Wire, protocols::rtcp};

/// One RTP packet: the header's fields, the extension and the payload.
/// The version is always 2, and the padding, extension and CSRC count bits
/// are worked out from the other fields, so none of them is kept.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Packet {
    /// The marker bit. Its meaning is up to the profile; for video it often
    /// marks the last packet of a frame.
    pub marker: bool,
    /// The payload type, 0 to 127, which names the codec as SDP mapped it.
    /// With RTP and RTCP on one port, RFC
    /// 5761 rules out 64 to 95: with the marker set, the second byte is
    /// then an RTCP packet type, and [`Demux::parse`] reads it as RTCP.
    pub payload_type: u8,
    /// Goes up by one for each packet sent, so a receiver can find losses.
    pub sequence: u16,
    /// The sampling instant of the payload's first byte, in the codec's
    /// clock rate.
    pub timestamp: u32,
    /// The synchronization source: who sent the packet.
    pub ssrc: u32,
    /// The contributing sources, such as the speakers a mixer combined. A
    /// packet can list at most [`MAX_CSRCS`].
    pub csrcs: Vec<u32>,
    /// The header extension, if the packet has one.
    pub extension: Option<HeaderExtension>,
    /// The media, with the padding taken off.
    pub payload: Vec<u8>,
    /// How many padding bytes follow the payload, the count byte included.
    /// 0 means the packet has no padding. A writer fills the padding with
    /// zeros and ends it with the count.
    pub padding: u8,
}

/// An RTP header extension.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HeaderExtension {
    /// The one-byte form of RFC 8285 (profile `0xBEDE`). Each element has
    /// an ID from 1 to 14 and 1 to 16 bytes of data. A reader skips zero
    /// bytes as padding, and stops at ID 15 or at ID 0 with a nonzero
    /// length, keeping the elements before it. A writer refuses invalid elements.
    OneByte(Vec<Element>),
    /// The two-byte form of RFC 8285 (profile `0x100X`). Each element has
    /// an ID from 1 to 255 and 0 to 255 bytes of data.
    TwoByte {
        /// The 4 application bits in the profile's low bits, from 0 to 15.
        app_bits: u8,
        /// The elements, in order, without padding.
        elements: Vec<Element>,
    },
    /// Any other extension, kept as bytes.
    Other {
        /// The 16-bit profile value that names the extension.
        profile: u16,
        /// The extension's data, in whole 32-bit words.
        data: Vec<u8>,
    },
}

/// One element of an RFC 8285 header extension.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Element {
    /// The local identifier, which SDP maps to an extension URI.
    pub id: u8,
    /// The element's data.
    pub data: Vec<u8>,
}

/// Why bytes are not an RTP packet, why a datagram is neither RTP nor
/// RTCP, or why a value cannot be written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The bytes end before the header, CSRCs or extension do.
    Truncated,
    /// The version bits were not 2.
    Version(u8),
    /// The packet is longer than [`MAX_PACKET`] bytes.
    TooLong(usize),
    /// The padding bit was set, and the count in the last byte was 0 or
    /// ran into the header.
    Padding,
    /// An RFC 8285 element ran past the end of the extension.
    Extension,
    /// The datagram looked like RTCP and did not read.
    Rtcp(rtcp::Error),
    /// The value cannot be written without changing it.
    Unwritable,
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::Truncated => f.write_str("RTP packet ends inside its header"),
            Error::Version(v) => write!(f, "RTP version {v}, not 2"),
            Error::TooLong(n) => write!(f, "RTP packet of {n} bytes, over {MAX_PACKET}"),
            Error::Padding => f.write_str("RTP padding count is 0 or runs into the header"),
            Error::Extension => f.write_str("RTP header extension element runs past its end"),
            Error::Rtcp(_) => f.write_str("malformed RTCP packet"),
            Error::Unwritable => f.write_str("value cannot be written without changing it"),
        }
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Error::Rtcp(e) => Some(e),
            _ => None,
        }
    }
}

impl Wire for Packet {
    type ParseError = Error;
    type WriteError = Error;
    /// Reads a whole datagram. Refuses bad versions, truncated fields, invalid
    /// padding or extension lengths, and packets over [`MAX_PACKET`].
    fn parse(b: &[u8]) -> Result<Packet, Error> {
        if b.len() > MAX_PACKET {
            return Err(Error::TooLong(b.len()));
        }
        let mut r = Reader::new(b);
        let b0 = r.u8()?;
        let version = b0 >> 6;
        if version != VERSION {
            return Err(Error::Version(version));
        }
        let b1 = r.u8()?;
        let (sequence, timestamp, ssrc) = (r.u16_be()?, r.u32_be()?, r.u32_be()?);
        let mut csrcs = Vec::new();
        for _ in 0..b0 & 0x0f {
            csrcs.push(r.u32_be()?);
        }
        let extension = if b0 & 0x10 != 0 {
            let (profile, words) = (r.u16_be()?, r.u16_be()?);
            let data = r.take(usize::from(words) * 4)?;
            Some(parse_extension(profile, data)?)
        } else {
            None
        };
        let rest = r.rest();
        let padding = if b0 & 0x20 != 0 {
            let n = *b.last().ok_or(Error::Padding)?;
            if n == 0 || usize::from(n) > rest.len() {
                return Err(Error::Padding);
            }
            n
        } else {
            0
        };
        let payload = rest[..rest.len() - usize::from(padding)].to_vec();
        Ok(Packet {
            marker: b1 & 0x80 != 0,
            payload_type: b1 & 0x7f,
            sequence,
            timestamp,
            ssrc,
            csrcs,
            extension,
            payload,
            padding,
        })
    }

    /// Appends the packet. Refuses out-of-range fields, invalid extension
    /// elements, variant aliases, unaligned opaque data, and oversized packets.
    /// Padding counts are preserved; padding octets are zero.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.payload_type > 127
            || self.csrcs.len() > MAX_CSRCS
            || self.payload.len() > MAX_PACKET
        {
            return Err(Error::Unwritable);
        }
        let extension = self
            .extension
            .as_ref()
            .map(HeaderExtension::encode)
            .transpose()?;
        let padding = usize::from(self.padding);
        let size = RTP_HEADER_LEN
            + 4 * self.csrcs.len()
            + padding
            + self.payload.len()
            + extension.as_ref().map_or(0, |(_, data)| 4 + data.len());
        if size > MAX_PACKET {
            return Err(Error::Unwritable);
        }
        out.try_reserve_exact(size).map_err(|_| Error::Unwritable)?;
        out.push(
            VERSION << 6
                | self.csrcs.len() as u8
                | if padding > 0 { 0x20 } else { 0 }
                | if extension.is_some() { 0x10 } else { 0 },
        );
        out.push(u8::from(self.marker) << 7 | self.payload_type);
        out.extend_from_slice(&self.sequence.to_be_bytes());
        out.extend_from_slice(&self.timestamp.to_be_bytes());
        out.extend_from_slice(&self.ssrc.to_be_bytes());
        for c in &self.csrcs {
            out.extend_from_slice(&c.to_be_bytes());
        }
        if let Some((profile, data)) = extension {
            out.extend_from_slice(&profile.to_be_bytes());
            out.extend_from_slice(&((data.len() / 4) as u16).to_be_bytes());
            out.extend_from_slice(&data);
        }
        out.extend_from_slice(&self.payload);
        if padding > 0 {
            out.resize(out.len() + padding - 1, 0);
            out.push(self.padding);
        }
        Ok(())
    }
}

impl HeaderExtension {
    /// The profile value written in front of the extension.
    pub fn profile(&self) -> u16 {
        match self {
            HeaderExtension::OneByte(_) => ONE_BYTE_PROFILE,
            HeaderExtension::TwoByte { app_bits, .. } => TWO_BYTE_PROFILE | u16::from(*app_bits),
            HeaderExtension::Other { profile, .. } => *profile,
        }
    }

    /// The first element with this ID, in either RFC 8285 form.
    pub fn get(&self, id: u8) -> Option<&Element> {
        match self {
            HeaderExtension::OneByte(e) | HeaderExtension::TwoByte { elements: e, .. } => {
                e.iter().find(|e| e.id == id)
            }
            HeaderExtension::Other { .. } => None,
        }
    }
    fn encode(&self) -> Result<(u16, Vec<u8>), Error> {
        let mut data = Vec::new();
        match self {
            Self::OneByte(elements) | Self::TwoByte { elements, .. } => {
                let one = matches!(self, Self::OneByte(_));
                if matches!(self, Self::TwoByte { app_bits, .. } if *app_bits > 15) {
                    return Err(Error::Unwritable);
                }
                let mut size = 0usize;
                for e in elements {
                    if (one && (!(1..=14).contains(&e.id) || !(1..=16).contains(&e.data.len())))
                        || (!one && (e.id == 0 || e.data.len() > 255))
                    {
                        return Err(Error::Unwritable);
                    }
                    size = size.saturating_add(e.data.len() + if one { 1 } else { 2 });
                    if size > MAX_PACKET {
                        return Err(Error::Unwritable);
                    }
                }
                let padded = size.div_ceil(4) * 4;
                if padded > MAX_PACKET {
                    return Err(Error::Unwritable);
                }
                data.try_reserve_exact(padded)
                    .map_err(|_| Error::Unwritable)?;
                for e in elements {
                    if one {
                        data.push(e.id << 4 | (e.data.len() - 1) as u8);
                    } else {
                        data.extend_from_slice(&[e.id, e.data.len() as u8]);
                    }
                    data.extend_from_slice(&e.data);
                }
                data.resize(padded, 0);
            }
            Self::Other { profile, data: raw } => {
                if *profile == ONE_BYTE_PROFILE
                    || *profile & 0xfff0 == TWO_BYTE_PROFILE
                    || !raw.len().is_multiple_of(4)
                    || raw.len() > MAX_PACKET
                {
                    return Err(Error::Unwritable);
                }
                data.try_reserve_exact(raw.len())
                    .map_err(|_| Error::Unwritable)?;
                data.extend_from_slice(raw);
            }
        }
        Ok((self.profile(), data))
    }
}

/// Reads an extension's data in the form its profile names.
fn parse_extension(profile: u16, data: &[u8]) -> Result<HeaderExtension, Error> {
    let two_byte = profile & 0xfff0 == TWO_BYTE_PROFILE;
    if profile != ONE_BYTE_PROFILE && !two_byte {
        return Ok(HeaderExtension::Other {
            profile,
            data: data.to_vec(),
        });
    }
    let mut elements = Vec::new();
    let mut i = 0;
    while let Some(&first) = data.get(i) {
        // In both forms a zero byte is padding (RFC 8285 section 4.2).
        let (id, len, start) = if two_byte {
            if first == 0 {
                i += 1;
                continue;
            }
            let len = *data.get(i + 1).ok_or(Error::Extension)?;
            (first, usize::from(len), i + 2)
        } else {
            let id = first >> 4;
            if first == 0 {
                i += 1;
                continue;
            }
            // ID 0 with a length, and ID 15, end processing of the whole
            // extension; the elements before them are kept (RFC 8285
            // section 4.2).
            if id == 0 || id == 15 {
                break;
            }
            (id, usize::from(first & 0x0f) + 1, i + 1)
        };
        let end = start + len;
        let bytes = data.get(start..end).ok_or(Error::Extension)?;
        elements.push(Element {
            id,
            data: bytes.to_vec(),
        });
        i = end;
    }
    Ok(if two_byte {
        HeaderExtension::TwoByte {
            app_bits: (profile & 0x0f) as u8,
            elements,
        }
    } else {
        HeaderExtension::OneByte(elements)
    })
}

/// Whether a datagram on a port that carries both RTP and RTCP is RTCP.
/// RFC 5761 tells them apart by the second byte: 192 to 223 is an RTCP
/// packet type. Delegates to [`rtcp::is_mux_packet_type`]; it does not check
/// the first byte or validate the packet. Returns false for fewer than two bytes.
pub fn is_rtcp(b: &[u8]) -> bool {
    b.get(1).is_some_and(|&byte| rtcp::is_mux_packet_type(byte))
}

/// A datagram from a port that carries both RTP and RTCP.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Demux {
    /// An RTP packet.
    Rtp(Packet),
    /// An RTCP datagram.
    Rtcp(rtcp::Datagram),
}

impl Wire for Demux {
    type ParseError = Error;
    type WriteError = Error;
    /// Reads a datagram as RTCP if [`is_rtcp`] says so, and as RTP
    /// otherwise.
    /// Refuses any datagram rejected by its RTP or RTCP reader, and RTCP
    /// padding on a packet other than the last.
    fn parse(b: &[u8]) -> Result<Demux, Error> {
        if is_rtcp(b) {
            let datagram = rtcp::Datagram::parse(b).map_err(Error::Rtcp)?;
            if rtcp::has_early_padding(&datagram.0) {
                return Err(Error::Rtcp(rtcp::Error::Padding));
            }
            Ok(Demux::Rtcp(datagram))
        } else {
            Packet::parse(b).map(Demux::Rtp)
        }
    }

    /// Appends a multiplexed datagram. Refuses invalid packets and values
    /// whose second byte would select the other protocol, or whose RTCP
    /// padding appears on a packet other than the last.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let bytes = match self {
            Self::Rtp(p) => p.to_bytes()?,
            Self::Rtcp(p) => {
                if rtcp::has_early_padding(&p.0) {
                    return Err(Error::Unwritable);
                }
                p.to_bytes().map_err(|_| Error::Unwritable)?
            }
        };
        if is_rtcp(&bytes) != matches!(self, Self::Rtcp(_)) {
            return Err(Error::Unwritable);
        }
        out.try_reserve_exact(bytes.len())
            .map_err(|_| Error::Unwritable)?;
        out.extend_from_slice(&bytes);
        Ok(())
    }
}

fictionet::codec_from!(Error, Truncated, |_| Error::Truncated);

