//! Geneve: reading and writing tunnel headers and their options, with no
//! I/O.
//!
//! `Header` and `Packet` read and write complete values through `Wire`. There
//! is no protocol stream decoder, tunnel state machine, server layer, or live
//! transport. The caller supplies datagram boundaries and handles the inner
//! payload.
//!
//! Geneve (Generic Network Virtualization Encapsulation) carries one
//! network's packets inside UDP datagrams of another, usually on port
//! 6081. Cloud networks use it to keep each tenant's traffic apart: every
//! packet carries a 24-bit Virtual Network Identifier (VNI) that says
//! which virtual network it belongs to. Behind an 8-byte header come up to
//! 252 bytes of options, each a class, a type and some data, and then the
//! inner packet, often a whole Ethernet frame. This module follows RFC
//! 8926.
//!
//! Nothing here reads a socket. A world that plays a tunnel endpoint hands
//! each datagram it reads from a [`udp`](fictionet::stdlib::network::udp) socket to
//! [`Packet::parse`], looks at the [`Header`], and does what it likes with
//! the inner payload. To send, it builds a [`Packet`] and writes the bytes
//! [`Wire::to_bytes`] returns. For pieces of one datagram, use
//! [`Stream<Collect<Packet>>`](fictionet::stdlib::codec::Stream)
//! and a collection limit of [`MAX_DATAGRAM`]. Call `end` at the datagram boundary.
//!
//! A header whose version is not 0, whose options run past the
//! header's option length, or whose C bit does not match its options is
//! refused. The reserved bits are ignored when read and written as zero,
//! as the RFC asks. Writers check the same rules, so bytes they return
//! always read back.
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::protocols::geneve::{protocol, GeneveOption, Header, Packet};
//!
//! let packet = Packet {
//!     header: Header {
//!         control: false,
//!         protocol: protocol::TRANSPARENT_ETHERNET_BRIDGING,
//!         vni: 0x00abcd,
//!         options: vec![GeneveOption { class: 0x0105, kind: 1, critical: true, data: vec![0, 0, 0, 7] }],
//!     },
//!     payload: b"inner frame".to_vec(),
//! };
//! let bytes = packet.to_bytes().unwrap();
//! // Version 0 and 2 words of options; the C bit, since one option is
//! // critical; protocol 0x6558; VNI 0x00abcd; then the option.
//! assert_eq!(&bytes[..8], &[0x02, 0x40, 0x65, 0x58, 0x00, 0xab, 0xcd, 0x00]);
//! assert_eq!(&bytes[8..16], &[0x01, 0x05, 0x81, 0x01, 0, 0, 0, 7]);
//! assert_eq!(&bytes[16..], b"inner frame");
//!
//! let back = Packet::parse(&bytes).unwrap();
//! assert_eq!(back, packet);
//! assert_eq!(back.header.option(0x0105, 1).unwrap().data, [0, 0, 0, 7]);
//! ```

use fictionet::stdlib::codec::Wire;

/// The UDP port Geneve endpoints listen on.
pub const PORT: u16 = 6081;
/// The only version RFC 8926 defines.
pub const VERSION: u8 = 0;
/// The length of the fixed header, before the options.
pub const BASE_HEADER_LEN: usize = 8;
/// The most option bytes a header may carry: the 6-bit option length
/// field counts 4-byte words.
pub const MAX_OPTIONS_LEN: usize = 63 * 4;
/// The longest header: the fixed part and the most options.
pub const MAX_HEADER_LEN: usize = BASE_HEADER_LEN + MAX_OPTIONS_LEN;
/// The length of an option's own header, before its data.
pub const OPTION_HEADER_LEN: usize = 4;
/// The most data one option may carry: the 5-bit length field counts
/// 4-byte words.
pub const MAX_OPTION_DATA: usize = 31 * 4;
/// The highest option type, not counting the critical bit.
pub const MAX_OPTION_KIND: u8 = 0x7f;
/// The highest VNI: it is 24 bits long.
pub const MAX_VNI: u32 = 0x00ff_ffff;
/// The longest datagram this module reads or writes, header and payload
/// together: the most a UDP length field allows, less the UDP header.
pub const MAX_DATAGRAM: usize = 65535 - 8;
/// The longest payload a packet may carry when it has no options.
pub const MAX_PAYLOAD: usize = MAX_DATAGRAM - BASE_HEADER_LEN;

/// Protocol types: the EtherType of the inner packet.
pub mod protocol {
    /// The payload is a whole Ethernet frame.
    pub const TRANSPARENT_ETHERNET_BRIDGING: u16 = 0x6558;
    /// The payload is an IPv4 packet.
    pub const IPV4: u16 = 0x0800;
    /// The payload is an IPv6 packet.
    pub const IPV6: u16 = 0x86dd;
}

/// One option: a TLV after the fixed header.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct GeneveOption {
    /// The option class: who defined the option. Classes 0x0000 to 0x00ff
    /// are for the IETF, and 0xff00 to 0xffff are for experiments.
    pub class: u16,
    /// The option type within its class, from 0 to [`MAX_OPTION_KIND`].
    /// The type field's top bit is kept apart, in `critical`.
    pub kind: u8,
    /// The critical bit. An endpoint that does not know a critical option
    /// must drop the packet.
    pub critical: bool,
    /// The option's data: a multiple of 4 bytes, at most
    /// [`MAX_OPTION_DATA`].
    pub data: Vec<u8>,
}

impl GeneveOption {
    /// How many bytes the option takes in a header: its own header and its
    /// data.
    pub fn len(&self) -> usize {
        OPTION_HEADER_LEN.saturating_add(self.data.len())
    }

    /// Whether the option takes no bytes. It never does, since its header
    /// is 4 bytes, so this is always false.
    pub fn is_empty(&self) -> bool {
        false
    }

    /// Checks that the option can be written: its type fits in 7 bits and
    /// its data is a multiple of 4 bytes, at most [`MAX_OPTION_DATA`].
    pub fn check(&self) -> Result<(), Error> {
        if self.kind > MAX_OPTION_KIND {
            return Err(Error::OptionType(self.kind));
        }
        if self.data.len() > MAX_OPTION_DATA || !self.data.len().is_multiple_of(4) {
            return Err(Error::OptionData(self.data.len()));
        }
        Ok(())
    }
}

/// A Geneve header: the fixed fields and the options. The version is
/// always 0, and the option length and the C bit are worked out from the
/// options, so none of them is kept.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Header {
    /// The O bit: the packet is a control message for the endpoints, not
    /// data to forward.
    pub control: bool,
    /// The EtherType of the payload, such as
    /// [`protocol::TRANSPARENT_ETHERNET_BRIDGING`].
    pub protocol: u16,
    /// The Virtual Network Identifier, from 0 to [`MAX_VNI`].
    pub vni: u32,
    /// The options, in the order they appear.
    pub options: Vec<GeneveOption>,
}

/// Why bytes are not a Geneve packet, or why a packet cannot be written.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Error {
    /// The bytes end before the header and its options do.
    Truncated,
    /// Bytes follow a standalone header.
    Trailing {
        /// Number of bytes after the Geneve header.
        remaining: usize,
    },
    /// The version was not 0. A receiver drops such packets.
    Version(u8),
    /// The option whose header starts at this offset says it is longer
    /// than the header's option length leaves room for.
    OptionOverrun(usize),
    /// The C bit, whose value is given, does not match the options: it
    /// must be set exactly when at least one option is critical.
    CriticalBit(bool),
    /// The datagram is longer than [`MAX_DATAGRAM`].
    TooLong,
    /// A VNI above [`MAX_VNI`] cannot be written.
    Vni(u32),
    /// An option type above [`MAX_OPTION_KIND`] cannot be written.
    OptionType(u8),
    /// Option data of this many bytes cannot be written: it must be a
    /// multiple of 4, at most [`MAX_OPTION_DATA`].
    OptionData(usize),
    /// Options of this many bytes in all cannot be written: they must fit
    /// in [`MAX_OPTIONS_LEN`].
    OptionsLength(usize),
}

fictionet::error_display!(Error, f, {
    Error::Trailing { remaining } => {
        write!(f, "{remaining} bytes after the Geneve header")
    }
    Error::Truncated => f.write_str("bytes end inside the Geneve header"),
    Error::Version(v) => write!(f, "Geneve version {v}, not 0"),
    Error::OptionOverrun(at) => {
        write!(f, "option at offset {at} runs past the option length")
    }
    Error::CriticalBit(true) => f.write_str("C bit set, but no option is critical"),
    Error::CriticalBit(false) => f.write_str("a critical option, but the C bit is clear"),
    Error::TooLong => write!(f, "datagram longer than {MAX_DATAGRAM} bytes"),
    Error::Vni(v) => write!(f, "VNI {v} does not fit in 24 bits"),
    Error::OptionType(t) => write!(f, "option type {t} does not fit in 7 bits"),
    Error::OptionData(n) => {
        write!(
            f,
            "option data of {n} bytes, not a multiple of 4 up to {MAX_OPTION_DATA}"
        )
    }
    Error::OptionsLength(n) => {
        write!(f, "options of {n} bytes, more than {MAX_OPTIONS_LEN}")
    }
});

impl Header {
    /// Reads the header at the start of `b`. It returns `Ok(None)` if `b`
    /// holds only part of one, and otherwise the header and how many bytes
    /// of `b` it took. An error is returned as soon as the bytes so far
    /// show it, so a longer `b` with the same start gives the same error.
    pub fn parse_prefix(b: &[u8]) -> Result<Option<(Header, usize)>, Error> {
        let Some(&first) = b.first() else {
            return Ok(None);
        };
        let version = first >> 6;
        if version != VERSION {
            return Err(Error::Version(version));
        }
        let Some(&flags) = b.get(1) else {
            return Ok(None);
        };
        let control = flags & 0x80 != 0;
        let c_bit = flags & 0x40 != 0;
        let end = BASE_HEADER_LEN + usize::from(first & 0x3f) * 4;
        // Walk the option headers first: an overrun or a wrong C bit shows
        // before the option data comes.
        let mut at = BASE_HEADER_LEN;
        let mut any_critical = false;
        while at < end {
            let Some(h) = b.get(at..at + OPTION_HEADER_LEN) else {
                return Ok(None);
            };
            let next = at + OPTION_HEADER_LEN + usize::from(h[3] & 0x1f) * 4;
            if next > end {
                return Err(Error::OptionOverrun(at));
            }
            if h[2] & 0x80 != 0 {
                // A critical option under a clear C bit shows here, before
                // the options after it come.
                if !c_bit {
                    return Err(Error::CriticalBit(false));
                }
                any_critical = true;
            }
            at = next;
        }
        if any_critical != c_bit {
            return Err(Error::CriticalBit(c_bit));
        }
        let Some(fixed) = b.get(..BASE_HEADER_LEN) else {
            return Ok(None);
        };
        let Some(raw) = b.get(BASE_HEADER_LEN..end) else {
            return Ok(None);
        };
        let mut options = Vec::new();
        let mut rest = raw;
        while let [c0, c1, t, len, tail @ ..] = rest {
            let n = usize::from(len & 0x1f) * 4;
            let Some((data, after)) = tail.split_at_checked(n) else {
                // The walk above already checked every length.
                return Err(Error::OptionOverrun(end - rest.len()));
            };
            options.push(GeneveOption {
                class: u16::from_be_bytes([*c0, *c1]),
                kind: t & MAX_OPTION_KIND,
                critical: t & 0x80 != 0,
                data: data.to_vec(),
            });
            rest = after;
        }
        let header = Header {
            control,
            protocol: u16::from_be_bytes([fixed[2], fixed[3]]),
            vni: u32::from_be_bytes([0, fixed[4], fixed[5], fixed[6]]),
            options,
        };
        Ok(Some((header, end)))
    }

    /// Reads the header at the start of `b` and returns it with the bytes
    /// after it: the inner payload. A `b` too short for the header is
    /// [`Error::Truncated`], and one longer than [`MAX_DATAGRAM`]
    /// is [`Error::TooLong`].
    pub fn split(b: &[u8]) -> Result<(Header, &[u8]), Error> {
        match Header::parse_prefix(b)? {
            None => Err(Error::Truncated),
            Some(_) if b.len() > MAX_DATAGRAM => Err(Error::TooLong),
            Some((header, used)) => Ok((header, b.get(used..).unwrap_or(&[]))),
        }
    }

    /// Whether any option has the critical bit set. The header's C bit is
    /// written from this.
    pub fn critical(&self) -> bool {
        self.options.iter().any(|o| o.critical)
    }

    /// The first option with this class and type, if there is one.
    pub fn option(&self, class: u16, kind: u8) -> Option<&GeneveOption> {
        self.options
            .iter()
            .find(|o| o.class == class && o.kind == kind)
    }

    /// The bytes all the options take.
    pub fn options_len(&self) -> usize {
        self.options
            .iter()
            .fold(0usize, |n, o| n.saturating_add(o.len()))
    }

    /// The bytes the whole header takes.
    pub fn len(&self) -> usize {
        BASE_HEADER_LEN.saturating_add(self.options_len())
    }

    /// Whether the header takes no bytes. It never does, so this is
    /// always false.
    pub fn is_empty(&self) -> bool {
        false
    }

    /// Checks that the header can be written: the VNI fits in 24 bits,
    /// each option passes [`GeneveOption::check`], and the options fit in
    /// [`MAX_OPTIONS_LEN`].
    pub fn check(&self) -> Result<(), Error> {
        if self.vni > MAX_VNI {
            return Err(Error::Vni(self.vni));
        }
        for o in &self.options {
            o.check()?;
        }
        let n = self.options_len();
        if n > MAX_OPTIONS_LEN {
            return Err(Error::OptionsLength(n));
        }
        Ok(())
    }
}

/// One Geneve datagram: the header and the inner packet it carries.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Packet {
    /// The header and its options.
    pub header: Header,
    /// The inner packet, whose kind the header's protocol type names.
    pub payload: Vec<u8>,
}

impl Packet {
    /// A packet that answers this one with `payload`, on the same virtual
    /// network, with the same protocol type, the same O bit and no
    /// options. Some peers want options echoed back: AWS Gateway Load
    /// Balancer, for one, drops returned traffic that lacks its flow
    /// cookie. To keep every option, build the reply from a copy of the
    /// header, `Packet { header: self.header.clone(), payload }`, which
    /// writes whenever this packet does.
    pub fn reply(&self, payload: Vec<u8>) -> Packet {
        let header = Header {
            control: self.header.control,
            protocol: self.header.protocol,
            vni: self.header.vni,
            options: Vec::new(),
        };
        Packet { header, payload }
    }
}

impl Wire for Packet {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a whole datagram and copies the payload after the header.
    /// Refuses an invalid header or a datagram above [`MAX_DATAGRAM`].
    fn parse(b: &[u8]) -> Result<Self, Error> {
        let (header, payload) = Header::split(b)?;
        Ok(Packet {
            header,
            payload: payload.to_vec(),
        })
    }

    /// Appends a datagram after [`Header::check`]. Refuses a datagram above
    /// [`MAX_DATAGRAM`]. Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        self.header.check()?;
        let total = self.header.len().saturating_add(self.payload.len());
        if total > MAX_DATAGRAM {
            return Err(Error::TooLong);
        }
        out.reserve(total);
        self.header.write(out)?;
        out.extend_from_slice(&self.payload);
        Ok(())
    }
}

impl Wire for Header {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a standalone header. Refuses truncation, invalid options,
    /// an unsupported version, and bytes after the header.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        let (header, used) = Self::parse_prefix(b)?.ok_or(Error::Truncated)?;
        if used != b.len() {
            return Err(Error::Trailing {
                remaining: b.len() - used,
            });
        }
        Ok(header)
    }

    /// Appends the header after [`Header::check`]. Refuses a VNI, option
    /// type, option length, or total option size that cannot fit its field.
    /// Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        self.check()?;
        // check() bounds the options to 252 bytes, so this is at most 63.
        let words = (self.options_len() / 4) as u8;
        out.reserve(self.len());
        out.push((VERSION << 6) | words);
        out.push(if self.control { 0x80 } else { 0 } | if self.critical() { 0x40 } else { 0 });
        out.extend_from_slice(&self.protocol.to_be_bytes());
        out.extend_from_slice(&self.vni.to_be_bytes()[1..]);
        out.push(0);
        for o in &self.options {
            out.extend_from_slice(&o.class.to_be_bytes());
            out.push(o.kind | if o.critical { 0x80 } else { 0 });
            // check() bounds the data to 124 bytes, so this is at most 31.
            out.push((o.data.len() / 4) as u8);
            out.extend_from_slice(&o.data);
        }
        Ok(())
    }
}

